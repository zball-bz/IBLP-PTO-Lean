import Carry.Renumber

/-! Comparison of the modified round order to the same windows.
No well-ordering assumption is made on the modified rules. -/
namespace OneY.PairPTO.Window.Relax
open Ordinal Stamp.Sharp
variable {r H n m : ℕ} {X : Type} {L : X → X → Prop}
  {A : Model r H X L} {S E : Scores} {f : ℕ → X}

def Seen (A : Model r H X L) (n : ℕ) (S : Scores) (f : ℕ → X) : Prop :=
  ∃ P, Above r (H+1) n S P ∧ Model.Carries A P (H+1+n) f

theorem Seen.more {e} (s : Seen A n S f) (h : Prep r n S m E e) :
    ∃ g, Seen A m E g ∧ ∀ x, g (H+1+e x)=f (H+1+x) := by
  induction h with
  | refl => exact ⟨f,s,fun _ => rfl⟩
  | @step m E e c u k j _ a b hk pay ih =>
    obtain ⟨g,⟨P,h,d⟩,prev⟩ := ih
    obtain ⟨p,read,v⟩ := h.fire hk a b pay
    obtain ⟨l,t,new⟩ := Model.extend d h.localTable (by omega : H≤H+1+c)
      (by omega : H+1+c<H+1+u) (by omega : H+1+u<H+1+m) p read
    rw [show H+1+m+(H+1+u-(H+1+c))=H+1+(m+(u-c)) by omega] at t
    exact ⟨l,⟨_,v,t⟩,by intro x;rw [Function.comp_apply,←Stamp.old_offset,new,prev]⟩

theorem Seen.trim (a : Seen A n S f) (l : m ≤ n) : Seen A m S f := by
  obtain ⟨P,z,h⟩ := a
  have sub : H+1+m≤H+1+n := by omega
  have valid := z.localTable
  have reduced : P.Valid (r+1) (H+1+m) :=
    ⟨fun {i} hi =>
      ⟨fun e => (valid.layer hi).diag (e.trans_le sub),
       fun g e => (valid.layer hi).bound g (e.trans_le sub),
       fun g h e => (valid.layer hi).same g h (e.trans_le sub)⟩,
      fun a h m b => valid.lower a h m (b.trans_le sub)⟩
  have q : Above r (H+1) m S P :=
    ⟨reduced,fun p a => z.top p (a.trans_le l),fun x a => z.dia x (a.trans_le l),
      fun i p a => z.reads i p (a.trans_le l),fun i a => z.diag i (a.trans_le l)⟩
  exact ⟨P,q,h.pins,fun p b => h.sorted p (by omega),
    fun i z' q b => h.reads i z' q (by omega)⟩

theorem Seen.next (a : Seen A n S f) (h : round r n S m E)
    (n0 : 0<n) :
    ∃ g, Seen A m E g ∧ L (g (H+1+m-1)) (f (H+1+n-1)) := by
  obtain ⟨l,E,e,d,lt,rfl⟩ := h
  obtain ⟨g,z,k⟩ := a.more d
  have v : e (n-1)=l-1 := (d.last n0).1
  refine ⟨g,z.trim lt.le,?_⟩
  obtain ⟨_,_,q⟩ := z
  rw [show H+1+n-1=H+1+(n-1) by omega,← k,v]
  exact q.sorted (by omega) (by omega)

theorem Seen.nonempty (a : Seen A n S f) (h : round r n S m E) : 0<n := by
  obtain ⟨l,_,e,d,lm,_⟩ := h
  by_contra! low
  have eq : n=0 := by omega
  subst n
  have stop : ∀ {t D e}, Prep r 0 S t D e → t=0 := by
    intro t D e b
    induction b with
    | refl => rfl
    | step _ _ _ _ _ ih => omega
  have := stop d
  omega

variable [IsWellOrder X L]

theorem height {b : ℕ × Scores} (s : Seen A b.1 b.2 f)
    (z : Acc (step r) b) : z.rank ≤ typein L (f (H+1+b.1-1)) := by
  induction z generalizing f with
  | intro b _ ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨c,q⟩
    obtain ⟨g,t,low⟩ := s.next q (s.nonempty q)
    exact Order.succ_le_iff.mpr ((ih c q t).trans_lt ((typein_lt_typein L).mpr low))

theorem accessible {b : ℕ × Scores} (d : Seen A b.1 b.2 f) : Acc (step r) b := by
  suffices l : ∀ x, ∀ (q : ℕ × Scores) g, Seen A q.1 q.2 g →
      g (H+1+q.1-1) = x → Acc (step r) q from l _ b f d rfl
  intro x
  induction x using (IsWellFounded.wf (r:=L)).induction with
  | h x ih =>
    rintro q g p rfl
    constructor
    intro y a
    obtain ⟨z,t,low⟩ := p.next a (p.nonempty a)
    exact ih _ low y z t rfl

theorem setup (r H n : ℕ) (l : n≤H+1) (h : 0<H) :
    ∃ f, Seen (Host r H) n Scores.initial f := by
  cases H with
  | zero => omega
  | succ J =>
    let H := J+1
    obtain ⟨f,h⟩ := beginRow r J
    have b : Above r (H+1) (H+1) Scores.initial (taper r H) := by
      refine ⟨valid ..,?_,?_,?_,?_⟩ <;>
        simp only [Scores.initial,taper] <;> intros <;>
        (first | omega | split_ifs <;> omega)
    have w : Seen (Host r H) (H+1) Scores.initial f := ⟨_,b,h⟩
    exact ⟨f,w.trim l⟩

theorem acc (r n : ℕ) : Acc (step r) (start n) := by
  obtain ⟨f,b⟩ := setup r (n+1) n (by omega) (by omega)
  exact accessible (b:=start n) b

noncomputable def cost (r n : ℕ) : Ordinal.{0} := (acc r n).rank

theorem small (r H n : ℕ) (l : n≤H+1) (h : 0<H) :
    cost r n < orderType r H := by
  obtain ⟨f,b⟩ := setup r H n l h
  exact (height b (acc r n)).trans_lt (typein_lt_type lt _)

theorem inc (r : ℕ) : StrictMono (cost r) := by
  intro n m l
  have h : step r (start n) (start m) := ⟨_,_,_,.refl,l,rfl⟩
  exact (acc r m).rank_lt_of_rel h

#print axioms acc
#print axioms small
end OneY.PairPTO.Window.Relax
