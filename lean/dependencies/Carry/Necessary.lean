import Carry.Sharp

/-! No appeal to comprehension or to the iBLP calibration is used in
this direction. The comparison is with the actual geometric round ranks. -/
namespace OneY.PairPTO.Window.Stamp.Sharp
open Ordinal
variable {r H n m : ℕ} {X : Type} {L : X → X → Prop}
  {A : Model r H X L} {S E : Scores} {f : ℕ → X}

def Seen (A : Model r H X L) (n : ℕ) (S : Scores) (f : ℕ → X) : Prop :=
  ∃ P T, Book r (H+1) n S P T ∧ Model.Carries A P (H+1+n) f

theorem Seen.more {e} (s : Seen A n S f) (h : Scores.Prepare (r+1) n S m E e) :
    ∃ g, Seen A m E g ∧ ∀ x, g (H+1+e x)=f (H+1+x) := by
  induction h with
  | refl => exact ⟨f,s,fun _ => rfl⟩
  | @step m E e c u k j _ a b hk pay ih =>
    obtain ⟨g,⟨P,T,h,d⟩,prev⟩ := ih
    obtain ⟨_,read,v⟩ := h.fire a b hk pay
    have p := reduced h a b hk pay
    obtain ⟨l,t,new⟩ := Model.extend d h.valid (by omega : H≤H+1+c)
      (by omega : H+1+c<H+1+u) (by omega : H+1+u<H+1+m) p read
    rw [show H+1+m+(H+1+u-(H+1+c))=H+1+(m+(u-c)) by omega] at t
    exact ⟨l,⟨_,_,v,t⟩,by intro x;rw [Function.comp_apply,←old_offset,new,prev]⟩

theorem Seen.trim (a : Seen A n S f) (l : m ≤ n) : Seen A m S f := by
  obtain ⟨P,T,z,h⟩ := a
  exact ⟨P,T,z.trim l,h.pins,fun p b => h.sorted p (by omega),
    fun i z' q b => h.reads i z' q (by omega)⟩

theorem Seen.next (a : Seen A n S f) (h : Scores.Round (r+1) n S m E)
    (n0 : 0<n) :
    ∃ g, Seen A m E g ∧ L (g (H+1+m-1)) (f (H+1+n-1)) := by
  obtain ⟨l,E,e,d,lt,rfl⟩ := h
  obtain ⟨g,z,k⟩ := a.more d
  have v : e (n-1)=l-1 := d.last n0
  refine ⟨g,z.trim lt.le,?_⟩
  obtain ⟨_,_,_,q⟩ := z
  rw [show H+1+n-1=H+1+(n-1) by omega,← k,v]
  exact q.sorted (by omega) (by omega)

theorem Seen.nonempty (a : Seen A n S f) (h : Scores.Round (r+1) n S m E) : 0<n := by
  obtain ⟨l,_,e,d,lm,_⟩ := h
  by_contra! low
  have eq : n=0 := by omega
  subst n
  have stop : ∀ {t D e}, Scores.Prepare (r+1) 0 S t D e → t=0 := by
    intro t D e b
    induction b with
    | refl => rfl
    | step _ _ _ _ _ ih => omega
  have := stop d
  omega

variable [IsWellOrder X L]

theorem height {b : ℕ × Scores} (s : Seen A b.1 b.2 f)
    (z : Acc (R (r+1)) b) : z.rank ≤ typein L (f (H+1+b.1-1)) := by
  induction z generalizing f with
  | intro b _ ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨c,q⟩
    obtain ⟨g,t,low⟩ := s.next q (s.nonempty q)
    exact Order.succ_le_iff.mpr ((ih c q t).trans_lt ((typein_lt_typein L).mpr low))

theorem small (r H : ℕ) (pos : 0<H) :
    roundRank (s:=r+1) (Nat.zero_lt_succ _) (H+1) < orderType r H := by
  cases H with
  | zero => omega
  | succ H =>
    obtain ⟨f,h⟩ := beginRow r H
    have v : Seen (Host r (H+1)) (H+1+1) Scores.initial f :=
      ⟨_,_,first _ _,h⟩
    have low := height (b:=start (H+1+1)) v (round_accessible (Nat.zero_lt_succ r) _)
    exact low.trans_lt (typein_lt_type lt _)

theorem needed {r H N : ℕ} (pos : 0<H)
    (claim : orderType r H ≤ roundRank (s:=r+1) (Nat.zero_lt_succ _) N) :
    H+2≤N := by
  by_contra! e
  have d := (roundRank_strict (Nat.zero_lt_succ r)).monotone (Nat.le_of_lt_succ e)
  exact (small r H pos).not_ge (claim.trans d)

theorem precise (r : ℕ) : ceiling r = seedRank (r+2) ↔
    ∀ H, 3≤H → ∃ N, H+2≤N ∧ orderType r H ≤ roundRank (s:=r+1) (Nat.zero_lt_succ _) N := by
  rw [equal_iff]
  constructor
  · intro h H l
    obtain ⟨N,q⟩ := h H
    exact ⟨N,needed (by omega) q,q⟩
  intro h H
  obtain ⟨N,_,q⟩ := h (max H 3) (by omega)
  have m : StrictMono (orderType r) := strictMono_nat_of_lt_succ (grows r)
  exact ⟨N,(m.monotone (le_max_left _ _)).trans q⟩

#print axioms small
#print axioms needed
#print axioms precise
end OneY.PairPTO.Window.Stamp.Sharp
