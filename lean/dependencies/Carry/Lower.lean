import Carry.Many

/-! No appeal to comprehension or to the iBLP calibration is used in
this direction. The comparison is with the actual geometric round ranks. -/
namespace OneY.PairPTO.Window.Stamp
open Ordinal
variable {r H n m : ℕ} {X : Type} {L : X → X → Prop}
  {A : Model r H X L} {S E : Scores} {f : ℕ → X}

def Seen (A : Model r H X L) (n : ℕ) (S : Scores) (f : ℕ → X) : Prop :=
  ∃ P T, Book r H n S P T ∧ Model.Carries A P (H+n) f

theorem starts (r n H : ℕ) (l : n≤H) :
    ∃ (A : Model r H (Point r (H+1)) lt), ∃ f, Seen A n Scores.initial f := by
  obtain ⟨g,w⟩ := chain r H (n+2)
  let a := fun i => if i<H then i else i+1
  let f := g ∘ a
  have up : StrictMono a := by intro i j h;unfold a; split_ifs <;> omega
  have inc : ∀ {x y}, x<y → y<H+(n+2) → lt (f x) (f y) := by
    intro x y xy yn
    exact w.mono (up xy) (by unfold a;split_ifs <;> omega)
  have all : ∀ {i p x y}, Admits r H i p → p≤x → H≤x → x<y → y<H+(n+2) →
      Use i (f p) (f x) (f y) := by
    intro i p x y ad l e u t
    have z : Admits r H i (a p) := ⟨ad.1,ad.2.imp_right (by
      intro h;unfold a;rw [if_pos h];exact h)⟩
    exact w.each z (up.monotone l) (by unfold a;split_ifs <;> omega) (up u)
      (by unfold a;split_ifs <;> omega)
  obtain ⟨A,b,q⟩ := trim_model (H:=H) f (fun a b => inc a (by omega))
    (fun h m => all h m le_rfl (by omega) (by omega))
  refine ⟨A,f,_,_,initial r l,⟨by rw [b];intros;rfl,fun a b => inc a (by omega),?_⟩⟩
  intro i p x y ad hx xy yn edge
  rw [q]
  exact all ad (by unfold Prices.full at edge;omega) hx xy (by omega)

theorem Seen.more {e} (s : Seen A n S f) (h : Scores.Prepare (r+1) n S m E e) :
    ∃ g, Seen A m E g ∧ ∀ x, g (H+e x)=f (H+x) := by
  induction h with
  | refl => exact ⟨f,s,fun _ => rfl⟩
  | @step m E e c u k j _ a b hk pay ih =>
    obtain ⟨g,⟨P,T,h,d⟩,prev⟩ := ih
    obtain ⟨p,read,v⟩ := h.fire a b hk pay
    obtain ⟨l,t,new⟩ := Model.extend d h.valid (by omega : H≤H+c)
      (by omega : H+c<H+u) (by omega : H+u<H+m) p read
    rw [show H+m+(H+u-(H+c))=H+(m+(u-c)) by omega] at t
    exact ⟨l,⟨_,_,v,t⟩,by intro x;rw [Function.comp_apply,←old_offset,new,prev]⟩

theorem Seen.trim (a : Seen A n S f) (l : m ≤ n) : Seen A m S f := by
  obtain ⟨P,T,z,h⟩ := a
  exact ⟨P,T,z.trim l,h.pins,fun p b => h.sorted p (by omega),
    fun i z' q b => h.reads i z' q (by omega)⟩

theorem Seen.next (a : Seen A n S f) (h : Scores.Round (r+1) n S m E)
    (n0 : 0<n) (hp : 0<H) :
    ∃ g, Seen A m E g ∧ L (g (H+m-1)) (f (H+n-1)) := by
  obtain ⟨l,E,e,d,lt,rfl⟩ := h
  obtain ⟨g,z,k⟩ := a.more d
  have v : e (n-1)=l-1 := d.last n0
  refine ⟨g,z.trim lt.le,?_⟩
  obtain ⟨_,_,_,q⟩ := z
  rw [show H+n-1=H+(n-1) by omega,← k,v]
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

theorem height {b : ℕ × Scores} (s : Seen A b.1 b.2 f) (hp : 0<H)
    (z : Acc (R (r+1)) b) : z.rank ≤ typein L (f (H+b.1-1)) := by
  induction z generalizing f with
  | intro b _ ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨c,q⟩
    obtain ⟨g,t,low⟩ := s.next q (s.nonempty q) hp
    exact Order.succ_le_iff.mpr ((ih c q t).trans_lt ((typein_lt_typein L).mpr low))

theorem round_lower (r n H : ℕ) (e : n≤H) (h : 0<H) :
   roundRank (s:=r+1) (Nat.zero_lt_succ _) n < orderType r (H+1) := by
  obtain ⟨A,f,s⟩ := starts r n H e
  have lo := height (b:=start n) s h (round_accessible (Nat.zero_lt_succ _) _)
  exact lo.trans_lt (typein_lt_type lt _)

theorem lower (r : ℕ) : seedRank (r+2) ≤ ceiling r := by
  apply (rounds_lub (Nat.zero_lt_succ r)).2
  rintro _ ⟨n,rfl⟩
  exact (round_lower r n (n+1) (by omega) (by omega)).le.trans (strict _ _).le

theorem equal_iff (r : ℕ) : ceiling r = seedRank (r+2) ↔
    ∀ H, ∃ N, orderType r H ≤ roundRank (s:=r+1) (Nat.zero_lt_succ _) N :=
  ⟨fun e => (cofinal r).mp e.le,fun e => le_antisymm ((cofinal r).mpr e) (lower r)⟩

#print axioms height
#print axioms round_lower
#print axioms lower
#print axioms equal_iff
end OneY.PairPTO.Window.Stamp
