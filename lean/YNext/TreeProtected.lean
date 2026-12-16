import YNext.TreeAdj

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open Row (bump)
namespace Push
variable (p₀ : Push F K c a l)
local notation "G" => extend F c a l
local notation "M" => move F c a l
local notation "B" => Branch F c a
include p₀


omit p₀ in
theorem former (e : (G).arrow (M x s) x y) : F.arrow s x y := by
  rcases arrow.mp e with ⟨t,u,w⟩|⟨q,v⟩
  · exact ((mono _ _ _ _ _).injective w) ▸ u
  by_cases h : B x
  · rw [act h] at q
    exact (skip_ne _ _ _ q).elim
  rw [keep h] at q;exact q.symm ▸ v

omit p₀ in
theorem fix (h : ¬(B x ∧ a≤s)) : M x s=s := by
  by_cases b : B x
  · exact before (lt_of_not_ge (fun e => h ⟨b,e⟩))
  exact keep b

theorem small_excluded (t : Saved F x s d) (e : F.arrow s x y)
    (v : B y) (h : ¬(B x ∧ a≤s)) (g : s≤a) (b : a<bump s d) :
    l<d := by
  by_contra! r
  have z : bump s d<bump a (l+1) := by
    rw [←equal_jump g b];exact Row.bump_strictMono_exponent _ (Nat.lt_succ_of_le r)
  have fail : ¬F.arrow s x c := fun f =>
    z.not_ge (p₀.room.stop (t.ready f (z.trans_le p₀.cap)) b)
  rcases v with rfl|v
  · exact fail e
  rcases lt_trichotomy x c with w|w|w
  · exact fail (p₀.base.common e v w (.prior g)).1
  · subst x
    exact h ⟨.inl rfl,t.maximal p₀.room.leaf b⟩
  have q : Blocked (F.leaves x) s a :=
    fun _ m g => b.trans_le (t.stop m g)
  obtain ⟨u,_,v⟩ := p₀.base.toOrdered.clash v e w q
  exact h ⟨.inr u,v⟩

theorem fixed_bump (t : Saved F x s d) (e : F.arrow s x y)
    (v : B y) (h : ¬(B x ∧ a≤s)) (u : a<bump s d) : bump a (l+1)≤bump s d := by
  rcases le_or_gt s a with g|g
  · have f := p₀.small_excluded t e v h g u
    exact (Row.bump_mono_exponent a f).trans_eq (equal_jump g u)
  exact (p₀.outside v (fun q => h ⟨q,g.le⟩) e g).trans (Row.lt_bump s d).le

theorem protect (t : Saved F x s d) : Saved G x (M x s) d := by
  refine ⟨p₀.tail t.toTail,?_⟩
  intro y e j
  have u := former e
  by_cases h : B x ∧ a≤s
  · have v := p₀.sends h.1 u h.2
    have q : M y (bump s d)=bump (M x s) d := by
      rw [act v,act h.1,skip_bump h.2]
    have w : bump s d<F.limit := (weak _ _ _ _ _ _).trans_lt (q.trans_lt j)
    exact info.mpr (.inr ⟨_,t.ready u w,q⟩)
  rw [fix h] at j ⊢
  have w := t.ready u j
  rcases le_or_gt (bump s d) a with r|r
  · exact small_leaf w r
  by_cases v : B y
  · exact info.mpr (.inr ⟨_,w,unchanged (p₀.fixed_bump t u v h r)⟩)
  exact info.mpr (.inr ⟨_,w,keep v⟩)

theorem shared (q : Saved F x s d) (e : F.arrow s x y) (v : s≤t)
    (k : bump t d=bump s d) : bump (M y t) d=bump (M x s) d := by
  by_cases h : B x ∧ a≤s
  · have z := p₀.sends h.1 e h.2
    rw [act z,act h.1,←skip_bump (h.2.trans v),←skip_bump h.2,k]
  rw [fix h]
  by_cases u : B y
  · rcases lt_or_ge t a with b|b
    · rw [before b];exact k
    rcases le_or_gt s a with w|w
    · have i := p₀.small_excluded q e u h w (b.trans_lt ((Row.lt_bump t d).trans_eq k))
      rw [act u]
      refine (Row.bump_eq_of_jump_le (Row.jump_le_iff.mpr ?_)).trans k
      exact fun j g => skip_coeff _ _ _ (i.trans_le g)
    rw [unchanged ((p₀.outside u (fun q => h ⟨q,w.le⟩) e w).trans v)]
    exact k
  rw [keep u];exact k

#print axioms protect
#print axioms shared

end Push
end
end YNext.TreeBook
