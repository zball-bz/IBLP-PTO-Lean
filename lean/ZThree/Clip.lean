import ZThree.BandGraph

/-! The endpoint compression map. Low outputs, including low
outputs on non-ordinals, are retained verbatim. Only the higher
ordinal tail is sent to the ascending high positions. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T X : Space D} {x y z : Obj D} {r : ℕ}
    {f γ : Obj D → Obj D}

noncomputable def clip (S : Space D) (γ f : Obj D → Obj D) (x : Obj D) := by
  classical
  exact if Inside S (f x) then f x else if Ordinal x then γ x else natObj D D.B.zero

theorem clip_keep (h : Inside S (f x)) : clip S γ f x=f x := by
  classical
  exact if_pos h

theorem clip_ordinal (h : ¬Inside S (f x)) (o : Ordinal x) : clip S γ f x=γ x := by
  classical
  rw [clip,if_neg h,if_pos o]

theorem clip_other (h : ¬Inside S (f x)) (o : ¬Ordinal x) :
    clip S γ f x=natObj D D.B.zero := by
  classical
  rw [clip,if_neg h,if_neg o]

def StrictOrd (X : Space D) (f : Obj D → Obj D) :=
  (∀ x, mem x (ordinal X) → Ordinal (f x)) ∧
  ∀ x y, mem x (ordinal X) → mem y (ordinal X) → mem x y → mem (f x) (f y)

theorem below_kappa (p : X < K) (u : mem x (ordinal X)) : mem x (ordinal K) :=
  (ordinal_ord _).1 _ (ordinal_lt.mpr p) _ u

namespace Band
variable (b : Band W K S T γ)
include b

theorem increases (w : Working W (r+1) (ordinal K)) : S < T := by
  have d := w.omega_lt
  exact ordinal_lt.mp ((ordinal_ord T).1 _ (b.below _ d) _ (b.above _ d))

theorem clip_inside (w : Working W (r+1) (ordinal K)) (l : X < K)
    (f : Obj D → Obj D) (t : Inside X x) : Inside T (clip S γ f x) := by
  by_cases h : Inside S (f x)
  · rw [clip_keep h]
    exact h.up (b.increases w).1
  by_cases o : Ordinal x
  · rw [clip_ordinal h o]
    exact ((mem_ordinal _ _).mp (b.below _ (below_kappa l ((mem_ordinal _ _).mpr ⟨t,o⟩)))).1
  rw [clip_other h o]
  have k := ((high_iff b.upper).mp b.tall).2.1
  exact (((mem_ordinal _ _).mp w.omega_lt).1.down (nat_mem D D.B.zero)).up k.1

theorem clip_less (l : X < K) (t : Inside X x) (i : mem y (ordinal K))
    (w : Working W (r+1) (ordinal K)) (bnd : Ordinal x → mem x y)
    {V : Space D} (e : ordinal V=γ y) :
    Inside V (clip S γ f x) := by
  by_cases a : Inside S (f x)
  · rw [clip_keep a]
    exact a.up (ordinal_lt.mp (e.symm ▸ b.above _ i)).1
  by_cases o : Ordinal x
  · rw [clip_ordinal a o]
    have q := b.strict _ _ (below_kappa l ((mem_ordinal _ _).mpr ⟨t,o⟩)) i (bnd o)
    exact ((mem_ordinal V _).mp (e.symm ▸ q)).1
  rw [clip_other a o]
  have m := ordinal_lt.mp (e.symm ▸ (b.mid _ i).2.1)
  exact (nat_inside D _).up (Space.le_trans (ordinal_lt.mp w.omega_lt).1 m.1)

theorem clip_strict (l : X < K) (h : StrictOrd X f) : StrictOrd X (clip S γ f) := by
  constructor
  · intro i t
    by_cases p : Inside S (f i)
    · rw [clip_keep p];exact h.1 i t
    rw [clip_ordinal p (member_ord (ordinal_ord _) t)]
    exact (b.mid i (below_kappa l t)).1.1
  intro i j u v m
  by_cases p : Inside S (f j)
  · have q := h.2 _ _ u v m
    rw [clip_keep p,clip_keep (p.down q)]
    exact q
  rw [clip_ordinal p (member_ord (ordinal_ord _) v)]
  by_cases q : Inside S (f i)
  · rw [clip_keep q]
    have r := below_kappa l v
    exact (b.mid _ r).1.1.1 _ (b.above _ r) _ ((mem_ordinal _ _).mpr ⟨q,h.1 _ u⟩)
  rw [clip_ordinal q (member_ord (ordinal_ord _) u)]
  exact b.strict _ _ (below_kappa l u) (below_kappa l v) m

end Band
#print axioms Band.clip_strict
end GapStudy.ThreeSort.Local.Obj
