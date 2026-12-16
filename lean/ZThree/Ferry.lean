import ZThree.AdmissibleSpan

/-! Common row-reflection witnesses. In addition to reflection of
the entire request, the same map transports small-domain functions
as whole graphs and has all required restrictions in the prescribed
target stages.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A S T Z : Space D} {P G a p q b i x y : Obj D} {φ ψ : Query}
    {j : Obj D → Obj D} {ps : List Query}

structure Ferry (W : Scope D) (K : Space D) (P G : Obj D) (φ : Query)
    (ps : List Query) (Z S T : Space D) (j : Obj D → Obj D) (p : Obj D) : Prop where
  src : Position W K (ordinal S) p
  tgt : Position W K (ordinal T) p
  gap : S < T
  fixed : ∀ x, Inside Z x → j x=x
  sends : ∀ R, R < S → ∃ V, V < T ∧ j (ordinal R)=ordinal V
  inc : ∀ R V, R < V → V < S → mem (j (ordinal R)) (j (ordinal V))
  acts : ∀ R, R < Z → ∀ x F, Inside S x → GraphOf (level R) F x →
    GraphOf (level R) (j ∘ F) (j x)
  map : LocalMap S T j
  reflect : ∀ ψ ∈ ps, ∀ i, Here i → ReflectAt W K P G φ ψ S T j i p

namespace Span
variable (U : Span W K A P G φ)

theorem ferry (c : U.Checked ps) (l : S ≤ U.B) (h : Position W K (ordinal S) U.r)
    (e : U.up (ordinal S)=ordinal T) (v : Position W K (ordinal T) U.r)
    (k : S < T) (d : LocalMap S T U.j) :
    Ferry W K P G φ ps U.L S T U.j U.r := by
  have C := U.matchUp.toCondensed
  have a := U.matchUp.toAlignedHull
  refine ⟨h,v,k,fun _ => a.includes U.inv U.force.data.first.1,?_,?_,?_,d,
    fun _ m _ n => U.reflect_at c m l e n⟩
  · intro R m
    have b := d.into _ (inside_ordinal.mpr m)
    have y := (U.inv.ord_iff C (inside_ordinal.mpr (Height.Lt.le_trans m l))).mpr (ordinal_ord _)
    obtain ⟨V,rfl'⟩ := all_ordinals y
    exact ⟨_,inside_ordinal.mp (rfl'.symm ▸ b),rfl'.symm⟩
  · intro R V t z
    have j := Height.Lt.le_trans z l
    exact (U.inv.member C (inside_ordinal.mpr (Height.Lt.trans t j)) (inside_ordinal.mpr j)).mpr
      (ordinal_lt.mpr t)
  exact fun _ t _ _ p m => a.transport U.inv U.force.data.first.1 c.2.1 t (p.up l) m

theorem ferry_at (c : U.Checked ps) (a : U.L ≤ S) (b : S < U.B)
    (m : Stronger P U.r p) (h : Position W K (ordinal S) p) :
    ∃ T, T < A ∧ U.j (ordinal S)=ordinal T ∧ FixedPos W K (ordinal T) ∧
      Ferry W K P G φ ps U.L S T U.j U.r := by
  have z := ordinal_lt.mpr b
  have w : mem (ordinal S) (domain U.r) := by
    rw [U.matchUp.cutoff]
    exact (mem_adj _ _ _).mpr (.inl z)
  have v := (U.force.position_decided m.1 m.2 w).mp h
  obtain ⟨T,l,e,u,k⟩ := U.matchUp.target U.force U.inv a b v
  have gap := Height.Lt.le_trans (Height.Lt.trans b U.matchUp.smallB) u.large
  exact ⟨T,l,e,u,U.ferry c b.1 v ((U.at_old z).trans e) (.inl u) gap k⟩

theorem ferry_top (c : U.Checked ps) :
    Ferry W K P G φ ps U.L U.B A U.j U.r :=
  U.ferry c (Space.le_refl _) U.matchUp.top U.at_top (.inl (.inr U.panel.high))
    (Height.Lt.trans U.matchUp.smallB U.panel.small)
    (U.matchUp.entire U.force U.inv U.panel.upper U.panel.high)

theorem low_parameters (u : Sub a (level K)) (h : Sub a U.t) : Sub a (level U.L) := by
  intro x m
  exact (mem_level _ _).mpr ((U.matchUp.toAlignedHull.below U.force.data.first.1 x).mpr
    ⟨h x m,(mem_level _ _).mp (u x m)⟩)

end Span
#print axioms Span.ferry_at
#print axioms Span.ferry_top
end GapStudy.ThreeSort.Local.Obj
