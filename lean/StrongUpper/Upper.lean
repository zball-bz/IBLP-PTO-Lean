import StrongUpper.Scheme
import Bridge.External

/-! Same-program upper bound for the clock of all real presentations
of countable ordinals. The head keeps its own reals. The final rank
map transfers its WO proof to the ambient reals. -/
namespace GapStudy.GapNext.StrongUpper
open ThreeSort ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin Reduct Bare
variable {Q : Declared.Order}

theorem transferred (B : Scene) (h : derives Strong.S Q) : Bare.Holds B.H Q := by
  obtain ⟨A⟩ := arithmetic B
  obtain ⟨w,y⟩ := (Strong.strong_wo Q).mp h (model B) A (scheme A)
  have k := (min_iff (numeric B) Q).mp y
  rw [reals] at k
  exact ⟨w,Joint.Old.outward B.H k⟩

theorem to_union (h : derives Strong.S Q) : Bare.proves bareScheme Q := by
  have pure : ∀ p ∈ bareScheme, Formula.firstOrder p := by
    intro p a
    obtain ⟨_,b⟩ := Set.mem_iUnion.mp a
    exact plus_pure b
  apply (Bare.proof_iff pure Q).mpr
  intro U _ V k
  have m (n : ℕ) : ∀ p ∈ plus (n+1), Valid V (fun _ => True) p :=
    fun p l => k p (Set.mem_iUnion.mpr ⟨n,l⟩)
  obtain ⟨G,_⟩ := (plus_models 1).mp (m 0)
  have e (n : ℕ) := (plus_valid G.toHeadData (n+1)).mp (m n _ (.inr rfl))
  exact (valid_wo G.toHeadData _).mpr (transferred ⟨U,V,G,e⟩ h)

theorem finite_block (h : derives Strong.S Q) : ∃ n, Bare.proves (plus (n+1)) Q :=
  (bare_proof _).mp (to_union h)

theorem upper : Fragments.size convention Strong.S ≤ OneY.PairPTO.alpha := by
  rw [←external_ordinal]
  exact Fragments.upper convention fun _ d => Bare.otp_le (to_union d)

#print axioms transferred
#print axioms to_union
#print axioms finite_block
#print axioms upper
end GapStudy.GapNext.StrongUpper
