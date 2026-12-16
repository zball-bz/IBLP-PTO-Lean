import GapNext.CeilingResult

/-! Adding a common bound to the two-block requests strictly enlarges the WO spectrum. The same separating program works for all three names of the stronger theory. -/
namespace GapStudy.GapNext.Ceiling
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}


open ThreeSort ThreeSort.Arithmetic
theorem stronger (Q : Declared.Order) :
    (proves (minus 2) Q ↔ proves (plus 2) Q) ∧
    (proves (oneMore 0) Q ↔ proves (plus 2) Q) :=
  ⟨Bare.Reglue.programs (by decide) Q,one_more 0 _⟩

theorem includes (Q : Declared.Order) (h : derives Weak.W Q) :
    proves (minus 2) Q ∧ proves (plus 2) Q ∧ proves (oneMore 0) Q := by
  have e : proves (oneMore 0) Q :=
    Derives.mono (Weak.to_open _ h) (Set.subset_insert _ _)
  have p := (stronger Q).2.mp e
  exact ⟨(stronger Q).1.mpr p,p,e⟩

theorem strict_extension :
    ∃ P : Presentation, NoSearch P.index ∧
      proves (minus 2) (Declared.ofFull P) ∧ proves (plus 2) (Declared.ofFull P) ∧
      proves (oneMore 0) (Declared.ofFull P) ∧ ¬proves (loose 0) (Declared.ofFull P) ∧
      ¬derives Weak.W (Declared.ofFull P) ∧
      pto (loose 0) < (Declared.ofFull P).otp ∧ (Declared.ofFull P).otp < seedRank 3 := by
  obtain ⟨P,a,b,c,d⟩ := separation
  have s := stronger (Declared.ofFull P)
  exact ⟨P,a,s.1.mpr b,b,s.2.mpr b,mt (Weak.from_open _) c,c,
    Weak.exact_pto.symm.trans_lt d,global_strict (by decide : 0<2) b⟩

theorem strict_collection : pto (loose 0)<pto (oneMore 0) :=
  open_strict.trans_eq (collect_seed 0).2.symm

#print axioms includes
#print axioms strict_extension
#print axioms strict_collection
end GapStudy.GapNext.Ceiling
