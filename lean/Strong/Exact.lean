import Strong.Lower
import StrongUpper.Upper

namespace GapStudy.GapNext.Strong
open ThreeSort ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open Weak (Before)
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}


/-! Calibration of the fixed clock of countable ordinals.
The two sides have exactly the same WO consequences, for the
same domain code and the same relation code. -/
open Thin Bare
open Fragments

theorem exact_union (Q : Declared.Order) : derives S Q ↔ Bare.proves bareScheme Q :=
  ⟨StrongUpper.to_union,from_union⟩

theorem exact_blocks (Q : Declared.Order) :
    derives S Q ↔ ∃ n : ℕ, Bare.proves (plus (n+1)) Q :=
  (exact_union Q).trans (bare_proof _)

theorem exact_local (Q : Declared.Order) :
    derives S Q ↔ Bare.proves localScheme Q :=
  (exact_union Q).trans (local_proof _).symm

theorem exact_open (Q : Declared.Order) :
    derives S Q ↔ Bare.proves openScheme Q :=
  (exact_union Q).trans (open_proof _).symm

theorem exact_types : {α | ∃ Q : Declared.Order, derives S Q ∧ Q.otp=α} = Bare.types bareScheme :=
  Set.ext fun _ => exists_congr fun Q => and_congr (exact_union Q) Iff.rfl

theorem exact_size : size convention S = OneY.PairPTO.alpha :=
  le_antisymm StrongUpper.upper lower

#print axioms exact_union
#print axioms exact_blocks
#print axioms exact_open
#print axioms exact_size

end GapStudy.GapNext.Strong
