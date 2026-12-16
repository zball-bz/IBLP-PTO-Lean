import ZThree.ForceCompile

/-! External countability of the interpreted class in a countable
Henkin model. Neither the internal regular cardinal nor its entire
initial segment is assumed countable in the interpretation.
-/
namespace GapStudy.ThreeSort.Local
open Function
variable {M : Model} {D : Basis M}

instance tinyHeights [Countable M.F] (B : Alphabet M) : Countable (Height B) := by
  refine Injective.countable (f:=fun a : Height B => (a.carrier,a.rel)) ?_
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl

instance tinySpaces [Countable M.F] (D : Basis M) : Countable (Space D) := by
  refine Injective.countable (f:=fun a : Space D => (a.h,a.g)) ?_
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl

instance tinyNames [Countable M.F] [Countable M.R] (D : Basis M) :
    Countable (Name D) := by
  refine Injective.countable (f:=fun a : Name D => (a.stage,a.label.val)) ?_
  rintro ⟨_,⟨_,_⟩⟩ ⟨_,⟨_,_⟩⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl

instance tinyObjects [Countable M.F] [Countable M.R] (D : Basis M) :
    Countable (Obj D) :=
  Surjective.countable (Quotient.mk_surjective (s:=Name.relation D))

#print axioms tinyObjects
end GapStudy.ThreeSort.Local
