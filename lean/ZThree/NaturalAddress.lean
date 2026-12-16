import ZThree.StageCover

/-!
Reading natural-number addresses and real traces. A natural number
names its own cut of the numerical height. Its address in that stage
is determined by a low test. The resulting trace of an arbitrary
object on the natural numbers is always an admitted real.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {D : Basis M} [Adequate D]
    {X Y : Type} {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X}
    {S : X → Space D} {x : X → Obj D} {i : X → M.N}

theorem nat_inside (D : Basis M) [Adequate D] (n : M.N) :
    Inside (counts D) (natObj D n) := inside_ordinal.mpr (at_lt (counts_num _ _))

theorem number_address (D : Basis M) [Adequate D] (h : Num Γ i) :
    Address Γ (fun _ => counts D) (fun w => natObj D (i w)) := by
  let T := counts D
  choose a e using fun w => nat_inside D (i w)
  refine ⟨a,⟨?_⟩,e⟩
  intro Y Δ π m z t
  let V := fun w => ∃ p : T.model.has (z w),
    Ordinal (place T ⟨z w,p⟩) ∧ T.Born ⟨z w,p⟩ (D.B.numeral (i (π w)))
  have d : Simple Δ V := by
    refine guard (T.small.has t) ?_
    intro Z Θ ρ n v
    let b := fun w => place T ⟨z (ρ w),v w⟩
    have p : Address Θ (fun _ => T) b :=
      ⟨fun w => ⟨_,v w⟩,real (n.real t),fun _ => rfl⟩
    refine (p.ordinal (.const T)).and ?_
    refine ((h.comp (m.trans n)).numeral D.B.toGround).use
      (P:=fun w j => T.Born ⟨z (ρ w),v w⟩ j) ?_
    intro I ξ σ k j l
    exact (Visible.const T).birth (a:=fun w => ⟨_,v (σ w)⟩) ((n.trans k).real t) l
  refine d.congr fun w => ?_
  constructor
  · rintro ⟨p,b⟩
    have l := (name_ordinal (counts_num D (i (π w))) ⟨_,p⟩).mpr b
    exact congrArg Subtype.val (place_injective _ ((e _).trans l.symm))
  intro b
  refine ⟨b ▸ (a (π w)).property,?_⟩
  have k : (⟨z w,b ▸ (a (π w)).property⟩ : T.Label) = a (π w) := Subtype.ext b.symm
  rw [k]
  exact (name_ordinal (counts_num _ _) _).mp (e _)

theorem NatRead (p : Forward Γ (fun _ => counts D) S) (h : Num Γ i) :
    Address Γ S (fun w => natObj D (i w)) :=
  (number_address D h).up p

theorem read_bits (d : Visible Γ S) (p : Forward Γ (fun _ => counts D) S)
    (a : Address Γ S x) (h : Num Γ i) :
    Simple Γ (fun w => mem (natObj D (i w)) (x w)) :=
  (NatRead p h).mem d a

theorem extract (x : Obj D) : ∃ r : M.R, ∀ i, M.lower i r ↔ mem (natObj D i) x := by
  obtain ⟨S,h,u⟩ := extend (counts D) x
  exact (read_bits (.const S) (.fixed h) (.fixed u) (num (numId M))).realizeN D.B.low

#print axioms number_address
#print axioms extract
end GapStudy.ThreeSort.Local.Obj
