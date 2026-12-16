import YNext.Logic

/-! Fixed arities needed by the old numerical geometry. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage mark Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}

theorem predicate1 {F : ∀ A : World, A.N→Prop}
    (p : ∀ ⦃C : Arith.Context⦄ ⦃x0 : Arith.Value C⦄,
      Arith.Term C x0 →
      Arith.Def C (fun A w => F A (x0 A w)))
    {x0 : Y→B.N} (a0 : Number B Γ x0) :
    Def B.H Γ (fun y => F B.A (x0 y)) := by
  have q := (p (Arith.Mark.snd Arith.empty).term)
  refine formula (B:=B) (Γ:=Γ) q (fun t : Y => ((),x0 t)) ?_
  rintro (_|j)
  · exact a0
  exact nomatch j

theorem predicate2 {F : ∀ A : World, A.N→A.N→Prop}
    (p : ∀ ⦃C : Arith.Context⦄ ⦃x0 x1 : Arith.Value C⦄,
      Arith.Term C x0 → Arith.Term C x1 →
      Arith.Def C (fun A w => F A (x0 A w) (x1 A w)))
    {x0 x1 : Y→B.N} (a0 : Number B Γ x0) (a1 : Number B Γ x1) :
    Def B.H Γ (fun y => F B.A (x0 y) (x1 y)) := by
  have q := (p ((Arith.Carries.fst _).mark (Arith.Mark.snd Arith.empty)).term
    (Arith.Mark.snd (Arith.up Arith.empty)).term)
  refine formula (B:=B) (Γ:=Γ) q (fun t : Y => (((),x0 t),x1 t)) ?_
  rintro (_|(_|j))
  · exact a1
  · exact a0
  exact nomatch j

theorem predicate3 {F : ∀ A : World, A.N→A.N→A.N→Prop}
    (p : ∀ ⦃C : Arith.Context⦄ ⦃x0 x1 x2 : Arith.Value C⦄,
      Arith.Term C x0 → Arith.Term C x1 → Arith.Term C x2 →
      Arith.Def C (fun A w => F A (x0 A w) (x1 A w) (x2 A w)))
    {x0 x1 x2 : Y→B.N} (a0 : Number B Γ x0) (a1 : Number B Γ x1) (a2 : Number B Γ x2) :
    Def B.H Γ (fun y => F B.A (x0 y) (x1 y) (x2 y)) := by
  have q := (p ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd Arith.empty))).term
    ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up Arith.empty))).term
    (Arith.Mark.snd (Arith.up (Arith.up Arith.empty))).term)
  refine formula (B:=B) (Γ:=Γ) q (fun t : Y => ((((),x0 t),x1 t),x2 t)) ?_
  rintro (_|(_|(_|j)))
  · exact a2
  · exact a1
  · exact a0
  exact nomatch j

theorem predicate4 {F : ∀ A : World, A.N→A.N→A.N→A.N→Prop}
    (p : ∀ ⦃C : Arith.Context⦄ ⦃x0 x1 x2 x3 : Arith.Value C⦄,
      Arith.Term C x0 → Arith.Term C x1 → Arith.Term C x2 → Arith.Term C x3 →
      Arith.Def C (fun A w => F A (x0 A w) (x1 A w) (x2 A w) (x3 A w)))
    {x0 x1 x2 x3 : Y→B.N} (a0 : Number B Γ x0) (a1 : Number B Γ x1) (a2 : Number B Γ x2) (a3 : Number B Γ x3) :
    Def B.H Γ (fun y => F B.A (x0 y) (x1 y) (x2 y) (x3 y)) := by
  have q := (p ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd Arith.empty)))).term
    ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up Arith.empty)))).term
    ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up (Arith.up Arith.empty)))).term
    (Arith.Mark.snd (Arith.up (Arith.up (Arith.up Arith.empty)))).term)
  refine formula (B:=B) (Γ:=Γ) q (fun t : Y => (((((),x0 t),x1 t),x2 t),x3 t)) ?_
  rintro (_|(_|(_|(_|j))))
  · exact a3
  · exact a2
  · exact a1
  · exact a0
  exact nomatch j

theorem predicate5 {F : ∀ A : World, A.N→A.N→A.N→A.N→A.N→Prop}
    (p : ∀ ⦃C : Arith.Context⦄ ⦃x0 x1 x2 x3 x4 : Arith.Value C⦄,
      Arith.Term C x0 → Arith.Term C x1 → Arith.Term C x2 → Arith.Term C x3 → Arith.Term C x4 →
      Arith.Def C (fun A w => F A (x0 A w) (x1 A w) (x2 A w) (x3 A w) (x4 A w)))
    {x0 x1 x2 x3 x4 : Y→B.N} (a0 : Number B Γ x0) (a1 : Number B Γ x1) (a2 : Number B Γ x2) (a3 : Number B Γ x3) (a4 : Number B Γ x4) :
    Def B.H Γ (fun y => F B.A (x0 y) (x1 y) (x2 y) (x3 y) (x4 y)) := by
  have q := (p ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd Arith.empty))))).term
    ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up Arith.empty))))).term
    ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up (Arith.up Arith.empty))))).term
    ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up (Arith.up (Arith.up Arith.empty))))).term
    (Arith.Mark.snd (Arith.up (Arith.up (Arith.up (Arith.up Arith.empty))))).term)
  refine formula (B:=B) (Γ:=Γ) q (fun t : Y => ((((((),x0 t),x1 t),x2 t),x3 t),x4 t)) ?_
  rintro (_|(_|(_|(_|(_|j)))))
  · exact a4
  · exact a3
  · exact a2
  · exact a1
  · exact a0
  exact nomatch j

theorem predicate6 {F : ∀ A : World, A.N→A.N→A.N→A.N→A.N→A.N→Prop}
    (p : ∀ ⦃C : Arith.Context⦄ ⦃x0 x1 x2 x3 x4 x5 : Arith.Value C⦄,
      Arith.Term C x0 → Arith.Term C x1 → Arith.Term C x2 → Arith.Term C x3 → Arith.Term C x4 → Arith.Term C x5 →
      Arith.Def C (fun A w => F A (x0 A w) (x1 A w) (x2 A w) (x3 A w) (x4 A w) (x5 A w)))
    {x0 x1 x2 x3 x4 x5 : Y→B.N} (a0 : Number B Γ x0) (a1 : Number B Γ x1) (a2 : Number B Γ x2) (a3 : Number B Γ x3) (a4 : Number B Γ x4) (a5 : Number B Γ x5) :
    Def B.H Γ (fun y => F B.A (x0 y) (x1 y) (x2 y) (x3 y) (x4 y) (x5 y)) := by
  have q := (p ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd Arith.empty)))))).term
    ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up Arith.empty)))))).term
    ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up (Arith.up Arith.empty)))))).term
    ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up (Arith.up (Arith.up Arith.empty)))))).term
    ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up (Arith.up (Arith.up (Arith.up Arith.empty)))))).term
    (Arith.Mark.snd (Arith.up (Arith.up (Arith.up (Arith.up (Arith.up Arith.empty)))))).term)
  refine formula (B:=B) (Γ:=Γ) q (fun t : Y => (((((((),x0 t),x1 t),x2 t),x3 t),x4 t),x5 t)) ?_
  rintro (_|(_|(_|(_|(_|(_|j))))))
  · exact a5
  · exact a4
  · exact a3
  · exact a2
  · exact a1
  · exact a0
  exact nomatch j

theorem operation3 {F : ∀ A : World, A.N→A.N→A.N→A.N}
    (p : ∀ ⦃C : Arith.Context⦄ ⦃x0 x1 x2 : Arith.Value C⦄,
      Arith.Term C x0 → Arith.Term C x1 → Arith.Term C x2 →
      Arith.Term C (fun A w => F A (x0 A w) (x1 A w) (x2 A w)))
    {x0 x1 x2 : Y→B.N} (a0 : Number B Γ x0) (a1 : Number B Γ x1) (a2 : Number B Γ x2) :
    Number B Γ (fun y => F B.A (x0 y) (x1 y) (x2 y)) := by
  have q := (p ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd Arith.empty)))).term
    ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up Arith.empty)))).term
    ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up (Arith.up Arith.empty)))).term).eq (Arith.Mark.snd (Arith.up (Arith.up (Arith.up Arith.empty)))).term
  refine formula (B:=B) (Γ:=up Γ Local.nat) q (fun t : Y×B.N => (((((),x0 t.1),x1 t.1),x2 t.1),t.2)) ?_
  rintro (_|(_|(_|(_|j))))
  · exact hereN _ _
  · exact a2.fst _
  · exact a1.fst _
  · exact a0.fst _
  exact nomatch j

theorem operation4 {F : ∀ A : World, A.N→A.N→A.N→A.N→A.N}
    (p : ∀ ⦃C : Arith.Context⦄ ⦃x0 x1 x2 x3 : Arith.Value C⦄,
      Arith.Term C x0 → Arith.Term C x1 → Arith.Term C x2 → Arith.Term C x3 →
      Arith.Term C (fun A w => F A (x0 A w) (x1 A w) (x2 A w) (x3 A w)))
    {x0 x1 x2 x3 : Y→B.N} (a0 : Number B Γ x0) (a1 : Number B Γ x1) (a2 : Number B Γ x2) (a3 : Number B Γ x3) :
    Number B Γ (fun y => F B.A (x0 y) (x1 y) (x2 y) (x3 y)) := by
  have q := (p ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd Arith.empty))))).term
    ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up Arith.empty))))).term
    ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up (Arith.up Arith.empty))))).term
    ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up (Arith.up (Arith.up Arith.empty))))).term).eq (Arith.Mark.snd (Arith.up (Arith.up (Arith.up (Arith.up Arith.empty))))).term
  refine formula (B:=B) (Γ:=up Γ Local.nat) q (fun t : Y×B.N => ((((((),x0 t.1),x1 t.1),x2 t.1),x3 t.1),t.2)) ?_
  rintro (_|(_|(_|(_|(_|j)))))
  · exact hereN _ _
  · exact a3.fst _
  · exact a2.fst _
  · exact a1.fst _
  · exact a0.fst _
  exact nomatch j

theorem operation5 {F : ∀ A : World, A.N→A.N→A.N→A.N→A.N→A.N}
    (p : ∀ ⦃C : Arith.Context⦄ ⦃x0 x1 x2 x3 x4 : Arith.Value C⦄,
      Arith.Term C x0 → Arith.Term C x1 → Arith.Term C x2 → Arith.Term C x3 → Arith.Term C x4 →
      Arith.Term C (fun A w => F A (x0 A w) (x1 A w) (x2 A w) (x3 A w) (x4 A w)))
    {x0 x1 x2 x3 x4 : Y→B.N} (a0 : Number B Γ x0) (a1 : Number B Γ x1) (a2 : Number B Γ x2) (a3 : Number B Γ x3) (a4 : Number B Γ x4) :
    Number B Γ (fun y => F B.A (x0 y) (x1 y) (x2 y) (x3 y) (x4 y)) := by
  have q := (p ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd Arith.empty)))))).term
    ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up Arith.empty)))))).term
    ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up (Arith.up Arith.empty)))))).term
    ((Arith.Carries.fst _).mark ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up (Arith.up (Arith.up Arith.empty)))))).term
    ((Arith.Carries.fst _).mark (Arith.Mark.snd (Arith.up (Arith.up (Arith.up (Arith.up Arith.empty)))))).term).eq (Arith.Mark.snd (Arith.up (Arith.up (Arith.up (Arith.up (Arith.up Arith.empty)))))).term
  refine formula (B:=B) (Γ:=up Γ Local.nat) q (fun t : Y×B.N => (((((((),x0 t.1),x1 t.1),x2 t.1),x3 t.1),x4 t.1),t.2)) ?_
  rintro (_|(_|(_|(_|(_|(_|j))))))
  · exact hereN _ _
  · exact a4.fst _
  · exact a3.fst _
  · exact a2.fst _
  · exact a1.fst _
  · exact a0.fst _
  exact nomatch j

#print axioms predicate4
end
end YNext.Inside.Language
