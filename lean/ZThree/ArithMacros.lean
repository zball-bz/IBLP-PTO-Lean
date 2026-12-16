import ZThree.ArithInterpret

/-! Combinators for the fragment of first-order assertions used in
the finite part of the argument. Bound variables are introduced in
a de Bruijn coordinate context. -/
namespace GapStudy.ThreeSort.Local.Arith
open Function OneY.PairPTO.ACA
variable {Γ : Context} {R : ∀ A, Γ.args A → A.N → Prop}
    {x y : Value Γ}

theorem Def.exists' (p : Def (up Γ) (fun A w => R A w.1 w.2)) :
    Def Γ (fun A w => ∃ y, R A w y) := by
  obtain ⟨φ,h⟩ := p
  exact ⟨.ex φ,fun A w => exists_congr fun y => h A (w,y)⟩

theorem Def.all' (p : Def (up Γ) (fun A w => R A w.1 w.2)) :
    Def Γ (fun A w => ∀ y, R A w y) :=
  (Def.exists' (R:=fun A w y => ¬R A w y) p.neg).neg.congr fun _ _ => by simp

theorem Term.lift {f : ℕ → ℕ} {h : Computable f} (p : Term Γ x) :
    Term Γ (fun A w => Arith.lift h A (x A w)) := lift_def h p

theorem Term.lift₂ {f : ℕ → ℕ → ℕ} {h : Computable₂ f} (p : Term Γ x) (q : Term Γ y) :
    Term Γ (fun A w => Arith.lift₂ h A (x A w) (y A w)) := lift₂_def h p q

theorem Term.pos {i : Γ.keys} (p : ∀ A u, x A u=Γ.read A u i) : Term Γ x :=
  Mark.term ⟨_,p⟩

theorem Term.not_eq (p : Term Γ x) (q : Term Γ y) :
    Def Γ (fun A w => x A w≠y A w) := (p.eq q).neg

theorem Term.isNum {n : ℕ} : Term Γ (fun A _ => OmegaY.PTO.Sentence.num A.raw n) :=
  Term.numeral n

theorem Term.key (i : Γ.keys) : Term Γ (fun A w => Γ.read A w i) :=
  Mark.term ⟨i,fun _ _ => rfl⟩

theorem Def.top (Γ : Context) : Def Γ (fun _ _ => True) :=
  (Term.zero.eq Term.zero).congr fun _ _ => by simp

theorem Def.bottom (Γ : Context) : Def Γ (fun _ _ => False) :=
  (Def.top Γ).neg.congr fun _ _ => by simp

macro "arith_var" : tactic =>
  `(tactic| first
    | exact Mark.term ⟨none,fun _ _ => rfl⟩
    | exact Mark.term ⟨some none,fun _ _ => rfl⟩
    | exact Mark.term ⟨some (some none),fun _ _ => rfl⟩
    | exact Mark.term ⟨some (some (some none)),fun _ _ => rfl⟩
    | exact Mark.term ⟨some (some (some (some none))),fun _ _ => rfl⟩
    | exact Mark.term ⟨some (some (some (some (some none)))),fun _ _ => rfl⟩
    | exact Mark.term ⟨some (some (some (some (some (some none))))),fun _ _ => rfl⟩
    | exact Mark.term ⟨some (some (some (some (some (some (some none)))))),fun _ _ => rfl⟩)

macro "arith_form" : tactic =>
  `(tactic| repeat' first
    | exact Def.top _
    | exact Def.bottom _
    | apply Def.iff
    | apply Def.imp
    | apply Def.and
    | apply Def.or
    | apply Term.not_eq
    | apply Def.neg
    | apply Def.all'
    | apply Def.exists'
    | apply Term.eq
    | apply Term.rel
    | apply Term.run
    | apply Term.lift₂
    | apply Term.lift
    | apply Term.pair
    | apply Term.left
    | apply Term.right
    | apply Term.succ
    | exact Term.isNum
    | exact Term.zero
    | arith_var)

theorem unpair_iff (A : World) : ∀ x y z : A.N,
    A.raw.pair x y=z ↔ A.raw.left z=x ∧ A.raw.right z=y := by
  apply transfer (P:=fun A => ∀ x y z, A.raw.pair x y=z ↔ A.raw.left z=x ∧ A.raw.right z=y)
  · arith_form
  change ∀ x y z, Nat.pair x y=z ↔ z.unpair.1=x ∧ z.unpair.2=y
  intro x y z
  constructor
  · rintro rfl; simp
  rintro ⟨rfl,rfl⟩;exact Nat.pair_unpair _
end GapStudy.ThreeSort.Local.Arith

namespace GapStudy.ThreeSort.Local.Arith
noncomputable section

abbrev addition : Binary := lift₂ Primrec.nat_add.to_comp
abbrev subtract : Binary := lift₂ Primrec.nat_sub.to_comp
abbrev multiply : Binary := lift₂ Primrec.nat_mul.to_comp

theorem add_comm (A : World) : ∀ x y, addition A x y=addition A y x := by
  apply transfer (P:=fun A => ∀ x y, addition A x y=addition A y x)
  · arith_form
  intro x y
  simp [addition,Nat.add_comm]

end
#print axioms add_comm
end GapStudy.ThreeSort.Local.Arith
