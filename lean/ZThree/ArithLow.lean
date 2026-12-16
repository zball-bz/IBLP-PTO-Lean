import ZThree.ArithDiagram

/-! Conversion of the one-sorted arithmetic expressions to the
low fragment of the original model. This is the interface used
for internal numerical inductions with set and graph parameters.
-/
namespace GapStudy.ThreeSort.Local.Arith
open Function
variable {M : Model} {D : Basis M} {X Y : Type} {Γ : Ctx M X}
  {f g : X → M.N} {F : Arrow} {G : Binary} {R : Relation}

theorem Expr.low {a : OneY.PairPTO.ACA.Raw M.pred} {σ : X → Y → M.N}
    (t : History.TrueArithmetic M) (p : Expr Y) (q : ∀ i, Num Γ (fun x => σ x i)) :
    Simple Γ (fun x => p.eval (model a t) (σ x)) := by
  induction p generalizing X with
  | eq i j => exact (q i).eq (q j)
  | rel n i j => exact (q i).rel (q j) n
  | neg _ ih => exact (ih q).neg
  | and _ _ ih jh => exact (ih q).and (jh q)
  | ex _ ih =>
    refine exN ?_
    intro Z Δ π m y h
    refine ih (σ:=fun z => adjoin (σ (π z)) (y z)) ?_
    rintro (_|i)
    · exact num h
    exact (q i).comp m

theorem DefRelation.low (d : DefRelation R) (t : History.TrueArithmetic M)
    (a : OneY.PairPTO.ACA.Raw M.pred) (p : Num Γ f) (q : Num Γ g) :
    Simple Γ (fun x => R (model a t) (f x) (g x)) := by
  obtain ⟨u,h⟩ := d ((Carries.fst _).mark (Mark.snd empty)).term (Mark.snd (up empty)).term
  let σ := fun x => (up (up empty)).read (model a t) (((),f x),g x)
  have b : Simple Γ (fun x => u.eval (model a t) (σ x)) := by
    refine u.low t ?_
    intro i
    change Option (Option Empty) at i
    rcases i with _|(_|i)
    · exact q
    · exact p
    exact nomatch i
  exact b.congr fun x => h (model a t) (((),f x),g x)

theorem DefArrow.low (d : DefArrow F) (t : History.TrueArithmetic M)
    (a : OneY.PairPTO.ACA.Raw M.pred) (p : Num Γ f) :
    Num Γ (fun x => F (model a t) (f x)) := by
  have v : DefRelation (fun A x y => F A x=y) := fun _ _ _ h k => (d h).eq k
  constructor
  intro Y Δ π m y h
  exact v.low t a (p.comp m) (num h)

theorem DefBinary.low (d : DefBinary G) (t : History.TrueArithmetic M)
    (a : OneY.PairPTO.ACA.Raw M.pred) (p : Num Γ f) (q : Num Γ g) :
    Num Γ (fun x => G (model a t) (f x) (g x)) := by
  obtain ⟨u,h⟩ := (d (((Carries.fst _).trans (Carries.fst _)).mark (Mark.snd empty)).term
    ((Carries.fst _).mark (Mark.snd (up empty))).term).eq (Mark.snd (up (up empty))).term
  constructor
  intro Y Δ π m z l
  let σ := fun y => (up (up (up empty))).read (model a t) ((((),f (π y)),g (π y)),z y)
  have b : Simple Δ (fun y => u.eval (model a t) (σ y)) := by
    refine u.low t ?_
    intro i
    change Option (Option (Option Empty)) at i
    rcases i with _|(_|(_|i))
    · exact num l
    · exact q.comp m
    · exact p.comp m
    exact nomatch i
  exact b.congr fun y => h (model a t) ((((),f (π y)),g (π y)),z y)

#print axioms DefBinary.low
end GapStudy.ThreeSort.Local.Arith
