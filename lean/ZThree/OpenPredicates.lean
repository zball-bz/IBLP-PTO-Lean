import ZThree.Diagonal

/-!
Uniform predicates with one or two additional real arguments.
The arguments can vary together with a context, and all tests
still belong to the low language.
-/
namespace GapStudy.ThreeSort.Local
open Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {X Y Z : Type}
    {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X}
    {P : X → M.R → Prop} {E : X → M.R → M.R → Prop}
    {a b : X → M.R} {f : X → M.F}

structure One (Γ : Ctx M X) (P : X → M.R → Prop) : Prop where
  test : ∀ {Y : Type} {Δ : Ctx M Y} {π : Y → X}, Map Δ Γ π →
    ∀ {x}, Term Δ.real x → Simple Δ (fun y => P (π y) (x y))

structure Two (Γ : Ctx M X) (E : X → M.R → M.R → Prop) : Prop where
  test : ∀ {Y : Type} {Δ : Ctx M Y} {π : Y → X}, Map Δ Γ π →
    ∀ {x y}, Term Δ.real x → Term Δ.real y → Simple Δ (fun z => E (π z) (x z) (y z))

theorem One.fixed {P : M.R → Prop} (d : Unary (M:=M) P) : One Γ (fun _ => P) :=
  ⟨fun _ _ h => d h⟩

theorem Two.fixed {P : M.R → M.R → Prop} (d : Binary (M:=M) P) : Two Γ (fun _ => P) :=
  ⟨fun _ _ _ h k => d h k⟩

theorem One.comp (d : One Γ P) (m : Map Δ Γ π) : One Δ (P ∘ π) :=
  ⟨fun n _ h => d.test (m.trans n) h⟩

theorem Two.comp (d : Two Γ E) (m : Map Δ Γ π) : Two Δ (E ∘ π) :=
  ⟨fun n _ _ h k => d.test (m.trans n) h k⟩

theorem One.eval (d : One Γ P) (h : Term Γ.real a) : Simple Γ (fun x => P x (a x)) :=
  d.test (Map.refl _) h

theorem Two.eval (d : Two Γ E) (h : Term Γ.real a) (k : Term Γ.real b) :
    Simple Γ (fun x => E x (a x) (b x)) := d.test (Map.refl _) h k

theorem One.apply (d : One Γ P) (h : Real Γ a) : Simple Γ (fun x => P x (a x)) :=
  h.use (P:=P) fun _ m _ v => d.test m v

theorem Two.apply (d : Two Γ E) (h : Real Γ a) (k : Real Γ b) :
    Simple Γ (fun x => E x (a x) (b x)) := by
  refine h.use (P:=fun x u => E x u (b x)) ?_
  intro Y Δ π m y t
  exact (k.comp m).use (P:=fun w v => E (π w) (y w) v) fun _ n _ u =>
    d.test (m.trans n) (n.real t) u

theorem One.param (h : Term Γ.fam f) : One Γ (fun x y => M.upper y (f x)) :=
  ⟨fun m _ t => Simple.elem t (m.fam h)⟩

theorem Two.param (B : Alphabet M) (h : Term Γ.fam f) : Two Γ (fun x => B.edge (f x)) :=
  ⟨fun m _ _ t u => B.edge_def (m.fam h) t u⟩

theorem One.atIndex (d : One Γ P) (x : X) : Unary (M:=M) (P x) :=
  fun h => d.test (π:=fun _ => x)
    ⟨fun _ => Term.const _,fun _ => Term.const _,fun _ => Term.const _⟩ h

theorem Two.atIndex (d : Two Γ E) (x : X) : Binary (M:=M) (E x) :=
  fun h k => d.test (π:=fun _ => x)
    ⟨fun _ => Term.const _,fun _ => Term.const _,fun _ => Term.const _⟩ h k

theorem linear_test (p : One Γ P) (e : Two Γ E) : Simple Γ (fun x => Linear M (P x) (E x)) := by
  let I := fun w => ∀ x, P w x → ¬ E w x x
  let T := fun w => ∀ x y z, P w x → P w y → P w z → E w x y → E w y z → E w x z
  let C := fun w => ∀ x y, P w x → P w y → E w x y ∨ x=y ∨ E w y x
  have i : Simple Γ I := by
    refine allR ?_
    intro Y Δ π m x h
    exact (p.test m h).imp (e.test m h h).neg
  have t : Simple Γ T := by
    refine allR ?_
    intro Y Δ π m x h
    refine allR ?_
    intro Z Θ ρ n y k
    refine allR ?_
    intro S Ξ σ r z l
    let v := n.trans r
    let w := m.trans v
    have a := v.real h
    have b := r.real k
    exact (p.test w a).imp ((p.test w b).imp ((p.test w l).imp
      ((e.test w a b).imp ((e.test w b l).imp (e.test w a l)))))
  have c : Simple Γ C := by
    refine allR ?_
    intro Y Δ π m x h
    refine allR ?_
    intro Z Θ ρ n y k
    let l := m.trans n
    have a := n.real h
    exact (p.test l a).imp ((p.test l k).imp
      ((e.test l a k).or ((Simple.eqR a k).or (e.test l k a))))
  exact (i.and (t.and c)).congr fun _ =>
    ⟨fun w => ⟨w.1,w.2.1,w.2.2⟩,fun w => ⟨w.irrefl,w.trans,w.tri⟩⟩

theorem no_descent (B : Alphabet M) (p : One Γ P) (e : Two Γ E) :
    Simple Γ (fun x => ∀ q, ¬ Stream B (P x) (E x) q) := by
  refine allR ?_
  intro Y Δ π m q t
  unfold Stream
  refine Simple.neg (Simple.and (allN ?_) (allN ?_))
  · intro Z Θ ρ n i h
    exact (p.comp (m.trans n)).apply (B.col_def (real (n.real t)) (num h))
  intro Z Θ ρ n i h
  have v := real (n.real t)
  exact (e.comp (m.trans n)).apply (B.col_def v ((num h).next B)) (B.col_def v (num h))

#print axioms linear_test
#print axioms no_descent
end GapStudy.ThreeSort.Local
