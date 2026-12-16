import ZThree.OldReal

/-!
The canonical order on the constructible reals is a well-order with
respect to *all admitted families*, including those not definable in
the second-order reduct. The proof uses induction only on number
predicates readable along a single pointed presentation.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap OmegaY.PTO.Gap.SetTree
open SetTree.Build
open Function Arithmetic
variable {M : Model} {X : Type} {Γ : Local.Ctx M X} {f : X → M.R}

theorem old_of_term (h : Term Γ.real f) : Term Γ.old.real (oldReal M ∘ f) := by
  rcases h with h|⟨z,h⟩
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  exact .inr ⟨oldReal M z,fun x => congrArg _ (h x)⟩

namespace Ground
variable (B : Ground M)
    {x y z : M.R} {a b i : Obj B.ar}

def earlier (x y : M.R) :=
  ∃ i j, B.Letter i x ∧ B.Letter j y ∧ mem i j

theorem ord_def : Local.Binary (M:=M) B.earlier := by
  intro X Γ x y q r
  apply Simple.of_old (A:=B.ar)
  refine exObj ?_
  intro Y Δ π m i h
  refine exObj ?_
  intro Z Θ ρ n j t
  let u := m.trans n
  have a : Term Θ.real (oldReal M ∘ (x ∘ π ∘ ρ)) := u.real (old_of_term q)
  have b : Term Θ.real (oldReal M ∘ (y ∘ π ∘ ρ)) := u.real (old_of_term r)
  exact (B.letter_def (h.expr.comp n) a).and
    ((B.letter_def t.expr b).and ((h.expr.comp n).mem t.expr))

theorem earlier_iff (s : B.Letter a x) (t : B.Letter b y) :
    B.earlier x y ↔ mem a b := by
  constructor
  · rintro ⟨i,j,l,r,p⟩
    exact (B.letter_single l s) ▸ (B.letter_single r t) ▸ p
  exact fun p => ⟨_,_,s,t,p⟩

theorem irreflexive (x : M.R) : ¬ B.earlier x x := by
  rintro ⟨i,j,t,h,a⟩
  obtain rfl := B.letter_single t h
  exact irrefl _ a

theorem transitive (s : B.earlier x y) (t : B.earlier y z) : B.earlier x z := by
  obtain ⟨i,j,a,b,m⟩ := s
  obtain ⟨k,l,c,d,n⟩ := t
  obtain rfl := B.letter_single b c
  exact ⟨_,_,a,d,d.1.ord.1 _ n _ m⟩

theorem total (p : B.C x) (q : B.C y) :
    B.earlier x y ∨ x=y ∨ B.earlier y x := by
  obtain ⟨i,h⟩ := B.letter_exists p
  obtain ⟨j,k⟩ := B.letter_exists q
  rcases Build.compare _ _ h.1.ord k.1.ord with l|rfl|l
  · exact .inl ⟨_,_,h,k,l⟩
  · exact .inr (.inl (B.value_single h k))
  exact .inr (.inr ⟨_,_,k,h,l⟩)

def before (F : M.F) (z : Obj B.ar) :=
  ∃ x, B.C x ∧ M.upper x F ∧ B.Letter z x

theorem before_def (F : M.F) (g : SetTree.Diagram B.ar) :
    Simple (numCtx M) (fun i => B.before F (SetTree.node g i)) := by
  unfold before
  refine Local.exR ?_
  intro X Γ π m x v
  refine (B.c_def v).and ((Simple.elem v (Term.const F)).and ?_)
  apply Simple.of_old (A:=B.ar)
  exact B.letter_def (node_def Γ.old g _ (m.num (numId M))).expr (old_of_term v)

theorem canonical_wf : InternalWF M B.C B.earlier := by
  intro F e
  obtain ⟨x,c,p⟩ := e
  obtain ⟨i,g⟩ := B.letter_exists c
  by_contra none
  have missing : ∀ j, ¬ B.before F j := by
    refine SetTree.induction (P:=fun j => ¬ B.before F j) ?_ ?_
    · exact fun d => (Simple.neg (B.before_def F d) |>.toDef true 0).close (zero_iff.mpr B.low)
    rintro j ih ⟨y,b,m,t⟩
    apply none
    refine ⟨y,b,m,?_⟩
    intro z a l r
    obtain ⟨s,q⟩ := B.letter_exists a
    exact ih s ((B.earlier_iff q t).mp l) ⟨_,a,r,q⟩
  exact missing i ⟨x,c,p,g⟩

/-- Least selection with arbitrary fixed family parameters. -/
def Least (P : M.R → Prop) (x : M.R) :=
  B.C x ∧ P x ∧ ∀ y, B.C y → B.earlier y x → ¬P y

theorem select {P : M.R → Prop} (p : Simple (realCtx M) P)
    (e : ∃ x, B.C x ∧ P x) : ∃! x, B.Least P x := by
  obtain ⟨F,h⟩ := p.realizeR B.low
  obtain ⟨x,c,l⟩ := e
  obtain ⟨y,d,t,m⟩ := B.canonical_wf F ⟨_,c,(h _).mpr l⟩
  refine ⟨y,⟨d,(h _).mp t,fun z g u r => m z g u ((h z).mpr r)⟩,?_⟩
  rintro z ⟨g,w,k⟩
  rcases B.total g d with a|a|a
  · exact (m z g a ((h _).mpr w)).elim
  · exact a
  exact (k y d a ((h _).mp t)).elim

theorem select_def {P : X → M.R → Prop} {r : X → M.R} (t : Term Γ.real r)
    (p : ∀ {Y : Type} {Δ : Local.Ctx M Y} (π : Y → X), Local.Map Δ Γ π →
      ∀ x : Y → M.R, Term Δ.real x → Simple Δ (fun y => P (π y) (x y))) :
    Simple Γ (fun x => B.Least (P x) (r x)) := by
  refine (B.c_def t).and ((p id (Local.Map.refl _) _ t).and (Local.allR ?_))
  intro Y Δ π m y u
  exact (B.c_def u).imp ((B.ord_def u (m.real t)).imp (p _ m y u).neg)

#print axioms ord_def
#print axioms canonical_wf
#print axioms select
#print axioms select_def
end Ground
end GapStudy.ThreeSort.Local
