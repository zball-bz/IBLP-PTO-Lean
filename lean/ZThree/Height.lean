import ZThree.Letters

/-!
Height names are pairs of admitted families. Their domain is a
subclass of the constructible reals. A code is tested without any
family quantifier, including the well-order part.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {X : Type} {Γ : Ctx M X}
  {P : M.R → Prop} {E : M.R → M.R → Prop} {B : Alphabet M}

structure Linear (M : Model) (P : M.R → Prop) (E : M.R → M.R → Prop) : Prop where
  irrefl : ∀ x, P x → ¬ E x x
  trans : ∀ x y z, P x → P y → P z → E x y → E y z → E x z
  tri : ∀ x y, P x → P y → E x y ∨ x=y ∨ E y x

def Eligible (B : Alphabet M) (p e : M.F) : Prop :=
  (∀ x, M.upper x p → B.C x) ∧ Linear M (fun x => M.upper x p) (B.edge e) ∧
  ∀ q, ¬ Stream B (fun x => M.upper x p) (B.edge e) q

theorem linear_def {d r : X → M.F} (B : Alphabet M)
    (a : Term Γ.fam d) (b : Term Γ.fam r) :
    Simple Γ (fun w => Linear M (fun x => M.upper x (d w)) (B.edge (r w))) := by
  let I := fun w => ∀ x, M.upper x (d w) → ¬ B.edge (r w) x x
  let T := fun w => ∀ x y z, M.upper x (d w) → M.upper y (d w) → M.upper z (d w) →
    B.edge (r w) x y → B.edge (r w) y z → B.edge (r w) x z
  let C := fun w => ∀ x y, M.upper x (d w) → M.upper y (d w) →
    B.edge (r w) x y ∨ x=y ∨ B.edge (r w) y x
  have i : Simple Γ I := by
    refine allR ?_
    intro Y Δ π m x h
    exact (Simple.elem h (m.fam a)).imp (B.edge_def (m.fam b) h h).neg
  have t : Simple Γ T := by
    refine allR ?_
    intro Y Δ π m x h
    refine allR ?_
    intro Z Θ ρ n y k
    refine allR ?_
    intro U Ξ σ s z l
    let f := n.trans s
    let e := m.trans f
    have x' := f.real h
    have y' := s.real k
    have d' := e.fam a
    have r' := e.fam b
    exact (Simple.elem x' d').imp ((Simple.elem y' d').imp ((Simple.elem l d').imp
      ((B.edge_def r' x' y').imp ((B.edge_def r' y' l).imp (B.edge_def r' x' l)))))
  have c : Simple Γ C := by
    refine allR ?_
    intro Y Δ π m x h
    refine allR ?_
    intro Z Θ ρ n y k
    have x' := n.real h
    have d' := (m.trans n).fam a
    have r' := (m.trans n).fam b
    exact (Simple.elem x' d').imp ((Simple.elem k d').imp ((B.edge_def r' x' k).or
      ((Simple.eqR x' k).or (B.edge_def r' k x'))))
  exact (i.and (t.and c)).congr fun _ =>
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.irrefl,h.trans,h.tri⟩⟩

theorem eligible_def {d r : X → M.F} (B : Alphabet M)
    (a : Term Γ.fam d) (b : Term Γ.fam r) :
    Simple Γ (fun w => Eligible B (d w) (r w)) := by
  unfold Eligible
  refine Simple.and (allR ?_) ((linear_def B a b).and (allR ?_))
  · intro Y Δ π m x h
    exact (Simple.elem h (m.fam a)).imp (B.c_def h)
  intro Y Δ π m q h
  unfold Stream
  refine Simple.neg (Simple.and (allN ?_) (allN ?_))
  · intro Z Θ ρ n i k
    exact (B.col_def (real (n.real h)) (num k)).elem ((m.trans n).fam a)
  intro Z Θ ρ n i k
  have s := real (n.real h)
  exact (B.col_def s ((num k).next B)).edge B (B.col_def s (num k)) ((m.trans n).fam b)

structure Height (B : Alphabet M) where
  carrier : M.F
  rel : M.F
  checked : Eligible B carrier rel

namespace Height
variable (A : Height B) {x y z : M.R}

def has (x : M.R) := M.upper x A.carrier
def lt (x y : M.R) := B.edge A.rel x y

theorem has_def : Unary (M:=M) A.has := fun a => Simple.elem a (Term.const _)
theorem lt_def : Binary (M:=M) A.lt := fun a b => B.edge_def (Term.const _) a b

theorem supported (h : A.has x) : B.C x := A.checked.1 x h

theorem wf : InternalWF M A.has A.lt :=
  (B.criterion A.has_def A.lt_def A.checked.1).mp A.checked.2.2

theorem irrefl (x : M.R) (a : A.has x) : ¬ A.lt x x := A.checked.2.1.irrefl x a

theorem trans (a : A.has x) (b : A.has y) (c : A.has z)
    (u : A.lt x y) (v : A.lt y z) : A.lt x z := A.checked.2.1.trans _ _ _ a b c u v

theorem tri (a : A.has x) (b : A.has y) : A.lt x y ∨ x=y ∨ A.lt y x :=
  A.checked.2.1.tri _ _ a b

theorem asymm (a : A.has x) (b : A.has y) (u : A.lt x y) (v : A.lt y x) : False :=
  A.irrefl _ a (A.trans a b a u v)

theorem make (p : Unary (M:=M) P) (e : Binary (M:=M) E)
    (c : ∀ x, P x → B.C x) (l : Linear M P E) (w : InternalWF M P E) :
    ∃ H : Height B, (∀ x, H.has x ↔ P x) ∧ ∀ x y, H.lt x y ↔ E x y := by
  obtain ⟨d,v⟩ := unary_family B.low p
  obtain ⟨r,t⟩ := binary_family B e
  have a : (fun x => M.upper x d) = P := funext fun x => propext (v x)
  have b : B.edge r = E := funext fun x => funext fun y => propext (t x y)
  have ok : Eligible B d r := by
    refine ⟨fun x h => c x ((v x).mp h),?_,?_⟩
    · rw [a,b];exact l
    rw [a,b];exact w.no_stream B
  exact ⟨⟨d,r,ok⟩,v,t⟩

theorem initial (a : M.R) :
    ∃ H : Height B, (∀ x, H.has x ↔ A.has x ∧ A.lt x a) ∧ ∀ x y, H.lt x y ↔ A.lt x y := by
  let P := fun x => A.has x ∧ A.lt x a
  have p : Unary (M:=M) P := fun h => (A.has_def h).and (A.lt_def h (Term.const _))
  refine make p A.lt_def (fun _ h => A.supported h.1)
    ⟨fun x h => A.irrefl x h.1,fun _ _ _ h k m => A.trans h.1 k.1 m.1,
     fun _ _ h k => A.tri h.1 k.1⟩ ?_
  intro F ne
  obtain ⟨G,s⟩ := unary_family B.low (P:=fun z => P z ∧ M.upper z F)
    (fun h => (p h).and (Simple.elem h (Term.const _)))
  obtain ⟨x,l,v⟩ := ne
  obtain ⟨y,_,u,t⟩ := A.wf G ⟨x,l.1,(s _).mpr ⟨l,v⟩⟩
  obtain ⟨m,h⟩ := (s y).mp u
  exact ⟨_,m,h,fun _ k e p => t _ k.1 e ((s _).mpr ⟨k,p⟩)⟩

#print axioms eligible_def
#print axioms wf
#print axioms make
#print axioms initial
end Height
end GapStudy.ThreeSort.Local
