import KPLevels.Consolidate

/-! The collapse map, its transitive range and its graph are
sets. Pointwise recursion is justified by the compatible chart
certificates rather than by external well-foundedness. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

structure Collapse (V : Relation U) (d b f : U) : Prop where
  onto : ∀z, Mem V z b ↔ ∃x, Graph.Entry V f x z
  domain : ∀x, Mem V x d ↔ ∃z, Graph.Entry V f x z
  single : ∀ ⦃x z t⦄, Graph.Entry V f x z → Graph.Entry V f x t → z=t
  shows : ∀ ⦃x z⦄, Graph.Entry V f x z → Expresses V d f x z

theorem KP.collapse (M : KP V) [Nonempty U] (d : U) : ∃ b f, Collapse V d b f := by
  obtain ⟨p,t⟩ := M.collection (check_Reports (.const d) (ident.fst id) (.snd _ _))
    d (M.reports d)
  obtain ⟨a,b,f,C⟩ := M.consolidate d p
  refine ⟨b,f,?_,?_,fun _ _ _ => C.single M,?_⟩
  · intro z
    exact (C.image _).trans (exists_congr fun _ => (C.graph _ _).symm)
  · intro x
    constructor
    · intro m
      obtain ⟨z,e⟩ := traced_iff.mp (t _ m)
      exact ⟨z,(C.report m e).2⟩
    rintro ⟨z,l⟩
    exact ((C.active _).mp ((C.graph _ _).mp l).1).1
  intro x z v
  exact (C.valid ((C.active _).mp ((C.graph _ _).mp v).1).1 v).2

namespace Collapse
variable (K : Collapse V d b f)
include K

theorem dom (m : Graph.Entry V f x z) : Mem V x d := (K.domain x).mpr ⟨_,m⟩

theorem val (m : Graph.Entry V f x z) : Mem V z b := (K.onto z).mpr ⟨_,m⟩

theorem trans : Head.Trans V b := by
  intro x m y t
  obtain ⟨z,p⟩ := (K.onto x).mp m
  obtain ⟨u,_,_,e⟩ := (K.shows p).2 _ t
  exact K.val e

theorem push (u : Graph.Entry V f x z) (v : Graph.Entry V f y t)
    (p : Mem V x y) : Mem V z t := by
  obtain ⟨w,j,k⟩ := (K.shows v).1 _ (K.dom u) p
  exact K.single k u ▸ j

theorem injective (M : KP V) [Nonempty U] (e : ExtPart V d)
    (p : Graph.Entry V f x z) (q : Graph.Entry V f y z) : x=y := by
  have l : Def V {id} (fun x => ∀ z, Mem V z b → Graph.Entry V f x z →
      ∀y, Mem V y d → Graph.Entry V f y z → x=y) := by kp_form
  refine M.induction (.small l) ?_ x z (K.val p) p y (K.dom q) q
  intro x ih z _ u y _ v
  apply e _ (K.dom u) _ (K.dom v)
  intro t m
  constructor
  · intro j
    obtain ⟨a,r,h⟩ := (K.shows u).1 _ m j
    obtain ⟨s,w,i,g⟩ := (K.shows v).2 _ r
    exact (ih _ j _ (K.val h) h _ w g).symm ▸ i
  intro j
  obtain ⟨a,r,h⟩ := (K.shows v).1 _ m j
  obtain ⟨s,_,i,g⟩ := (K.shows u).2 _ r
  exact ih _ i _ (K.val h) g _ m h ▸ i

theorem iff_mem (M : KP V) [Nonempty U] (e : ExtPart V d)
    (u : Graph.Entry V f x z) (v : Graph.Entry V f y t) : Mem V x y ↔ Mem V z t := by
  refine ⟨K.push u v,?_⟩
  intro h
  obtain ⟨r,_,a,v⟩ := (K.shows v).2 _ h
  exact K.injective M e v u ▸ a

theorem numbers (M : KP V) [Nonempty U] (o : Head.Ord V w) (s : Sub V w d) :
    ∀x, Mem V x w → Graph.Entry V f x x := by
  have p : Def V {id} (fun x => Mem V x w → Graph.Entry V f x x) := by kp_form
  refine M.induction (.small p) ?_
  intro x ih m
  obtain ⟨z,v⟩ := (K.domain x).mp (s _ m)
  have e : x=z := by
    apply M.facts.ext
    intro y
    constructor
    · intro n
      exact K.push (ih _ n (o.1 _ m _ n)) v n
    intro n
    obtain ⟨t,_,k,j⟩ := (K.shows v).2 _ n
    exact K.single (ih _ k (o.1 _ m _ k)) j ▸ k
  rwa [← e] at v

theorem fixed (M : KP V) [Nonempty U] (o : Head.Ord V w) (s : Sub V w d)
    (m : Mem V x d) (l : Sub V x w) : Graph.Entry V f x x := by
  obtain ⟨z,v⟩ := (K.domain x).mp m
  have e : x=z := by
    apply M.facts.ext
    intro y
    constructor
    · intro n
      exact K.push (K.numbers M o s _ (l _ n)) v n
    intro n
    obtain ⟨t,_,k,j⟩ := (K.shows v).2 _ n
    exact K.single (K.numbers M o s _ (l _ k)) j ▸ k
  rwa [← e] at v

theorem small (M : KP V) [Nonempty U] (ow : Head.Ord V w) (m : Injection V d w g) (u : Sub V a b) :
    ∃k, Injection V a w k := by
  let R := fun x i => ∃y, Mem V y d ∧ Graph.Entry V f y x ∧ Graph.Entry V g y i
  have r : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by unfold R;kp_form
  suffices h : Nonempty (Labeling V a w) from h.elim (fun t => t.pin M ow)
  refine ⟨R,r,?_,?_⟩
  · intro x v
    obtain ⟨y,n⟩ := (K.onto x).mp (u x v)
    obtain ⟨i,l,q⟩ := m.1 y (K.dom n)
    exact ⟨i,l,y,K.dom n,n,q⟩
  rintro x y i _ _ _ ⟨t,_,p,r⟩ ⟨s,_,k,m0⟩
  obtain rfl := m.2.2 _ _ _ r m0
  exact K.single p k

#print axioms KP.collapse
#print axioms injective
#print axioms fixed
end Collapse
end
end GapStudy.Separation
