/-
Adapted from OneYTruth/Gap/AuxEnumerate.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here ground predicates use
the low language of a three-sorted model with arbitrary family parameters.
-/
import GapNext.RichHead
/-! A family with a single number index and values closed under membership
is a set, even if its definition uses the full auxiliary language. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
    {A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)} {P Q : X → Prop}

open SetTree (Obj Expr node mem)

structure Enumeration (B : ThreeSort.Model) (A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)) where
  read : B.N → Obj A → Prop
  test : ∀ {X : Type} {Γ : Ctx B X} {i : X → B.N} {x : X → Obj A},
    Term Γ.num i → Object Γ x → Simple Γ (fun y => read (i y) (x y))
  single : ∀ {i x y}, read i x → read i y → x = y
  down : ∀ {i x y}, read i x → mem y x → ∃ j, read j y

namespace Enumeration
variable (h : LowCA B)
variable (C : Enumeration B A)

def edge (i j : B.N) := ∃ x y, C.read i x ∧ C.read j y ∧ mem x y

theorem edge_def {Γ : Ctx B X} {i j : X → B.N}
    (a : Term Γ.num i) (b : Term Γ.num j) : Simple Γ (fun x => C.edge (i x) (j x)) := by
  refine exObj ?_
  intro Y Δ π m x k
  refine exObj ?_
  intro Z Θ ρ n y l
  have v := k.comp (map_old n)
  exact (C.test ((m.trans n).num a) v).and
    ((C.test ((m.trans n).num b) l).and (Simple.of_old (v.mem l)))

include h
theorem ind : Induct (Arithmetic.Reals B) C.edge := by
  intro P p s
  let Q (x : Obj A) := ∀ i, C.read i x → P i
  have d : Class (B:=B) Q := by
    intro X Γ x l
    refine allN ?_
    intro Y Δ π m i a
    exact (C.test a (l.comp (map_old m))).imp (Simple.of_old
      (SetTree.Def.mem A (Γ:=Δ.old) a (Term.const (⟨P,p⟩ : SetTree.R (Arithmetic.Reals B)))))
  have r : ∀ x, Q x := by
    refine Class.induct h (P:=Q) d ?_
    intro x l i t
    apply s
    rintro j ⟨y,z,a,k,e⟩
    obtain rfl := C.single k t
    exact l _ e _ a
  intro i
  apply s
  rintro j ⟨x,y,a,_,_⟩
  exact r _ _ a

theorem graph : ∃ g : SetTree.Diagram A, ∀ i j, SetTree.Link g i j ↔ C.edge i j := by
  let P := fun z => ∃ i j, A.raw.pair i j = z ∧ C.edge i j
  have p : (Arithmetic.Reals B) P := by
    refine close h ?_
    intro X Γ x a
    refine exN ?_
    intro Y Δ π m i b
    refine exN ?_
    intro Z Θ ρ n j c
    exact (Simple.of_old (SetTree.Def.pair A (Γ:=Θ.old) (n.num b) c
      ((m.trans n).num a))).and (C.edge_def (n.num b) c)
  let r : SetTree.R (Arithmetic.Reals B) := ⟨P,p⟩
  have k (x y : B.N) : SetTree.Edge A r x y ↔ C.edge x y :=
    ⟨fun ⟨_,_,l,t⟩ => by obtain ⟨rfl,rfl⟩ := SetTree.pair_inj A l; exact t,
      fun t => ⟨_,_,rfl,t⟩⟩
  have eq : SetTree.Edge A r = C.edge := funext fun i => funext fun j => propext (k i j)
  exact ⟨⟨r,eq.symm ▸ C.ind h⟩,k⟩
theorem agree {g : SetTree.Diagram A} (e : ∀ i j, SetTree.Link g i j ↔ C.edge i j) :
    ∀ i x, C.read i x → node g i = x := by
  let P (i : B.N) := ∀ x, C.read i x → node g i = x
  have d : (Arithmetic.Reals B) P := by
    refine close h ?_
    intro X Γ f a
    refine allObj ?_
    intro Y Δ π m x b
    exact (C.test (m.num a) b).imp
      (Simple.of_old ((SetTree.node_def (Δ.old) g _ (m.num a)).expr.eq b))
  refine g.ind _ d ?_
  intro i t x l
  apply SetTree.ext
  intro y
  rw [SetTree.mem_node]
  constructor
  · rintro ⟨j,b,rfl⟩
    obtain ⟨u,z,a,k,w⟩ := (e _ _).mp b
    obtain rfl := C.single k l
    rw [t _ b u a]
    exact w
  intro b
  obtain ⟨j,k⟩ := C.down l b
  have z := (e _ _).mpr ⟨_,_,k,l,b⟩
  exact ⟨_,z,t _ z _ k⟩

theorem collect : ∃ t, ∀ x, mem x t ↔ ∃ i, C.read i x := by
  obtain ⟨g,e⟩ := C.graph h
  have r := C.agree h e
  have d : (Arithmetic.Reals B) (fun i => ∃ x, C.read i x) := by
    refine close h ?_
    intro X Γ f l
    refine exObj ?_
    intro Y Δ π m x a
    exact C.test (m.num l) a
  obtain ⟨t,p⟩ := SetTree.box g d
  refine ⟨t,fun x => (p x).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,⟨y,l⟩,rfl⟩
    exact ⟨i,(r _ _ l).symm ▸ l⟩
  rintro ⟨i,l⟩
  exact ⟨i,⟨x,l⟩,r _ _ l⟩

theorem noOrdinals (e : ∀ x, SetTree.Build.Ord x ↔ ∃ i, C.read i x) : False := by
  obtain ⟨t,b⟩ := C.collect h
  have r (x) := (b x).trans (e x).symm
  have o : SetTree.Build.Ord t :=
    ⟨fun x m y a => (r y).mpr (SetTree.Build.member_ord ((r x).mp m) a),
      fun x m => ((r x).mp m).1⟩
  exact SetTree.irrefl _ ((r t).mpr o)

#print axioms noOrdinals
end Enumeration
end GapStudy.GapNext.Rich

