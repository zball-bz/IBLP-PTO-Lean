import ZThree.NoPath
import IBLPHistory.Lower

/-!
The internal well-foundedness obligation at a fixed starting diagram.
A proof of it on the interpreted working scope rules out runs coded
by any real of the original three-sort structure. Even the set of
states need not consist of reachable ones, provided it is closed
under the actual transition at each of its numerical members.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function Encodable IBLP History
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {F : M.N → M.N} {r : ℕ} {X : Diagram}

def Initial (D : Basis M) (X : Diagram) :=
  OmegaY.PTO.Sentence.num D.B.ar.raw (encode X)

def Certified (W : Scope D) (X : Diagram) :=
  ∃ a : Obj D, W.has a ∧ mem (natObj D (Initial D X)) a ∧
    ∃ R : Obj D → Obj D → Prop, LocalRelation W R ∧ Well W a R ∧
      ∀ i j, mem (natObj D i) a → M.pred stepIndex i j →
        mem (natObj D j) a ∧ R (natObj D j) (natObj D i)

theorem Certified.terminates (p : Certified W X) (s : Schemas W (r+1)) :
    Terminates M D.B.ar.raw X := by
  obtain ⟨a,t,l,R,d,w,h⟩ := p
  rintro ⟨f,u,e,z,v⟩
  have g : GraphIn D f u := e
  have q : f D.B.zero=Initial D X := z
  have m := path_closure g (a:=a) (q.symm ▸ l) (fun i k => (h _ _ k (v i)).1)
  exact w.blocks s t d g m fun i => (h _ _ (m _) (v i)).2

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local
open IBLP History
variable {X : Diagram} {r : ℕ}

theorem semantic_of_internal
    (h : ∀ {M : Model}, History.TrueArithmetic M →
      ∀ D : Basis M, ∀ [OrderedBasis D], ∀ W κ, Obj.Working W (r+1) κ →
        Obj.Certified (D:=D) W X) :
    History.Semantic (r+1) X := by
  intro M _ t p A
  obtain ⟨D,l,e,W,κ,k⟩ := same_arithmetic A t
  rw [←e]
  exact (h p D W κ k).terminates k.schemas

#print axioms Obj.Certified.terminates
#print axioms semantic_of_internal
end GapStudy.ThreeSort.Local
