import ZThree.Stability

/-! A stable cutoff is a limit strictly beyond the index set
when the latter is itself a stage. Each individual object below it
has all its predecessors enumerated by a graph in the first window.
-/
namespace GapStudy.ThreeSort.Local
open Space Function
variable {M : Model} {D : Basis M} {G S T U V : Space D} {i : M.R}

theorem Space.last_eq (a : S.h.has i) (h : ∀ j, S.h.has j → ¬ S.h.lt i j) :
    Height.Eqv S.h (S.atPoint i).next.h := by
  refine ⟨Height.le_of_cuts D.t ?_,next_le.mpr (at_lt a)⟩
  intro j k
  refine (lt_next (S:=S.atPoint j) (T:=S.atPoint i)).mpr ?_
  exact Space.le_iff.mpr fun l => h j k ((at_lt_at a k).mp l)

namespace Obj
variable [OrderedBasis D] {μ x : Obj D}

theorem Scope.to_larger {a b : Obj D} {l : Limit U} {k : Limit V}
    (h : U ≤ V) (p : Covers (.atLimit U l) a b) : Covers (.atLimit V k) a b := by
  obtain ⟨g,u,m⟩ := p
  exact ⟨g,Inside.up u h,m⟩

theorem CutOff.above (h : CutOff (level G) T U V) : G < T := by
  refine Space.lt_iff.mpr fun e => h.miss ?_
  refine (Covers.refl (U:=.atLimit V h.high) (Inside.up h.base h.rise.1)).sub ?_
  intro x m
  exact (mem_level _ _).mpr (((mem_level _ _).mp m).up e)

theorem CutOff.limit (h : CutOff μ T U V) (m : Pool μ) : Limit T := by
  have u := h.rise.1
  have w : Inside V (level T) := level_lower (Height.Lt.trans h.lt h.rise)
  constructor
  · by_contra n
    apply h.miss
    refine (Covers.refl (U:=.atLimit V h.high) (Inside.up h.base u)).sub ?_
    intro x e
    obtain ⟨j,rfl⟩ := (mem_level _ _).mp e
    obtain ⟨i,d⟩ := birth j
    exact (n ⟨i,d.1⟩).elim
  intro i a
  by_contra! n
  have q := at_lt a
  have p := level_eq (T:=(T.atPoint i).next) (last_eq a n)
  apply h.miss
  rw [p] at w ⊢
  exact level_cover m (Inside.up h.base u)
    (level_lower (Height.Lt.trans q (Height.Lt.trans h.lt h.rise))) w
    (Scope.to_larger u (h.lower _ q))

theorem CutOff.covers (h : CutOff μ T U V) (a : Inside T x) (m : Pool μ) :
    ∃ g, Inside U g ∧ Sweep μ x g := by
  obtain ⟨A,l,v⟩ := earlier_stage (h.limit m) a
  obtain ⟨g,b,f⟩ := h.lower _ l
  exact ⟨g,b,Sweep.level f v⟩

theorem CutOff.indexed (h : CutOff μ T U V) (a : Inside T x) (m : Pool μ) :
    Covers (.atLimit U h.low) μ x := by
  obtain ⟨A,l,v⟩ := earlier_stage (h.limit m) a
  exact (h.lower _ l).sub fun z q => (mem_level _ _).mpr (v.down q)

#print axioms CutOff.limit
#print axioms CutOff.indexed
end Obj
end GapStudy.ThreeSort.Local
