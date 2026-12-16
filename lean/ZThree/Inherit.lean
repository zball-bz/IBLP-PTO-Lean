import ZThree.FunctionSet

/-!
Enumeration and power-set witnesses do not disappear on passing
to an initial cardinal segment. An arbitrary graph is first
restricted to the displayed domain and codomain. That restriction
belongs to the smaller universe by the hereditary size calculation.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W U : Scope D}
    {a b μ x : Obj D} {r : ℕ} {S T : Space D}

theorem Covers.restrict_graph (p : Covers W a b) (u : W.has a) (v : W.has b) :
    ∃ g, W.has g ∧ Sub g (product a b) ∧ Onto a b g := by
  obtain ⟨f,t,h⟩ := p
  obtain ⟨g,w,e⟩ := ((Mark.id W).mem (Mark.const t)).sep (Scope.product u v)
  refine ⟨_,w,fun _ l => ((e _).mp l).1,?_,?_⟩
  · intro y m
    obtain ⟨x,k,s⟩ := h.1 _ m
    exact ⟨_,k,(e _).mpr ⟨(pair_mem_product _ _ _ _).mpr ⟨k,m⟩,s⟩⟩
  exact fun _ k _ m _ n l r => h.2 _ k _ m _ n ((e _).mp l).2 ((e _).mp r).2

theorem Covers.up (p : Covers W a b) (h : Within W U) : Covers U a b := by
  obtain ⟨g,t,e⟩ := p
  exact ⟨g,h t,e⟩

theorem scope_within (u : W.has (level S)) (l : Limit S) :
    Within (.atLimit S l) W := fun _ h => Scope.down u ((mem_level _ _).mpr h)

theorem Cardinal.has_subset (k : Cardinal W μ (ordinal S)) (s : Schemas W (r+1))
    (n : Numerical W) (p : Reservoir W μ) (u : Inside S a) (v : W.has b) (l : Sub b a) :
    Inside S b := by
  obtain ⟨T,e,h⟩ := earlier_stage (k.limit s p) u
  exact k.subset s n p e v fun _ m => (mem_level _ _).mpr (h.down (l _ m))

theorem Cardinal.inherit_cover (k : Cardinal W μ (ordinal S)) (s : Schemas W (r+1))
    (n : Numerical W) (p : Reservoir W μ) (l : Limit S)
    (u : Inside S a) (v : Inside S b) :
    Covers (.atLimit S l) a b ↔ Covers W a b := by
  have h := scope_within (Scope.lower_level k.1) l
  refine ⟨fun e => e.up h,?_⟩
  intro e
  obtain ⟨g,t,w,q⟩ := e.restrict_graph (h u) (h v)
  exact ⟨_,k.has_subset s n p (in_product l u v) t w,q⟩

theorem Cardinal.inherit_first {K : Space D} (k : Cardinal W μ (ordinal S))
    (w : Working W (r+1) (ordinal K)) (p : Reservoir W μ)
    (l : Limit S) (h : K < S) :
    Cardinal (.atLimit S l) (omegaObj D) (ordinal K) := by
  have a := inside_ordinal.mpr h
  have b := a.down w.omega_lt
  refine ⟨a,ordinal_ord _,fun n => w.not_small (n.up (scope_within (Scope.lower_level k.1) l)),?_⟩
  intro x m
  exact (k.inherit_cover w.schemas w.numbers p l b (a.down m)).mpr (w.small m)

#print axioms Cardinal.inherit_cover
#print axioms Cardinal.inherit_first
end GapStudy.ThreeSort.Local.Obj
