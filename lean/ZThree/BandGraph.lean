import ZThree.Bands

/-! Simultaneous bounds for all internal trial lengths, extracted
from the one Delta-one upper bound. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T : Space D} {d y z x a b c : Obj D} {r : ℕ}
    {f γ : Obj D → Obj D}

namespace HighStep

theorem Values.graph_mid (p : Prepared W (r+1) K) (v : Values W K d y f) (i : M.N) :
    SetMap W (ordinal K) (fun z => f (mid D i z)) := by
  obtain ⟨g,u,e⟩ := v.graph
  let R := fun a b => ∃ k, before k g ∧ At g k b ∧
    ∃ z, before z k ∧ k=pair (natObj D i) z ∧ Prev a z
  have h : Link W R := by
    intro X τ x y l m
    refine exEarlier (Mark.const u) ?_
    intro Y υ π n k t
    refine ((Mark.const u).entry t (n.mark m)).and (exEarlier t ?_)
    intro Z ξ ρ c v q
    have j := Mark.const (τ:=ξ) (Scope.down p.numbers.omega (nat_mem D i))
    exact ((c.mark t).pair j q).and ((prev_low ((n.trans c).mark l) q).fast)
  obtain ⟨b,m,s⟩ := h.table p.first.1 (Scope.union (Scope.union u))
  refine ⟨_,m,fun x y => (s _ _).trans ⟨?_,?_⟩⟩
  · rintro ⟨l,_,k,_,r,z,_,rfl,rfl⟩
    exact ⟨l,((e _ _).mp r).2⟩
  rintro ⟨l,rfl⟩
  have a := (e _ _).mpr ⟨mid_in p i l,rfl⟩
  exact ⟨l,(union_pair a).2,_,a.bounds.1,a,_,(before_pair _ _).2,rfl,rfl⟩

theorem Values.band (p : Prepared W (r+1) K) (v : Values W K d y f)
    (i : M.N) (s : ordinal S=f (first D i)) (t : ordinal T=f (last K i)) :
    Band W K S T (fun z => f (mid D i z)) := by
  have f₀ := first_in p i
  have f₁ := last_in K i
  refine ⟨v.graph_mid p i,t.symm ▸ v.graph.output f₁,t.symm ▸ v.high _ f₁,
    fun _ m => v.high _ (mid_in p i m),?_,?_,?_⟩
  · intro a m
    rw [s]
    exact v.higher _ _ f₀ (mid_in p i m) (first_mid _ m)
  · intro a m
    rw [t]
    exact v.higher _ _ (mid_in p i m) f₁ (mid_last p i m)
  intro x z m n l
  exact v.higher _ _ (mid_in p i m) (mid_in p i n) (mid_lt _ (member_ord (ordinal_ord _) n) l)

theorem Ceiling.bands (p : Prepared W (r+1) K) (u : W.has d) (k : Ceiling W K d y) :
    ∃ β δ : M.N → Space D, ∃ γ : M.N → Obj D → Obj D,
      ∀ i, W.has (ordinal (β i)) ∧ High W K (ordinal (β i)) ∧ Inside (β i) d ∧
        Band W K (β i) (δ i) (γ i) ∧ δ i < β (D.B.succ i) ∧ mem (ordinal (δ i)) y := by
  obtain ⟨_,f,v⟩ := k.values p u
  choose β h using fun i => all_ordinals (v.high _ (first_in p i)).1.1
  choose δ t using fun i => all_ordinals (v.high _ (last_in K i)).1.1
  refine ⟨β,δ,fun i z => f (mid D i z),?_⟩
  intro i
  have a := first_in p i
  have b := last_in K i
  refine ⟨(h i).symm ▸ v.graph.output a,(h i).symm ▸ v.high _ a,?_,
    v.band p i (h i) (t i),?_,(t i).symm ▸ v.bound _ b⟩
  · exact (before_ordinal _ _).mp ((h i).symm ▸ v.lower _ a)
  apply ordinal_lt.mp
  rw [t,h]
  exact v.higher _ _ b (first_in p _) (next_first _ _)

end HighStep
#print axioms HighStep.Ceiling.bands
end GapStudy.ThreeSort.Local.Obj
