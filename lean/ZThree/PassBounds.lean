import ZThree.Pass

/-! Enumeration at a fixed position is exactly comparison with
the critical ordinal. Bounded-output candidates lie at any fixed
position containing the bound. -/
namespace GapStudy.ThreeSort.Local.Obj.Branch
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T Y Z : Space D} {P a b g h x y u w : Obj D}
    {v : Generic W K P} {r : ℕ}

theorem ListedAt.low (l : ListedAt a b) (h : Working W (r+1) (ordinal K))
    (t : W.has b) (o : Ordinal a) : mem a (ordinal K) := by
  obtain ⟨g,m,q⟩ := l
  have c : Countable W (lowerSet a) := ⟨_,Scope.lower t m,q.2⟩
  exact (h.member_iff o).mpr (c.sub fun _ e => (lower_iff _ _).mpr (earlier e))

theorem listed_iff (h : Working W (r+1) (ordinal K)) (p : FixedPos W K (ordinal T))
    (t : W.has (ordinal T)) (o : Admits a) :
    ListedAt a (ordinal T) ↔ mem a (ordinal K) := by
  refine ⟨fun d => d.low h t o.1.1,?_⟩
  intro m
  obtain ⟨S,rfl⟩ := all_ordinals o.1.1
  have z : ∃ x, mem x (level S) := ⟨_,(mem_level _ _).mpr
    (inside_ordinal.mpr (ordinal_lt.mp o.2))⟩
  obtain ⟨g,u,d⟩ := h.full_list (level_lower (ordinal_lt.mp m)) z
  exact ⟨_,(before_ordinal _ _).mpr (u.up p.large),by rw [lower_ordinal];exact d⟩

theorem ListedAt.smaller (h : ListedAt a (ordinal T)) (t : Limit T)
    (o : Inside T (omegaObj D)) (u : Inside T x) (z : before x a)
    (p : before (omegaObj D) x) : ListedAt x (ordinal T) := by
  obtain ⟨g,m,q⟩ := h
  have d : Countable (Scope.atLimit T t) (lowerSet a) :=
    ⟨g,(before_ordinal _ _).mp m,q.2⟩
  have f : Sub (lowerSet x) (lowerSet a) := fun _ n =>
    (lower_iff _ _).mpr (trans ((lower_iff _ _).mp n) z)
  obtain ⟨y,k,l⟩ := (d.sub f).total o (lower_owned (W:=.atLimit T t) u)
    ⟨_,(lower_iff _ _).mpr p⟩
  exact ⟨_,(before_ordinal _ _).mpr k,l⟩

theorem Arrow.cut (d : Arrow v a (ordinal T) u w g) (s : v.position (ordinal T))
    (k : v.position x) (z : before x a) (m : Inside T x) (l : before u x) :
    Arrow v x (ordinal T) u w (trim x g) := by
  have t := (limit_iff _).mp s.allowed.1
  have o := (mem_ordinal _ _).mp s.allowed.2
  exact ⟨d.toPass.lower l,(before_ordinal _ _).mpr
    (trim_inside t m ((before_ordinal _ _).mp d.held.1)),
    d.held.2.smaller t o.1 m z (earlier k.allowed.2)⟩

def Limited (h g : Obj D) := ∀ ⦃x y⦄, At g x y → before y h

theorem limited_prune (h g : Obj D) : Limited h (prune h g) :=
  fun _ _ k => (at_prune.mp k).1

theorem Arrow.fits (d : Arrow v a b u w g) (m : W.has b) (o : v.position a)
    (s : W.has (ordinal S)) (z : FixedPos W K (ordinal S))
    (r : Limited h g) (x : Inside S h) :
    Arrow v a (ordinal S) u w g := by
  have l := v.force.data.toWorking
  have q := d.held.2.low l m o.ord
  obtain ⟨Y,rfl⟩ := all_ordinals o.ord
  have k := d.toSegment.high l (ordinal_lt.mp q) s z (Scope.lower m d.held.1)
    rfl (fun _ _ p => x.before (r p))
  exact ⟨d.toPass,(before_ordinal _ _).mpr k,(listed_iff l z s o.allowed).mpr q⟩

#print axioms Arrow.fits
#print axioms Arrow.cut
end GapStudy.ThreeSort.Local.Obj.Branch
