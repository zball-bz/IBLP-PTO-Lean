import ZThree.Inverse

/-! The inverse collapse graph and all restrictions needed at
positions above the critical point occur in the prescribed target
stages. Each such stage also contains a numerical enumeration
of the corresponding smaller stage.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A B L S T : Space D} {P t p q r x : Obj D}
    {f j : Obj D → Obj D} {n : ℕ}

structure LocalMap (S T : Space D) (j : Obj D → Obj D) : Prop where
  into : ∀ x, Inside S x → Inside T (j x)
  graph : ∃ g, Inside T g ∧ GraphOf (level S) j g
  list : ∃ g, Inside T g ∧ Surjects (omegaObj D) (level S) g

theorem FixedPos.limit (h : Working W (n+1) (Obj.ordinal K))
    (p : FixedPos W K (ordinal T)) : Limit T :=
  (limit_iff _).mp (p.allowed h).1

theorem FixedPos.large (p : FixedPos W K (ordinal T)) : K ≤ T :=
  Space.le_iff.mpr fun h => p.not_lower (ordinal_lt.mpr h)

theorem FixedPos.closed (h : Working W (n+1) (Obj.ordinal K))
    (p : FixedPos W K (ordinal T)) (u : W.has (ordinal T))
    (c : W.has x) (m : Countable W x) (l : Sub x (level T)) : Inside T x := by
  rcases p with e|p
  · have y := (ordinal_eq.mp e)
    have v : Sub x (level K) := (level_eq y) ▸ l
    exact (h.closed c v m).up y.2
  exact p.closes h u c m l

theorem map_local (h : Working W (n+1) (ordinal K)) (d : SetMap W (level S) j)
    (l : S < K) (b : counts D < S) (t : FixedPos W K (ordinal T))
    (u : W.has (ordinal T)) (m : ∀ x, Inside S x → Inside T (j x)) :
    LocalMap S T j := by
  have k := level_lower l
  have a := Scope.down (Scope.lower_level h.first.1) ((mem_level _ _).mpr k)
  obtain ⟨g,v,e⟩ := d.clean a
  have p := e.mapOn (b:=level T) (fun _ q =>
    (mem_level _ _).mpr (m _ ((mem_level _ _).mp q)))
  have w := (h.countable_stage (ordinal_lt.mpr l)).trans (p.cover a v) h.numbers.omega a v
  have z : Sub (level S) (level T) := fun _ q =>
    (mem_level _ _).mpr (((mem_level _ _).mp q).up (Space.le_trans l.1 t.large))
  have c := t.closed h u v w (p.1.inside (t.limit h) z (.refl _))
  have ne : ∃ x, mem x (level S) :=
    ⟨_,(mem_level _ _).mpr (inside_ordinal.mpr b)⟩
  obtain ⟨f,r,q⟩ := h.full_list k ne
  exact ⟨m,⟨g,c,e⟩,f,r.up t.large,q⟩

namespace Synchronizes
variable (h : Synchronizes W K A B L P t f q r)
    (d : Forcing W K P) (J : Lift W B t f j)
include h J

theorem transfer (a : Inside B x) : Position W K (j x) r ↔ Position W K x r := by
  have p := h.positions _ (J.into _ a)
  rwa [J.cancel _ a] at p

include d in
theorem target (a : L ≤ S) (b : S < B) (p : Position W K (ordinal S) r) :
    ∃ T, T < A ∧ j (ordinal S)=ordinal T ∧ FixedPos W K (ordinal T) ∧ LocalMap S T j := by
  have m := inside_ordinal.mpr b
  have w := (h.transfer J m).mpr p
  obtain ⟨T,v⟩ := all_ordinals w.ordinal
  have l := J.stage_image h.toCondensed b v.symm
  have q : ¬mem (j (ordinal S)) (ordinal K) := by
    rw [←h.toAlignedHull.critical J,J.member h.toCondensed m (inside_ordinal.mpr h.ltB),ordinal_lt]
    exact fun z => z.2 a
  have t' := (position_high q).mp w
  rw [←v] at t'
  have g := J.graph.sub (Scope.lower_level (Scope.down h.upper (ordinal_lt.mpr b)))
    (b:=level S) (fun _ m => (mem_level _ _).mpr (((mem_level _ _).mp m).up b.1))
  have k : W.has (ordinal T) := v ▸ J.graph.output ((mem_level _ _).mpr m)
  refine ⟨T,l,v.symm,t',map_local d.data.toWorking g (Height.Lt.trans b h.smallB)
    (Height.Lt.le_trans h.highL a) t' k ?_⟩
  intro y u
  exact (J.inside_target h.toCondensed b v.symm (u.up b.1)).mpr u

include d in
theorem entire (u : W.has (ordinal A)) (v : High W K (ordinal A)) : LocalMap B A j :=
  map_local d.data.toWorking J.graph h.smallB (Height.Lt.trans h.highL h.ltB)
    (.inr v) u (fun _ => J.large h.toCondensed)

end Synchronizes
#print axioms Synchronizes.target
#print axioms Synchronizes.entire
end GapStudy.ThreeSort.Local.Obj
