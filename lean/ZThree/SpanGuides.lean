import ZThree.GuideSteps

/-! Full crossing data: one inverse collapse provides all proper
row guides and every internal slot at once, with actual graph
restrictions at every one of the protected positions. -/
namespace GapStudy.ThreeSort.Local.Obj.Branch
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T A : Space D} {P G a b g x y i : Obj D}
    {v : Generic W K P} {φ ψ : Query} {ps : List Query}

theorem make_guide (U : Span W K A P G φ) (h : v.has U.r) (c : U.Checked ps)
    (m : ψ ∈ ps) (l : U.L ≤ S) (k : S ≤ U.B) (t : T ≤ A)
    (f : Ferry W K P G φ ps U.L S T U.j U.r) (q : GraphOf (level S) U.j g) :
    ExtendsAt v G φ ψ (ordinal U.L) (ordinal S) (ordinal T) g := by
  have z := Held.of_map f.map q
  have s : StrictMap S U.j := ⟨fun _ _ a b => (span_strict U).1 (a.up k) (b.up k),
    fun _ a => (span_strict U).2 (a.up k)⟩
  have o : KeepsMaps U.L S U.j := fun _ _ a b => span_keeps U c a (b.up k)
  have w : W.has (ordinal T) := by
    by_cases a : A ≤ T
    · exact (ordinal_eq.mpr (show Height.Eqv A.h T.h from ⟨a,t⟩)) ▸ U.panel.upper
    exact Scope.down U.panel.upper (ordinal_lt.mpr (Space.lt_iff.mpr a))
  exact ⟨z.2,fun i u => of_function s o (fun _ _ a b => span_sparse U c a (b.up k)) l f.fixed ((before_ordinal _ _).mp z.1) q
    ⟨_,h,f.src⟩ ⟨_,h,f.tgt⟩ f.gap (Generic.mirror_from U.gauge w u h (f.reflect ψ m i u))⟩

theorem upward (U : Span W K A P G φ) (h : v.has U.r) (c : U.Checked ps)
    (m : ψ ∈ ps) (q : GraphOf (level U.B) U.j g) :
    Reach v G φ ψ (ordinal U.L) (ordinal U.L) (ordinal U.B) (ordinal A) g := by
  refine ⟨make_guide U h c m U.matchUp.ltB.1 (Space.le_refl _)
    (Space.le_refl _) (U.ferry_top c) q,?_⟩
  intro x y t l p
  obtain ⟨S,rfl⟩ := all_ordinals p.ord
  obtain ⟨u,rfl⟩ := q.read.mp t
  have e := inside_ordinal.mp ((mem_level _ _).mp u)
  have d : U.L ≤ S := by
    rcases l with l|l
    · exact (ordinal_eq.mp l).1
    exact (ordinal_lt.mp ((ord_before (ordinal_ord _) (ordinal_ord _)).mp l)).1
  obtain ⟨_,j,b⟩ := p
  obtain ⟨r,_,a,k⟩ := v.extend h j
  obtain ⟨T,w,z,_,f⟩ := U.ferry_at c d e a
    (position_keep _ _ _ _ _ (v.legal j) b _ k)
  rw [z]
  exact make_guide U h c m d e.1 w.1 f (restrict_graph q e.1)

theorem crossing (e : v.Enough G φ ps) (m : ψ ∈ ps) (u : W.has (ordinal A))
    (l : High W K (ordinal A)) (w : W.has a) (c : Countable W a) (s : Sub a (level A))
    (d : v.marking (G:=G) φ (ordinal A) i x) :
    ∃ U : Span W K A P G φ, Sub a U.t ∧ v.has U.r ∧ U.Checked ps ∧ mem x U.t ∧
      v.marking (G:=G) φ (ordinal U.B) i (U.f x) ∧
      ∃ g, GraphOf (level U.B) U.j g ∧ At g (ordinal U.L) (ordinal K) ∧
        Reach v G φ ψ (ordinal U.L) (ordinal U.L) (ordinal U.B) (ordinal A) g := by
  obtain ⟨U,j,h,b,k,t⟩ := e.cross u l w c s d
  obtain ⟨g,_,r⟩ := (U.ferry_top b).map.graph
  exact ⟨U,j,h,b,k,t,g,r,r.read.mpr ⟨(mem_level _ _).mpr
    (inside_ordinal.mpr U.matchUp.ltB),U.matchUp.toAlignedHull.critical U.inv⟩,
    upward U h b m r⟩

#print axioms crossing
end GapStudy.ThreeSort.Local.Obj.Branch
