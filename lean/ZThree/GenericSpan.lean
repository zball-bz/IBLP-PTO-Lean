import ZThree.GenericMirror

/-! Passing from an accepted condition in the original large
stage to the actual collapsed candidate in the generic reading.
A ground forcing witness is included in the generating parameters;
hence it is covered by the final condition of the hull. -/
namespace GapStudy.ThreeSort.Local.Obj.Generic
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S T A : Space D} {P G a p x y b i : Obj D} {φ ψ : Query}
    {ps : List Query} {v : Generic W K P}

theorem marking.facts (h : v.marking (G:=G) φ b i x) :
    Ordinal b ∧ Here i ∧ before x b ∧ v.position b := by
  obtain ⟨p,r,l,c,g,_,k,u⟩ := h
  obtain ⟨w,_,m,_⟩ := (k.evaluates (.inr rfl) c).mp u
  exact ⟨l,c,w,p,r,m⟩

theorem marking.inside (h : v.marking (G:=G) φ (ordinal A) i x) : Inside A x :=
  (before_ordinal _ _).mp h.facts.2.2.1

theorem verifies.chosen (h : v.verifies G φ ψ b i x y) :
    v.marking (G:=G) φ b i y :=
  h.imp fun _ u => ⟨u.1,u.2.1⟩

theorem extends_named (U : Span W K A P G φ) (h : v.has U.r) (g : v.has p)
    (m : mem p U.t) : Stronger P p U.r := by
  obtain ⟨_,_,a,k⟩ := v.extend h g
  have n := U.force.inside (v.legal g)
  refine ⟨v.legal h,map_sub (U.force.mapped (v.legal g)) ?_⟩
  intro x y c
  have b := U.matchUp.full.pair (U.matchUp.full _ m n _ c) (n.down c)
  have t : mem x (domain U.q) := by
    rw [U.matchUp.length]
    exact (fixed_ordinal U.force.data.first.1 U.matchUp.full U.matchUp.toCondensed
      U.matchUp.kappa U.matchUp.delta).mpr ⟨b.1,U.force.ordinal_arg (v.legal g) c⟩
  exact (U.force.consistency a.1 a.2 (domain_sub U.matchUp.extension.2 _ t)).mp (k.2 _ c)

theorem Enough.cross (e : v.Enough G φ ps) (u : W.has (ordinal A))
    (l : High W K (ordinal A)) (w : W.has a) (c : Countable W a) (m : Sub a (level A))
    (h : v.marking (G:=G) φ (ordinal A) i x) :
    ∃ U : Span W K A P G φ, Sub a U.t ∧ v.has U.r ∧ U.Checked ps ∧ mem x U.t ∧
      v.marking (G:=G) φ (ordinal U.B) i (U.f x) := by
  have z := v.force.data
  have y := (mem_level _ _).mpr h.inside
  have t := Scope.down (Scope.lower_level u) y
  have k := h.facts.2.1
  obtain ⟨p,r,d⟩ := h
  have o := v.force.owned (v.legal r)
  have q := (mem_level _ _).mpr ((v.force.inside (v.legal r)).up ((high_iff u).mp l).2.1.1)
  have j : Sub (adj (adj a x) p) (level A) := by
    intro b f
    simp only [mem_adj] at f
    rcases f with ((g|rfl)|rfl)
    · exact m _ g
    · exact y
    exact q
  obtain ⟨U,b,f,g⟩ := e _ u l _ (Scope.adj (Scope.adj w t) o)
    (countable_adj z.numbers z.schemas (Scope.adj w t) o
      (countable_adj z.numbers z.schemas w t c)) j
  have s := b _ ((mem_adj _ _ _).mpr (.inl ((mem_adj _ _ _).mpr (.inr rfl))))
  have d' := extends_named U f r (b _ ((mem_adj _ _ _).mpr (.inr rfl)))
  exact ⟨U,fun _ m => b _ ((mem_adj _ _ _).mpr (.inl ((mem_adj _ _ _).mpr (.inl m)))),
    f,g,s,_,f,U.move_top g k s d' (v.legal r) d⟩

#print axioms Enough.cross
end GapStudy.ThreeSort.Local.Obj.Generic
