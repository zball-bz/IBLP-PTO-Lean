import ZThree.GammaCost

/-! Regularity at the supplied ranks is itself a bounded predicate.
This permits genuine induction over all ranks in a nonstandard table.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G a b g i x p : Obj D} {L : Symbols D}
    {X : Type} {τ : Input D X} {R : X → Obj D → Prop}

omit [OrderedBasis D] in
theorem Regular.congr {F G : Obj D → Prop} (h : Regular P F)
    (t : ∀ p, mem p P → (F p ↔ G p)) : Regular P G := by
  constructor
  · exact fun _ a u _ b => (t _ b.1).mp (h.keep _ a ((t _ a).mpr u) _ b)
  intro q a w
  exact (t _ a).mp (h.closed _ a fun _ m v =>
    (w _ m v).imp fun _ d => ⟨d.1,d.2.1,(t _ d.1).mpr d.2.2⟩)

omit [OrderedBasis D] in
theorem Query.regular (e : ∀ n x y, Regular P (L n x y)) (φ : Query) (a : Obj D)
    (σ : ℕ → Obj D) : Regular P (fun p => Force P a L σ p φ) := by
  induction φ generalizing σ with
  | eq | mem | order => exact const_regular _ _
  | relation => exact e _ _ _
  | neg _ ih => exact (ih _).complement
  | and _ _ ih jh => exact (ih _).conj (jh _)
  | ex => exact Positive.regular _ _

theorem plain_regular (u : W.has P) (q : Plain W (extra τ) (fun w => R w.1 w.2)) :
    Plain W τ (fun x => Regular P (R x)) := by
  have t : Plain W τ (fun x => ∀ p, mem p P → R x p → ∀ q, mem q P → Sub p q → R x q) := by
    refine Plain.forallPart false (Mark.const u) ?_
    intro Y υ π m p h
    refine (q.comp (m.bind h)).imp (Plain.forallPart false (Mark.const u) ?_)
    intro Z κ ρ n r k
    have a := n.pull h
    have v := q.comp ((m.trans n).bind k)
    exact (sub_plain a k).imp v
  have e : Plain W τ (fun x => ∀ p, mem p P → Positive P (R x) p → R x p) :=
    Plain.each (R:=fun x p => Positive P (R x) p → R x p) false (Mark.const u)
      ((plain_positive u q).imp q)
  exact (t.and e).congr fun _ => ⟨fun h => ⟨fun _ m t _ l => h.1 _ m t _ l.1 l.2,h.2⟩,
    fun h => ⟨fun _ m t _ l u => h.keep _ m t _ ⟨l,u⟩,h.closed⟩⟩

namespace Clock

def AllRegular (P g k : Obj D) := ∀ x, before x g → Regular P (Read g k x)

theorem regular_read (h : AllRegular P g i) (x : Obj D) : Regular P (Read g i x) := by
  by_cases t : before x g
  · exact h x t
  refine (const_regular P False).congr ?_
  intro p _
  exact iff_of_false id fun ⟨_,l,_,v⟩ => t (trans v.bounds.1 l)

theorem regular_test (u : W.has P) (v : W.has g) : Predicate W (AllRegular P g) := by
  intro X τ i t
  refine allEarlier (Mark.const v) ?_
  intro Y υ π m x h
  exact (plain_regular (R:=fun w => Read g (i (π w)) (x w)) u
    (read_test (Mark.const v) (m.mark t).fst h.fst (Mark.snd _ _))).fast

end Clock
#print axioms Clock.regular_test
end GapStudy.ThreeSort.Local.Obj
