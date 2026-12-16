import ZThree.Terms

/-! Exact existential cost of a single computation step. The
gathering clause is positive in all subcomputations and both of
its quantifiers are bounded by given objects. -/
namespace GapStudy.ThreeSort.Local.Obj.Terms
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a g h e i x y z μ : Obj D} {r : ℕ} {R : Obj D → Obj D → Prop}
    {X : Type} {τ : Input D X} {u v t : X → Obj D}

theorem gather_test (p : Mark W τ u) (q : Mark W τ v) (h : Mark W τ t) :
    Plain W τ (fun w => Gather (u w) (v w) (t w)) := by
  refine Plain.and (Plain.forallPart false q ?_) (Plain.forallPart false h ?_)
  · intro Y υ π m i d
    refine Plain.existsPart false (m.pull h) ?_
    intro Z κ ρ n x l
    exact Plain.entry ((m.trans n).pull p) (n.pull d) l
  intro Y υ π m x l
  refine Plain.existsPart false (m.pull q) ?_
  intro Z κ ρ n i d
  exact Plain.entry ((m.trans n).pull p) d (n.pull l)

theorem pair_test (p : Mark W τ u) (q : Mark W τ v) (h : Mark W τ t) :
    Plain W τ (fun w => PairValue (u w) (v w) (t w)) := by
  refine Plain.existsPart true q ?_
  intro Y υ π m i d
  refine Plain.existsPart true (m.pull q) ?_
  intro Z κ ρ n j l
  let k := m.trans n
  refine (Plain.pair (k.pull q) (n.pull d) l).and (Plain.existsPart true (k.pull p) ?_)
  intro T Θ σ w x c
  have o := (k.trans w).pull p
  refine (Plain.entry o ((n.trans w).pull d) c).and (Plain.existsPart true o ?_)
  intro L ξ δ b y s
  let g := w.trans b
  exact (Plain.entry (b.pull o) (g.pull l) s).and
    (Plain.pair ((k.trans g).pull h) (b.pull c) s)

theorem action_test (s : Rules W r) (d : PartialMap W r R) (l : W.has μ) (w : W.has a)
    (c : W.has e) (p : Mark W τ u) (q : Mark W τ v) (h : Mark W τ t) (n : ℕ) :
    Grade W false r τ (fun z => Action μ a e R (u z) (v z) (t z) n) := by
  rcases n with _|(_|(_|(_|n)))
  · exact ((Plain.mem q (Mark.const l)).and (Plain.eq q h)).grade _ _
  · exact ((Plain.mem q (Mark.const l)).and
      ((Plain.mem h (Mark.const w)).and (Plain.entry (Mark.const c) q h))).grade _ _
  · exact (pair_test p q h).grade _ _
  · refine s.existsPart true p ?_
    intro Y υ π m x f
    exact s.both ((Plain.entry (m.pull p) (m.pull q) f).grade _ _) (d.read f (m.pull h))
  exact (gather_test p q h).grade _ _

theorem listed {b : Bool} {P : ℕ → X → Prop} (s : Rules W r) (n : Numerical W)
    (k : List ℕ) (h : ∀ i, Grade W b r τ (P i)) :
    Grade W b r τ (fun x => ∃ i ∈ k, P i x) := by
  induction k with
  | nil =>
    have a := Mark.const (τ:=τ) n.omega
    exact ((Plain.eq a a).neg.grade _ _).congr fun _ _ => by simp
  | cons i t ih =>
    refine (s.either (h i) ih).congr fun _ _ => ?_
    simp only [List.mem_cons]
    grind

theorem compute_test (s : Rules W r) (n : Numerical W) (d : PartialMap W r R)
    (l : W.has μ) (w : W.has a) (c : W.has e) (p : Mark W τ u) (q : Mark W τ v)
    (h : Mark W τ t) :
    Grade W false r τ (fun z => Computes μ a e R (u z) (v z) (t z)) := by
  refine listed (P:=fun j z => ∃ x, before x (v z) ∧ v z=pair (tag D j) x ∧
    Action μ a e R (u z) x (t z) j) s n numbers ?_
  intro j
  refine s.existsPart true q ?_
  intro Y υ π m x k
  have b := Mark.const (τ:=υ) (Scope.down n.omega (tag_mem _ j))
  exact s.both ((Plain.pair (m.pull q) b k).grade _ _)
    (action_test s d l w c (m.pull p) k (m.pull h) j)

#print axioms compute_test
end GapStudy.ThreeSort.Local.Obj.Terms
