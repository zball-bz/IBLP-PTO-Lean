import ZThree.Rules

/-!
At the unbounded top there is no set of all stages. Enrich an
individual witness by a partial enumeration of its predecessors and
take the least enriched witness. Only equality of its interpreted
value, not of its certificates, matters.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {μ x y w i a : Obj D}
    {r : ℕ} {R : Obj D → Obj D → Prop}

def Enriched (μ : Obj D) (R : Obj D → Obj D → Prop) (x w : Obj D) :=
  ∃ y, before y w ∧ ∃ g, before g w ∧ w=pair y g ∧ Sweep μ y g ∧ R x y

theorem enriched_grade (s : Rules (D:=D) .all r)
    (p : Grade .all true r (TwoArgs D) (fun w => R w.1 w.2))
    (μ : Obj D) :
    Grade .all true r (TwoArgs D) (fun w => Enriched μ R w.1 w.2) := by
  let a := Mark.left (D:=D) .all
  let b := Mark.right (D:=D) .all
  refine s.existsPart true b ?_
  intro Y υ π m y k
  refine s.existsPart true (m.pull b) ?_
  intro Z κ ρ n g l
  let j := m.trans n
  have q : Plain .all κ (fun z => Sweep μ (y (ρ z)) (g z)) := by
    intro V e T ξ σ t
    exact (Mark.const (e (x:=μ) trivial)).sweep (t.pull ((n.pull k).widen e))
      (t.pull (l.widen e))
  exact s.both ((Plain.pair (j.pull b) (n.pull k) l).grade _ _)
    (s.both (q.grade _ _) (p.comp (.two (j.pull a) (n.pull k))))

theorem select_cost (s : Rules (D:=D) .all r)
    (p : Grade .all true r (TwoArgs D) (fun w => R w.1 w.2))
    {X : Type} {τ : Input D X} {x y} (a : Mark .all τ x) (b : Mark .all τ y) :
    Cost false (r+1) τ (fun w => Select R (x w) (y w)) := by
  have e : Grade .all false r τ (fun w => ∀ z, before z (y w) → ¬R (x w) z) := by
    refine s.forallPart true b ?_
    intro Y υ π m z k
    exact (p.comp (.two (m.pull a) k)).neg
  exact ((p.comp (.two a b)).read.shift false).and (e.read.shift false)

def SegmentGraph (a μ : Obj D) (R : Obj D → Obj D → Prop) (z v : Obj D) :=
  ∃ x, mem x a ∧ ∃ i, mem i μ ∧ z=pair x i ∧
    ∃ w, Select (Enriched μ R) x w ∧ Point w i v

theorem segment_cost (s : Rules (D:=D) .all r)
    (p : Grade .all true r (TwoArgs D) (fun w => R w.1 w.2))
    (a μ : Obj D) : Binary false (r+1) (SegmentGraph a μ R) := by
  have l := enriched_grade s p μ
  unfold Binary SegmentGraph
  refine sigClass ?_
  intro X τ π m x h
  have x' : Mark .all τ x := h.imp_right fun ⟨v,e⟩ => ⟨v,trivial,e⟩
  refine ((x'.mem (constant a)).small.read _ _).and (sigClass ?_)
  intro Y υ ρ n i k
  have i' : Mark .all υ i := k.imp_right fun ⟨v,e⟩ => ⟨v,trivial,e⟩
  let f := m.subst Scope.all
  let g := n.subst Scope.all
  have t := (f.trans g).pull (Mark.left _)
  refine ((i'.mem (constant μ)).small.read _ _).and
    ((t.pair (g.pull x') i').small.read _ _ |>.and (sigClass ?_))
  intro Z κ σ b w c
  have w' : Mark .all κ w := c.imp_right fun ⟨v,e⟩ => ⟨v,trivial,e⟩
  let d := b.subst Scope.all
  exact (select_cost s l ((g.trans d).pull x') w').and
    ((point_def w' (d.pull i') (((f.trans g).trans d).pull (Mark.right _))).small.read _ _)

theorem segment_unique {z u v : Obj D}
    (p : SegmentGraph a μ R z u) (q : SegmentGraph a μ R z v) : u=v := by
  obtain ⟨j,_,i,l,rfl,w,h,t⟩ := p
  obtain ⟨j',_,i',_,e,w',k,s⟩ := q
  obtain ⟨rfl,rfl⟩ := pair_injective e
  obtain rfl := First.unique h k
  obtain ⟨y,_,g,_,rfl,m,_⟩ := h.1
  obtain ⟨b,r⟩ := point_pair.mp t
  obtain ⟨c,d⟩ := point_pair.mp s
  exact m.2 _ l _ b _ c r d

theorem selected (t : LevelCA M (r+1))
    (p : Grade .all true r (TwoArgs D) (fun w => R w.1 w.2))
    (e : ∃ y, R x y) : ∃ y, Select R x y := by
  have k : Unary true r (R x) := (p.comp (.two (constant x) (Mark.id _))).read
  exact (show Unary true (r+1) (R x) from Cost.weaken k (Nat.le_succ _)).first t e

#print axioms segment_cost
#print axioms selected
end GapStudy.ThreeSort.Local.Obj
