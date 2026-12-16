import ZThree.CutOff

/-! Canonical choice on a supported predicate by bounded search
among the canonical predecessors of a candidate. The result here
is a relation, not yet a collection of its values. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [Adequate D] {U : Scope D}
    {P : Obj D → Prop} {R : Obj D → Obj D → Prop}
    {x y z : Obj D}

def First (P : Obj D → Prop) (x : Obj D) := P x ∧ ∀ t, before t x → ¬P t
def Select (R : Obj D → Obj D → Prop) (x y : Obj D) := First (R x) y

omit [Adequate D] in
theorem First.unique (p : First P x) (q : First P y) : x=y := by
  rcases tri x y with l|l|l
  · exact (q.2 _ l p.1).elim
  · exact l
  exact (p.2 _ l q.1).elim

theorem Link.select (p : Link U R) : Link U (Select R) := by
  intro X τ x y h k
  refine (p h k).and (allEarlier k ?_)
  intro Y υ π m z t
  exact (p (m.mark h) t).neg

theorem Link.first (p : Link U R) (e : ∃ y, R x y) : ∃ y, Select R x y := by
  have d : Binary false 1 R :=
    (p (Mark.left _) (Mark.right _)).small.read false 1
  obtain ⟨A,k⟩ := d
  obtain ⟨S,l,a⟩ := extend A x
  have v : Unary false 1 (R x) := by
    refine ⟨S,?_⟩
    intro X Γ T ι s m h
    exact k s ((Forward.fixed l).trans m) (seen_two ((Address.fixed a).up m) (h id rfl))
  exact v.first D.t e

variable {a b c μ w : Obj D}

def Test (μ a b : Obj D) (R : Obj D → Obj D → Prop) (x w : Obj D) :=
  ∃ y, mem y a ∧ R x y ∧ ∃ g, mem g b ∧ w=pair y g ∧ Sweep μ y g

theorem test_def (u : U.has μ) (v : U.has a) (t : U.has b) (p : Link U R) :
    Link U (Test μ a b R) := by
  intro X τ x w h l
  refine exMember (Mark.const v) ?_
  intro Y υ π m y k
  refine (p (m.mark h) k).and (exMember (Mark.const t) ?_)
  intro Z κ ρ n g r
  exact (((m.trans n).mark l).pair (n.mark k) r).and
    ((Mark.const u).sweep (n.mark k) r)

def Point (w i z : Obj D) :=
  ∃ y, before y w ∧ ∃ g, before g w ∧ w=pair y g ∧ before z y ∧ mem (pair i z) g

theorem point_pair {g : Obj D} :
    Point (pair x g) y z ↔ before z x ∧ mem (pair y z) g := by
  refine ⟨?_,fun h => ⟨_,(before_pair x g).1,_,(before_pair x g).2,rfl,h⟩⟩
  rintro ⟨_,_,_,_,e,h⟩
  obtain ⟨rfl,rfl⟩ := pair_injective e
  exact h

theorem point_def : Triple U (@Point M D _) := by
  intro X τ w i z a b c
  refine exEarlier a ?_
  intro Y υ π m y t
  refine exEarlier (m.mark a) ?_
  intro Z κ ρ n g q
  let d := m.trans n
  exact ((d.mark a).pair (n.mark t) q).and
    (((d.mark c).before (n.mark t)).and (q.entry (d.mark b) (d.mark c)))

theorem Test.unique {i : Obj D} (t : Test μ a b R x w)
    (l : mem i μ) (p : Point w i y) (q : Point w i z) : y=z := by
  obtain ⟨u,_,_,g,_,rfl,h⟩ := t
  obtain ⟨m,v⟩ := point_pair.mp p
  obtain ⟨n,t⟩ := point_pair.mp q
  exact h.2 i l y m z n v t

#print axioms test_def
#print axioms Link.first
end GapStudy.ThreeSort.Local.Obj
