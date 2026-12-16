import ZThree.Uncountable

/-!
Minimize among the uncountable ordinals by the *internal* production
order. The property of having an enumeration is existential at level
one, so this minimization costs no further comprehension.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [Adequate D] {S : Space D}
    {a b : Obj D}

theorem covering_cost (a : Obj D) : Unary false 1 (Covers .all a) := by
  have q : Binary false 1 (Onto a) :=
    ((constant a).onto (Mark.left _) (Mark.right _)).small.read false 1
  obtain ⟨A,d⟩ := q
  refine ⟨A,?_⟩
  intro X Γ S ι s e h
  have p : Address Γ S ι := h id rfl
  have l : Exist 1 Γ (fun w => ∃ g, Onto a (ι w) g) := by
    refine exClass s ?_
    intro Y Δ π m T t u y k
    exact d t ((e.comp m).trans u) (seen_two ((p.comp m).up u) k)
  exact l.congr fun _ => exists_congr fun _ => (and_iff_right trivial).symm

def InitialCardinal (a b : Obj D) :=
  Ordinal b ∧ ¬Covers .all a b ∧ ∀ y, mem y b → Covers .all a y

theorem initial_cardinal (h : Ordinal b) (n : ¬Covers .all a b) :
    ∃ u, InitialCardinal a u := by
  let P := fun u => Ordinal u ∧ ¬ Covers .all a u
  have p : Unary true 1 P := Cost.and
    ((Mark.id (D:=D) .all).ordinal.small.read true 1) (Cost.neg (covering_cost a))
  obtain ⟨u,⟨o,m⟩,l⟩ := p.first D.t ⟨b,h,n⟩
  refine ⟨u,o,m,?_⟩
  intro y k
  exact not_not.mp fun e => l _ (earlier k) ⟨member_ord o k,e⟩

theorem first_cardinal (h : Large S) : ∃ u, InitialCardinal (omegaObj D) u :=
  initial_cardinal (ordinal_ord _) h

theorem InitialCardinal.unique {c : Obj D} (h : InitialCardinal a b) (q : InitialCardinal a c) :
    b=c := by
  rcases comparable h.1 q.1 with l|l|l
  · exact (h.2.1 (q.2.2 _ l)).elim
  · exact l
  exact (q.2.1 (h.2.2 _ l)).elim

theorem FirstOmega (B : Ground M) (t : LevelCA M 1) :
    ∃ D : Basis M, ∃ _ : OrderedBasis D, D.B.toGround=B ∧
      ∃ u, InitialCardinal (omegaObj D) u := by
  obtain ⟨D,a,e,S,h⟩ := uncountable B t
  exact ⟨D,a,e,first_cardinal h⟩

#print axioms FirstOmega
end GapStudy.ThreeSort.Local.Obj
