import Station.Initial
import PanelRoot.Anchor

namespace GapStudy.Chart
open IBLP IBLP.Shift IBLP.WF030
noncomputable section
variable {X Y Z : Diagram} {k : Block} {a b c h m n i j u v x y z L : ℕ} {F J : ℕ → ℕ}


/-! Physical rows of a full staircase or a proper initial piece.
The same statement is used before and after an actual block shift.
The terminal centre and old tip are deliberately independent here. -/

abbrev atRow (X : Diagram) (n i : ℕ) := line X (n+i)

structure Deck (X : Diagram) (n h m : ℕ) (F : ℕ → ℕ) : Prop where
  form : ∀ i, i≤m → Complex (atRow X n i) (n+i)
  two : (atRow X n 0).count=2
  first : ∀ i, i≤m → (atRow X n i).minPt=F 0
  pivot : ∀ i, i≤m → (atRow X n i).pivot=F (i+1)
  center : ∀ i, i≤m → (atRow X n i).center=F (i+2)
  head : ∀ i, i≤m → (atRow X n i).dst 0=h
  parent : ∀ i, i<m → (atRow X n (i+1)).father=n+i
  marks : ∀ i, i≤m → (atRow X n i).marks=List.range' n i
  cells : ∀ i, i≤m → ∀ x y z, Cell (atRow X n i) x y z ↔
    (x=F 0 ∧ y=F 1 ∧ z=h) ∨ ∃ j, j < i ∧ x=F (j+1) ∧ y=F (j+2) ∧ z=n+j

namespace Deck
variable (d : Deck X n h m F)
include d
theorem shorter (l : i≤m) : Deck X n h i F :=
  ⟨fun _ b => d.form _ (b.trans l),d.two,fun _ b => d.first _ (b.trans l),
    fun _ b => d.pivot _ (b.trans l),fun _ b => d.center _ (b.trans l),
    fun _ b => d.head _ (b.trans l),fun _ b => d.parent _ (b.trans_le l),
    fun _ b => d.marks _ (b.trans l),fun _ b => d.cells _ (b.trans l)⟩

theorem single (q : Cell (atRow X n 0) x y z) : x=F 0 ∧ y=F 1 ∧ z=h :=
  ((d.cells _ (Nat.zero_le _) _ _ _).mp q).resolve_right (fun ⟨_,t,_⟩ => Nat.not_lt_zero _ t)

theorem next (l : i<m) : NextRow (atRow X n i) (atRow X n (i+1)) (n+i) := by
  refine ⟨d.form _ l.le,by rw [Nat.add_assoc];exact d.form _ l,
    (d.pivot _ l).trans (d.center _ l.le).symm,(d.first _ l).trans (d.first _ l.le).symm,
    (d.head _ l).trans (d.head _ l.le).symm,d.parent _ l,?_,?_⟩
  · rw [d.marks _ l,d.marks _ l.le,List.range'_1_concat]
  intro x y z
  rw [d.cells _ l,d.cells _ l.le,d.pivot _ l.le,d.center _ l.le]
  constructor
  · rintro (h|⟨j,k,u⟩)
    · exact .inl (.inl h)
    rcases (Nat.le_of_lt_succ k).eq_or_lt with rfl|p
    · exact .inr u
    exact .inl (.inr ⟨_,p,u⟩)
  rintro ((a|⟨j,k,u⟩)|v)
  · exact .inl a
  · exact .inr ⟨j,Nat.lt_succ_of_lt k,u⟩
  exact .inr ⟨i,Nat.lt_succ_self _,v⟩

theorem lower (l : i≤m) : F (i+1)<n := by
  have e := (d.form _ l).pivotHead
  rw [d.pivot _ l,d.head _ l] at e
  have p := d.form 0 (Nat.zero_le _)
  have y := p.start.old p.toShape
  rw [d.head _ (Nat.zero_le _)] at y
  exact e.trans y

end Deck

end
end GapStudy.Chart
