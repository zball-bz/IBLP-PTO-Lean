import PanelPlan.Deck

namespace GapStudy.Chart
open IBLP IBLP.Shift IBLP.WF030
noncomputable section
variable {X Y Z : Diagram} {k : Block} {a b c h m n i j u v x y z L : ℕ} {F J : ℕ → ℕ}


/-! An edge-by-edge hypothesis on the target suffices to read
the whole copy. In particular, the start of the last proper piece
does not require a hypothetical final row. -/
open IBLP.Shift.AtBlock
structure Crossing (k : Block) (n h m : ℕ) (F : ℕ → ℕ) : Prop where
  run : AtBlock k
  deck : Deck k.X n h m F
  low : k.P≤n
  high : n+m<k.X.length
  edges : ∀ i, i≤m+1 → Qedge (out k) (k.φ (F i)) (k.φ (F (i+1)))




namespace Crossing
variable (d : Crossing k n h m F)
local notation "U" => atRow k.X n
local notation "Q" => k.φ
local notation "T" => atRow (out k) (Q n)
include d

theorem lo (i) : k.P≤n+i := d.low.trans (Nat.le_add_right _ _)
theorem hi (e : i≤m) : n+i<k.X.length := (Nat.add_le_add_left e n).trans_lt d.high
theorem scan (e : i≤m) : k.InScan (n+i) (U i) :=
  ⟨d.run.toSetUp,d.lo _,d.hi e,rfl,d.deck.form _ e⟩

theorem pad (e : i≤m) : k.pad (n+i)=[] := by
  rw [d.run.pad_eq (d.lo i) (d.hi e)]
  split
  · rfl
  rw [(d.scan e).row,d.deck.pivot _ e,d.deck.center _ e]
  exact (d.edges _ (Nat.succ_le_succ e)).inner

theorem site (e : i≤m+1) : Q (n+i)=Q n+i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,d.run.step (d.lo _),d.pad (Nat.le_of_succ_le_succ e),
      List.length_nil,Nat.add_zero,ih (by omega),Nat.add_assoc]

theorem row (e : i≤m) : T i=k.full (n+i) := by
  rw [atRow,←d.site (by omega : i≤m+1),d.run.foundation (d.lo i) (d.hi e),d.pad e,
    nativeEmpty]

theorem fill (e : i≤m) (c : Cell (U i) x y z) : k.fill (n+i) z=[] := by
  rcases d.run.fill_or_empty (d.scan e) c with q|q
  · exact q
  rw [q]
  rcases (d.deck.cells _ e _ _ _).mp c with ⟨rfl,rfl,_⟩|⟨j,l,rfl,rfl,_⟩
  · exact (d.edges _ (Nat.zero_le _)).inner
  exact (d.edges (j+1) (by omega)).inner

theorem read (e : i≤m) : k.WellFilled (n+i) (U i) := by
  refine ⟨d.scan e,?_,?_,?_⟩
  · intro x y z c;rw [d.fill e c];exact .nil
  · intro x y z c b p;rw [d.fill e c] at p;contradiction
  intro x y z c a;exact (a (d.fill e c)).elim

theorem kept (e : i≤m) (l : j < i) : k.retains (n+i) (n+j) := by
  have q := d.scan e
  have j0 := l.le.trans e
  have f : Cell (U i) (F (j+1)) (F (j+2)) (n+j) :=
    (d.deck.cells _ e _ _ _).mpr (.inr ⟨_,l,rfl,rfl,rfl⟩)
  refine Block.SetUp.basicMark (q.highKept q.lo q.hi ?_ (t:=n+j) ?_ (d.lo _))
  · rw [q.row,d.deck.marks _ e];exact List.mem_range'_1.mpr (by omega)
  rw [q.row,f.paired q.shape.toShape]
  exact .last ((d.deck.lower j0).trans_le (Nat.le_add_right _ _)) (d.deck.pivot _ j0)

#print axioms kept
end Crossing

end
end GapStudy.Chart
