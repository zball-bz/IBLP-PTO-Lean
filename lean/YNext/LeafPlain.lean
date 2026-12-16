import YNext.LeafForm

namespace GapStudy.ThreeSort.Local.Arith.Moves.Siblings
open OneY.PairPTO.ACA
noncomputable section
variable {A : World} {s t u v w x y z i j k a p b r l n m : A.N} {d : ℕ}

/-! A copied middle sibling produces exactly one row. The father of
the copied long row is still the copied pivot, so the strict
interior walk used by gap is empty. -/
open Encodable History IBLP IBLP.Shift IBLP.WF030

theorem leaf_gap {D : Diagram} {a p h i : ℕ} (v : (line D h).father=p) :
    IBLP.gap D (physical a p h i)=[] := by
  unfold IBLP.gap
  split
  · rfl
  change (IBLP.inside D p h h).reverse=[]
  cases h with
  | zero => rfl
  | succ n => rw [IBLP.inside,show (line D (n+1)).father=p from v,if_pos le_rfl];rfl

theorem copy_leaf {k : Block} {i a p h : ℕ} (g : AtBlock k) (l : k.P≤ i) (u : i<k.X.length)
    (e : k.row i=physical a p h i)
    (f : (line (k.front i) (k.φ h)).father=k.φ p) :
    k.done i=k.front i++[physical (k.φ a) (k.φ p) (k.φ h) (k.φ i)] := by
  have m := g.mapped l u
  have v : (k.row i).marks=[] := by rw [e];rfl
  have b := g.blank l u v
  have y : k.basic i=⟨(k.row i).period,(k.row i).pts.map k.φ,[]⟩ := by
    rw [←m.per,←m.pts,←g.noMarks l u v]
  rw [e] at y
  have w : k.full i=physical (k.φ a) (k.φ p) (k.φ h) (k.φ i) := b.trans y
  have t : k.pad i=[] := by rw [Block.padEq,w];exact leaf_gap f
  rw [g.split l,Block.groupNil t,w]

theorem plain_leaf (A : World) : ∀ k i a p h, Verified A k → P A k≤ i → i<size A (X A k) →
    row A (X A k) i=leaf A a p h i →
    father A (row A (front A k i) (φ A k h))=φ A k p →
    done A k i=append A (front A k i) (leaf A (φ A k a) (φ A k p) (φ A k h) (φ A k i)) := by
  apply Arith.transfer (P:=fun A => ∀ k i a p h, Verified A k → P A k≤ i → i<size A (X A k) →
    row A (X A k) i=leaf A a p h i →
    father A (row A (front A k i) (φ A k h))=φ A k p →
    done A k i=append A (front A k i) (leaf A (φ A k a) (φ A k p) (φ A k h) (φ A k i)))
  · route_form
  intro k i a p h z l q e f
  rw [le_std,P_std] at l
  rw [lt_std,size_std] at q
  rw [row_std,rowCode,leaf_std] at e
  have d := (verified_std z).1
  have v := Nat.lt_of_lt_of_le d.pos l
  rw [front_std v,φ_std,φ_std,row_std,rowCode,History.diagram_encode,father,eval_lift,read_code] at f
  rw [front_std v,φ_std,φ_std,φ_std,φ_std,leaf_std,append_std,read_code,
    History.diagram_encode,done_std]
  exact congrArg encode (copy_leaf d l q (show (blockAt k).row i=physical a p h i from
    encode_injective e) f)

#print axioms copy_leaf
#print axioms plain_leaf
end
end GapStudy.ThreeSort.Local.Arith.Moves.Siblings
