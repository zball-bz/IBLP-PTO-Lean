import PanelPlan.Plate

namespace GapStudy.Chart
open IBLP IBLP.Shift Encodable ThreeSort.Local Arith Arith.Moves
noncomputable section
variable {X Y Z : Diagram} {k : IBLP.WF030.Block} {a b c h m n i j u v x y z L s t r : ℕ} {F J : ℕ → ℕ}
local notation "A" => genuine


open IBLP.Shift.AtBlock IBLP.Shift.TR

theorem shift_long (r0 : Built j (k.front (F 2)) (k.φ ∘ F) 1) (k0 : AtBlock k)
    (q : proper (out k)) (l : k.P≤F 2) (e : F 2<k.X.length)
    (x : k.row (F 2)=WF030.three (F 0) (F 1) (F 2)) :
    Built j (k.front (F 2+1)) (k.φ ∘ F) 2 := by
  have h : k.pad (F 2)=[] := by rw [k0.pad_eq l e,x,if_pos rfl]
  have t := k0.keeps_three l e x
  rw [k0.foundation l e,h,nativeEmpty] at t
  have z := q.prefix (k0.front_out (l.trans (Nat.le_succ _)) e)
  change Built j (k.done (F 2)) _ _
  rw [k0.split l,WF030.Block.groupNil h,t]
  change proper (k.done (F 2)) at z
  rw [k0.split l,WF030.Block.groupNil h,t] at z
  exact r0.long z (k0.frontLength l)

abbrev stamp (j b : ℕ) : WF030.Block := ⟨seed j,b⟩

theorem literal (j b : ℕ) : AtBlock (stamp j b) := (Station.Seed.rolls j).stage b
theorem genuine_out (j b : ℕ) : proper (out (stamp j b)) := by
  change proper (expand (seed j) (b+1))
  rw [←expand_op (Station.Seed.rolls j).pos]
  exact (proper_seed j).step _

theorem cut (j b : ℕ) : (stamp j b).P=spineAt (j+2) := by
  have p := (Station.Seed.rolls j).cut
  change (stamp j b).P=Station.Seed.axis j (Station.cell j 0 (j+1)) at p
  rw [p,←Station.cell_plus,show 1+(j+1)=j+2 by omega,Station.Seed.axis_source (by omega)]
  rfl

theorem join (l : i≤j+1) :
    (stamp j b).φ (spineAt i)=site (seed j) b (Station.Seed.right j i) := by
  have e := (Station.Seed.rolls j).rung b (x:=i) (by omega)
  change (stamp j b).φ (Station.Seed.axis j (Station.wall j 0+i))=
    site (seed j) b (Station.Seed.axis j (Station.wall j 1+i)) at e
  rw [Station.Seed.axis_source (by omega),Station.Seed.axis_high] at e
  exact e

theorem relink (h : Built j (expand (seed j) b) (site (seed j) b ∘ Station.Seed.right j)
    (j+1)) :
    Built j ((stamp j b).front (spineAt (j+2))) ((stamp j b).φ ∘ spineAt) (j+1) := by
  rw [←cut j b,(literal j b).before]
  exact h.rename fun _ l => (join l).symm

#print axioms relink

end
end GapStudy.Chart
