import PanelCell.Scan

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem Scan.wide (d : Scan A s r k t) (c : Cell A r x y z) (h : midLen A k s t y≠0) :
    slot A s y=0 ∧ base A k≤y ∧ P A k<nxt A s := by
  have g := d.work.arrows _ _ _ c
  have o := (zero_bound _ _).trans_lt g.lt
  have b : slot A s y=0 := of_not_not (fun u => h (d.blue y g.right o u))
  have a := le_of_not_gt (fun l => h (d.got.narrow g.right o l))
  exact ⟨b,a,d.got.high (d.work.red _ _ _ c b).2 a⟩

namespace Ordinary
open Encodable IBLP IBLP.WF030 IBLP.Shift
variable {k s r t x y z j : ℕ}

theorem strand_unique {T : Diagram} {x i j b}
    (a : Strand (line T) x i b) (d : Strand (line T) x j b) : i=j := by
  induction a with
  | last l e =>
    cases d with
    | last => rfl
    | step _ q u =>
      have z := u.ends
      exact False.elim (z.1.not_ge (z.2.1.trans_eq (q.symm.trans e)))
  | @step u v l e h ih =>
    cases d with
    | last _ q =>
      have z := h.ends
      have b := e.symm.trans q
      exact False.elim (z.1.not_ge (z.2.1.trans_eq b))
    | step _ q p => exact ih ((q.symm.trans e) ▸ p)

abbrev lengthAt (s : ℕ) := (History.diagram (raw genuine s)).length+1
abbrev middle (k s t y : ℕ) := inner (History.diagram (raw genuine t))
  ((blockAt k).φ (q genuine s y)) ((blockAt k).φ y)

theorem mid_std (k s t y : ℕ) : mid genuine k s t y=encode (middle k s t y) := by
  rw [mid,between_std,φ_std,φ_std]
theorem mid_length (k s t y : ℕ) : midLen genuine k s t y=(middle k s t y).length := by
  rw [midLen,mid_std,len_std,read_nums]
theorem part_std (k s t y i : ℕ) : part genuine k s t y i =
    pathAt ((blockAt k).φ (q genuine s y)) (middle k s t y) ((blockAt k).φ y) i := by
  rw [part,atStep_std,φ_std,φ_std,mid_std,read_nums]

theorem output (d : Receipt genuine s k t) :
    History.diagram (raw genuine t)=(blockAt k).front (lengthAt s) := by
  have z := d.rows
  rw [nxt_std,front_std (Nat.succ_pos _)] at z
  rw [z,History.diagram_encode]

theorem scanData (d : Scan genuine s r k t) : (blockAt k).InScan (lengthAt s) (readLine r) := by
  have a := d.got.cap
  have h := d.room
  have v := d.row
  rw [le_std,P_std,nxt_std] at a
  rw [lt_std,nxt_std,size_std] at h
  rw [nxt_std,row_std,rowCode] at v
  refine ⟨(verified_std d.got.verified).1.toSetUp,a,h,?_,d.work.form.standard⟩
  exact (read_code _).symm.trans (congrArg readLine v)

theorem cross (d : Scan genuine s r k t) (c : IBLP.WF030.Cell (readLine r) x y z) :
    (frame d.got.out.1.stem).Arc ((blockAt k).φ x) (middle k s t y) ((blockAt k).φ y) := by
  have g := d.got.path (d.work.arrows _ _ _ ((cell_std ..).mpr c))
  rw [φ_std,mid_std,φ_std] at g
  exact (arc_frame d.got.out.1.stem ..).mp g

#print axioms scanData
end Ordinary

end
end GapStudy.ThreeSort.Local.Arith.Moves
