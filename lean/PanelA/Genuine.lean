import PanelA.Off
import IBLPShift.Propagation

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable IBLP IBLP.WF030 IBLP.Shift
variable {A : World} {s k i n j : ℕ}

theorem canSend_std (r : Line) (x : ℕ) :
    CanSend genuine (encode r) x ↔ IBLP.CanSend r x := by
  simp only [CanSend,↓le_std,↓lt_std,minPt,pivot,count,pts,eval_lift,read_code,nth_std,read_nums]
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [List.mem_take_iff_getElem]
  have a : r.count≤r.pts.length := Nat.sub_le _ _
  constructor
  · rintro ⟨j,b,e⟩
    refine ⟨j,by omega,?_⟩
    rwa [List.getElem?_eq_getElem (b.trans_le a),Option.getD_some] at e
  rintro ⟨j,b,e⟩
  have t := (lt_min_iff.mp b).2
  exact ⟨j,(lt_min_iff.mp b).1,by rw [List.getElem?_eq_getElem t,Option.getD_some,e]⟩

theorem initial_std {x y : ℕ} (h : initial genuine x y) :
    History.diagram x <+: History.diagram y := by
  rw [initial,take_std,size_std] at h
  have t := congrArg History.diagram h
  rw [History.diagram_encode] at t
  exact t ▸ List.take_prefix _ _

theorem real_block (d : Gate genuine k s) : AtBlock (blockAt k) := by
  obtain ⟨T,h,b⟩ := reach_std.mp d.realize
  have t : (blockAt k).X=T := by
    change History.diagram (X genuine k)=T
    rw [h,History.diagram_encode]
  have z := d.pos
  rw [lt_std,P_std] at z
  exact AtBlock.all (t.symm ▸ b.path) z _

theorem real_sub (d : Gate genuine k s) :
    History.diagram (raw genuine s) <+: (blockAt k).X.dropLast := by
  have t := initial_std d.sub
  rw [drop_std,History.diagram_encode] at t
  exact t

theorem real_height (d : Gate genuine k s) :
    Nat.lt (size genuine (raw genuine s)) (blockAt k).X.length := by
  have b := (real_sub d).length_le
  rw [List.length_dropLast] at b
  have t := (real_block d).ne
  rw [size_std]
  exact Nat.lt_of_le_of_lt b (Nat.sub_lt t (by decide))

theorem real_sends (d : Gate genuine k s) (a : on genuine s i) :
    IBLP.CanSend (blockAt k).C i := by
  have t := d.domain _ a
  rw [ctrl_std] at t
  exact (canSend_std ..).mp t

theorem physical_strict (A : World) : ∀ k s i j, Gate A k s → on A s i → on A s j →
    i<j → φ A k i<φ A k j := by
  apply Arith.transfer (P:=fun A => ∀ k s i j, Gate A k s → on A s i → on A s j →
    i<j → φ A k i<φ A k j)
  · route_form
  intro k s i j d a b l
  rw [lt_std] at l
  rw [lt_std,φ_std,φ_std]
  exact (real_block d).toSetUp.strict (real_sends d a) (real_sends d b) l

theorem at_side {k : Block} (d : AtBlock k) (l : k.P ≤ i) (b : i<k.X.length)
    (a : j≤(k.pad i).length) :
    k.side i j<k.φ i+j ∧ k.side i (j+1)≤k.φ i+j := by
  have z := d.hits b _ l le_rfl
  have t := d.out_rows _ ((d.pos_φ l).trans_le (Nat.le_add_right _ j))
    ((Nat.add_le_add_left a _).trans (d.below l b))
  rw [d.at_out l b a,←d.point l a] at t
  rw [←z.piv j a,←z.cen j a]
  refine ⟨t.pivotLt,?_⟩
  have e := t.within
  exact (t.mono (Nat.le_pred_of_lt e) (Nat.pred_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt e)))).trans_eq t.final

theorem physical_sides (A : World) : ∀ k s i j, Gate A k s → P A k ≤ i →
    i≤size A (raw A s) → j≤len A (pad A k i) →
    side A k i j<φ A k i+j ∧ side A k i (j+1)≤φ A k i+j := by
  apply Arith.transfer (P:=fun A => ∀ k s i j, Gate A k s → P A k ≤ i →
    i≤size A (raw A s) → j≤len A (pad A k i) →
    side A k i j<φ A k i+j ∧ side A k i (j+1)≤φ A k i+j)
  · route_form
  intro k s i j d l b a
  rw [le_std,P_std] at l
  rw [le_std] at b
  rw [le_std,len_std,pad_std,read_nums] at a
  rw [lt_std,le_std,add_std,add_std,side_std,side_std,φ_std]
  exact at_side (real_block d) l (b.trans_lt (real_height d)) a

#print axioms physical_strict
#print axioms physical_sides

end
end GapStudy.ThreeSort.Local.Arith.Moves
