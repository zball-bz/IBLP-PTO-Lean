import PanelStair.Read

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

namespace Ordinary
open Encodable IBLP IBLP.WF030
variable {s a u m x i y : ℕ} {r v : Line}
variable {R : ℕ → Line}

theorem at_deck (d : History.diagram x=History.diagram (raw genuine s)++deck R m)
    (l : i≤m) : laterRow genuine s x i=encode (R i) := by
  rw [later_std,readDeck,d,lengthAt,deckAt _ _ l]

theorem literal_initial {x y : ℕ} (d : Canonical genuine x)
    (h : History.diagram x <+: History.diagram y) : initial genuine x y := by
  rw [initial,take_std,size_std,←List.prefix_iff_eq_take.mp h]
  exact (norm_std _).symm.trans d

theorem project {h : Stem genuine s} (l : Canonical genuine (raw genuine s))
    (d : IBLP.WF030.Stair (frame h) a u m R)
    (p : History.diagram x=History.diagram (raw genuine s)++deck R m) (z : Reach genuine x) :
    Stair genuine s a u m x := by
  refine ⟨literal_initial l (by rw [p];exact List.prefix_append ..),?_,z,
    (edge_frame h ..).mpr d.edge,?_,?_,?_,?_⟩
  · rw [size_std,p,List.length_append,deck_length,add_std,nxt_std]
    exact Nat.add_right_comm _ m 1
  · erw [at_deck p (Nat.zero_le _)]
    exact (begin_iff h d.start.form).mpr d.start
  · intro i t
    rw [lt_std] at t
    rw [add_std,add_std,nxt_std,at_deck p t.le]
    erw [at_deck p (Nat.succ_le_of_lt t)]
    have g := d.steps i t
    exact (next_iff g.form g.next).mpr g
  · intro i t
    rw [le_std] at t
    rw [at_deck p t,pivot_std,center_std,read_code,edge_frame h]
    exact d.central i t
  rw [at_deck p le_rfl,center_std,read_code];exact d.endAt

#print axioms project
end Ordinary

end
end GapStudy.ThreeSort.Local.Arith.Moves
