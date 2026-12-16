import YNext.LongShape

namespace YNext.Inside.LongTiles
open GapStudy GapStudy.ThreeSort.Local GapStudy.ThreeSort.Local.Arith
open GapStudy.ThreeSort.Local.Arith.Moves
open IBLP IBLP.Shift Encodable Tiles Tiles.Mode
open scoped Classical Arith.Moves
noncomputable section
variable {X Y : Diagram} {a b d t : ℕ} {L : List ℕ}

theorem full_stair (s : ℕ) (road : Road X 1 L a) (len : X.length+1=b)
    (re : proper (landing X a b L))
    (v : Live genuine s) (e : raw genuine s=encode X) (h : tip genuine s=a)
    (l : edge genuine s 0 1) :
    Stair genuine s 0 1 L.length (encode (landing X a b L)) := by
  have k := v.1.stem
  have y : History.diagram (raw genuine s)=X := by rw [e,History.diagram_encode]
  have r : Road (History.diagram (raw genuine s)) 1 L (tip genuine s) := by rw [y,h];exact road
  have t := WF030.quad.stair ((Ordinary.edge_frame k ..).mp l) (Tables.along k r k.top)
  apply Ordinary.project v.2.2.canonical t
  · rw [History.diagram_encode,y,landing,familyAll]
    unfold WF030.deck WF030.packRows WF030.Board.nxt
    simp only [Ordinary.frame,y,h,len]
  rw [reach_lit];exact re

theorem stair (A : World) (road : Road X 1 L a) (len : X.length+1=b)
    (re : proper (landing X a b L)) :
    ∀ s, Live A s → raw A s=Arith.diagram A X →
      tip A s=number A a → edge A s 0 1 →
      Stair A s 0 1 (number A L.length) (Arith.diagram A (landing X a b L)) := by
  apply Arith.transfer (P:=fun A => ∀ s, Live A s → raw A s=Arith.diagram A X →
      tip A s=number A a → edge A s 0 1 →
      Stair A s 0 1 (number A L.length) (Arith.diagram A (landing X a b L)))
  · unfold Arith.diagram
    route_form
  intro s v t y u
  rw [diagram_std] at t
  rw [number_std] at y
  rw [number_std,diagram_std]
  exact full_stair s road len re v t y u

open Arith.Moves.Siblings

theorem standard (s : ℕ) (y : raw genuine s=encode Y) (e : tip genuine s=b) (a d : ℕ) :
    rows d genuine s a=encode (Y++(wide d).more a b (Y.length+1)) := by
  induction d with
  | zero =>
    rw [rows,append_std,y,History.diagram_encode,threeRow,three_std,read_code,e,
      nxt,y,add_std,size_std,History.diagram_encode]
    rfl
  | succ d ih =>
    rw [rows_next,append_std,Siblings.control,leaf_std,read_code,ih,e,nxt,y,add_std,add_std,
      size_std,size_std,History.diagram_encode,History.diagram_encode]
    simp only [Mode.more,List.length_append,List.length_cons,twigs_len,twigs,List.append_assoc,
      List.cons_append]
    erw [show Y.length+(d+1)+1=Y.length+1+1+d by omega]
    rfl

theorem numerical (A : World) (Y : Diagram) (a b d : ℕ) :
    ∀ s, raw A s=Arith.diagram A Y → tip A s=number A b →
      rows d A s (number A a)=Arith.diagram A (Y++(wide d).more a b (Y.length+1)) ∧
      nxt A s=number A (Y.length+1) := by
  apply Arith.transfer (P:=fun A => ∀ s, raw A s=Arith.diagram A Y → tip A s=number A b →
      rows d A s (number A a)=Arith.diagram A (Y++(wide d).more a b (Y.length+1)) ∧
      nxt A s=number A (Y.length+1))
  · unfold Arith.diagram
    route_form
  intro s v h
  rw [diagram_std] at v
  rw [number_std] at h
  rw [number_std,diagram_std,number_std]
  exact ⟨standard s v h a d,by rw [nxt,v,add_std,size_std,History.diagram_encode];rfl⟩

#print axioms stair
#print axioms numerical
end
end YNext.Inside.LongTiles
