import IBLPShift.Road

/-! The literal uncompleted copies behind 01, 030 and all F_(d+1).
A narrow block copies one quad. A wide one also copies a three-point
row and d four-point rows. The initial endpoints need not be consecutive. -/
namespace IBLP.Shift.Tiles
open WF030

def twigs (a b z : Nat) : Nat → Diagram
  | 0 => []
  | i+1 => twigs a b z i ++ [quad a b z (z+1+i)]

theorem twigs_len (a b z d : Nat) : (twigs a b z d).length=d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [twigs,ih]

inductive Mode where
  | narrow (c : Nat)
  | wide (d : Nat)

namespace Mode

def start : Mode → Nat
  | .narrow c => c
  | .wide _ => 0

def row (w : Mode) (a b : Nat) := quad w.start (w.start+1) a b

def more (a b z : Nat) : Mode → Diagram
  | .narrow _ => []
  | .wide d => three a b z :: twigs a b z d

def tile (w : Mode) (a b : Nat) := w.row a b :: w.more a b (b+1)

def width : Mode → Nat
  | .narrow _ => 1
  | .wide d => d+2

def ctrl (a b : Nat) : Mode → Line
  | .narrow _ => three a b (b+1)
  | .wide d => quad a b (b+1) (b+(d+2))

def middle (b : Nat) : Mode → Nat
  | .narrow _ => b
  | .wide _ => b+1

theorem tile_len (w : Mode) (a b : Nat) : (w.tile a b).length=w.width := by
  cases w <;> simp [tile,more,twigs_len,width]

theorem middle_lt (w : Mode) (b : Nat) : w.middle b < b+w.width := by
  cases w <;> simp [middle,width]

theorem min (w : Mode) (a b : Nat) : (w.ctrl a b).minPt=a := by cases w <;> rfl
theorem piv (w : Mode) (a b : Nat) : (w.ctrl a b).pivot=b := by cases w <;> rfl

variable {a b c n : Nat} {w : Mode} {X Y : Diagram}

theorem next_a (w : Mode) (low : a<b) (n : Nat) :
    (w.ctrl a b).ap n a=w.middle b := by
  rw [Line.ap,w.min,w.piv,if_neg (by omega),if_neg (by omega)]
  cases w <;> simp [ctrl,three,quad,Line.atN,middle]

theorem next_hi (w : Mode) (a : Nat) (low : a<b) (x : Nat) (p : b≤x) :
    (w.ctrl a b).ap (b+w.width) x=x+w.width := by
  rw [Line.ap,w.min,w.piv,if_neg (by omega),if_pos p,Nat.add_sub_cancel_left]

theorem transfer_branch (X : Diagram) (q : a<b) (l : X.length=b+w.width) (i : Nat) :
    transfer X (w.ctrl a b) (quad a b (b+1) (b+1+1+i)) =
      quad (w.middle b) (b+w.width) (b+w.width+1) (b+w.width+1+1+i) := by
  simp only [transfer,quad,List.filter_nil,List.map_cons,List.map_nil,l,w.next_a q,
    w.next_hi a q _ (Nat.le_refl b), w.next_hi a q (b+1) (by omega),
    w.next_hi a q (b+1+1+i) (by omega)]
  rw [show b+1+w.width=b+w.width+1 by omega,
      show b+1+1+i+w.width=b+w.width+1+1+i by omega]

theorem transfer_twigs (X : Diagram) (q : a<b) (l : X.length=b+w.width) (d : Nat) :
    (twigs a b (b+1) d).map (transfer X (w.ctrl a b)) =
      twigs (w.middle b) (b+w.width) (b+w.width+1) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [twigs,twigs,List.map_append,ih,List.map_cons,List.map_nil,
      transfer_branch X q l]

theorem transfer_three (X : Diagram) (q : a<b) (l : X.length=b+w.width) :
    transfer X (w.ctrl a b) (three a b (b+1)) =
      three (w.middle b) (b+w.width) (b+w.width+1) := by
  simp only [transfer,three,List.filter_nil,List.map_cons,List.map_nil,l,w.next_a q,
    w.next_hi a q _ (Nat.le_refl b),w.next_hi a q (b+1) (by omega)]
  rw [show b+1+w.width=b+w.width+1 by omega]

theorem transfer_ctrl (X : Diagram) (q : a<b) (l : X.length=b+w.width) :
    transfer X (w.ctrl a b) (w.ctrl a b) = w.ctrl (w.middle b) (b+w.width) := by
  cases w with
  | narrow c => exact transfer_three X q l
  | wide d =>
    have r := transfer_branch X q l d
    rw [show b+1+1+d=b+(d+2) by omega,show b+(wide d).width+1+1+d=b+(wide d).width+(d+2) by omega] at r
    exact r

theorem transfer_tile (X : Diagram) (u : w.start+1<a) (q : a<b) (l : X.length=b+w.width) :
    (w.tile a b).map (transfer X (w.ctrl a b)) = w.tile (w.middle b) (b+w.width) := by
  have lo (x : Nat) (p : x<a) : (w.ctrl a b).ap (b+w.width) x=x := by
    rw [Line.ap,w.min,if_pos p]
  rw [tile,List.map_cons,tile]
  congr 1
  · simp only [row,transfer,quad,List.filter_nil,List.map_cons,List.map_nil,l,
      lo w.start (by omega),lo (w.start+1) u,w.next_a q,w.next_hi a q _ (Nat.le_refl b)]
  cases w with
  | narrow c => rfl
  | wide d =>
    rw [more,more,List.map_cons,transfer_three X q l,transfer_twigs X q l]

def pack (w : Mode) (V : Diagram) (a b : Nat) :=
  V++w.tile a b++[w.ctrl a b]

theorem copy_pack (V : Diagram) (u : w.start+1<a) (q : a<b) (e : V.length+1=b) :
    copy (w.pack V a b) = w.pack (V++w.tile a b) (w.middle b) (b+w.width) := by
  have l : (w.pack V a b).length=b+w.width := by
    rw [pack,List.length_append,List.length_append,w.tile_len,List.length_singleton];omega
  have k : active (w.pack V a b)=w.ctrl a b := by simp [active,pack]
  have dr : (w.pack V a b).drop (b-1)=w.tile a b++[w.ctrl a b] := by
    rw [pack,List.append_assoc]
    exact List.drop_left' (by omega)
  have dl : (w.pack V a b).dropLast=V++w.tile a b := by rw [pack,List.dropLast_concat]
  rw [copy,k,w.piv,dr,dl,List.map_append,transfer_tile _ u q l,List.map_cons,List.map_nil,
    transfer_ctrl _ q l,List.append_assoc]
  unfold pack
  simp only [List.append_assoc]

def raw (w : Mode) (a b : Nat) : Nat → Diagram
  | 0 => []
  | k+1 => w.tile a b ++ w.raw (w.middle b) (b+w.width) k

theorem raw_len (w : Mode) (a b k : Nat) : (w.raw a b k).length=k*w.width := by
  induction k generalizing a b with
  | zero => simp [raw]
  | succ k ih => rw [raw,List.length_append,tile_len,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_first (X : Diagram) (k : Nat) : copies X (k+1)=copies (copy X) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,ih];rfl

theorem raw_drop (V : Diagram) (u : w.start+1<a) (q : a<b) (e : V.length+1=b) (k : Nat) :
    (copies (w.pack V a b) k).dropLast = V++w.tile a b++w.raw (w.middle b) (b+w.width) k := by
  induction k generalizing V a b with
  | zero => simp [copies,pack,raw]
  | succ k ih =>
    have g : b≤w.middle b := by cases w <;> simp [middle]
    rw [copies_first,copy_pack V u q e,
        ih _ (by omega) (w.middle_lt b) (by rw [List.length_append,w.tile_len];omega),
        raw,List.append_assoc (V++w.tile a b)]

end Mode
end IBLP.Shift.Tiles
