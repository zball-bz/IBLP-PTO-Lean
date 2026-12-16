import YNext.Retract

/-! A full extra physical block lies before every later nonempty
display. Track the *second* right-hand address through all the
widenings; it is just beyond the end of the intervening block. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

open IBLP.Shift.AtBlock
open YNext.Tower
variable {f g : Sizes} {a : ℕ} {Z : Diagram}

variable {P Q : Panel}

def extraAt (d h : ℕ) := op (Bands.X d) (d+2*h+5)

namespace Web

def Guard (w : Web d h a) : Prop :=
  extraAt d h <+: w.rows ∧ (extraAt d h).length<w.right 1

theorem second (w : Launch X f g d) (m : ℕ) :
    Launch.rightAt X g d (m+1) 1=(op X (m+2)).length+1 := by
  rw [Launch.on_left (by have:=Launch.count d;omega : 1<span d),←w.main.pivot,
      expand_op w.main.positive]
  exact (w.stage (m+1)).main_φ

theorem base_guard (w : Launch (Bands.X d) f g d) (h : ℕ) : (base w h).Guard := by
  change extraAt d h <+: stageAt d h ∧
    (extraAt d h).length<Launch.rightAt (Bands.X d) g d (d+2*h+4) 1
  rw [second w (d+2*h+3)]
  exact ⟨(sound030.ofPath (Bands.std d)).nested (by omega),Nat.lt_succ_self _⟩

theorem start_guard (d h : ℕ) : (start d h).Guard := by
  cases d with
  | zero => exact base_guard (d:=0) (f:=id) (g:=fun i => 2+i) small _
  | succ k => exact base_guard (f:=Origin.left k) (g:=Origin.right k) (d:=k+1) (by rw [←numbered (Nat.succ_pos k)];exact Origin.launch k) _

theorem room (w : Web d h a) : w.right 1≤w.rows.length := by
  have z := w.ready.large
  have u := (Init.spread a).grows (Init.reserve d h a)
  exact (w.ready.route.le (by omega : 1≤Init.spread a (Init.reserve d h a)) le_rfl).trans
    w.ready.stop.le

theorem next_guard {w : Web d h a} (q : w.Guard) (l : a<d) : (w.next l).Guard := by
  let Z := armed w.rows w.right a
  let v := Init.Armed.widened Z w.right a
  let y := v (Init.spread (a+1) (Init.reserve d h (a+1)))
  have one : (w.next l).right 1=w.right 1 := by
    change Init.Armed.widened Z w.right a 1= _
    rw [Init.Armed.widened,if_pos (by omega)]
  have e : (w.next l).rows=(expand Z 2).take y := rfl
  have z := w.room
  have g := q.2
  have b := (w.next l).room
  rw [one,e,List.length_take] at b
  have k : Z.dropLast=w.rows.dropLast := List.dropLast_concat
  have u : extraAt d h <+: Z.dropLast := by
    rw [k,List.dropLast_eq_take];exact List.prefix_take_iff.mpr ⟨q.1,by omega⟩
  refine ⟨?_,by rw [one];exact q.2⟩
  rw [e]
  exact List.prefix_take_iff.mpr ⟨u.trans (scanPrior ..),by omega⟩

theorem guard (d h a : ℕ) (l : a≤d) : (atBand d h a l).Guard := by
  induction a with
  | zero => exact start_guard _ _
  | succ a ih => exact next_guard (ih (by omega)) l

theorem second_part (w : Web d h d) (q : w.Guard) :
    extraAt d h <+: w.panel.part 0 ∧ (extraAt d h).length<(w.panel.part 0).length := by
  have z : 0<size w.panel.term := by change 0<size (powerAt d h);rw [powerAt_size];omega
  have g := q.2
  have b := w.room
  have u : extraAt d h <+: w.rows.dropLast := by
    rw [List.dropLast_eq_take];exact List.prefix_take_iff.mpr ⟨q.1,by omega⟩
  have o : extraAt d h <+: w.panel.diagram := u.trans (scanPrior ..)
  have v : (extraAt d h).length<w.panel.finish 0 := by
    have p : w.panel.col 0 1≤w.panel.finish 0 :=
      (w.panel.draw.col z).le (Tower.tip_pos ..) le_rfl
    change Init.col w.rows w.right d h 0 1≤_ at p
    rw [Init.Ready.mark_zero] at p
    exact g.trans_le p
  exact ⟨List.prefix_take_iff.mpr ⟨o,v.le⟩,by rw [w.panel.part_length z];exact v⟩

end Web

theorem clears_extra (u : Route (initial d h) s Q) (v : 0<size s) :
    Shift.R (extraAt d h)<Shift.R Q.out := by
  have t : 0<size Q.term := by rw [u.term];exact v
  have g := Q.part_pre t
  have e : extraAt d h <+: (initial d h).part 0 ∧
      (extraAt d h).length<((initial d h).part 0).length :=
    Web.second_part _ (Web.guard d h d le_rfl)
  rw [(u.first v).2] at e
  exact prefix_lt Q.sound (e.1.trans g) (e.2.trans_le g.length_le)

#print axioms clears_extra
end YNext.Book
