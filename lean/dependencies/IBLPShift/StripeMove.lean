import IBLPShift.Stripe

/-! Simultaneous transport of all later stripes across an arbitrarily
long operation on a three-point control. -/
namespace IBLP.Shift
open WF030

variable {X Y : Diagram} {C : Line} {k : Block} {i j m n a b c x y z p v : Nat} {L : List Nat}
namespace AtBlock
variable (h : AtBlock k)
include h

theorem above (l : k.P≤x) : k.X.length≤k.φ x := by
  rw [show k.φ x=pin k.X (k.atRaw x) from rfl]
  rcases Nat.eq_or_lt_of_le (h.high l) with e|e
  · rw [←e,pinFixed (Nat.le_refl _)];exact Nat.le_refl _
  have g := h.rising e
  rw [pinFixed (Nat.le_refl _)] at g;omega

theorem tick (d : Tick k.X x y) (w : InkBase k.X) (small : 2<k.A) (lo : k.P≤x) (hi : y<k.X.length) :
    Tick (out k) (k.φ x) (k.φ y) := by
  have u := Nat.le_trans lo (Nat.le_of_lt d.lt)
  have t := h.keeps_old_small u hi d.row w.two (by omega) small
  have l : k.φ x<k.φ y := h.siteOrder lo d.lt _
  have z : 2<k.φ x := by
    have g : k.A≤k.P := h.ctrl.minimum
    have := h.above lo
    have := h.src_room
    omega
  exact ⟨⟨l,h.in_φ u hi,by rw [t];rfl⟩,z,t⟩

theorem divider (d : Divider k.X y z) (lo : k.P≤y) (hi : z<k.X.length)
    (cond : k.P=y ∨ (k.row y).count≤2) :
    Divider (out k) (k.φ y) (k.φ z) := by
  have u := Nat.le_trans lo (Nat.le_of_lt d.lt)
  have t := h.keeps_three u hi d.row
  have l : k.φ y<k.φ z := h.siteOrder lo d.lt _
  have r : (line (out k) (k.φ y)).father=k.φ (line k.X y).father := by
    rcases cond with e|e
    · subst y;exact h.root_edge
    exact h.small_parent lo (Nat.lt_trans d.lt hi) e
  exact ⟨⟨l,h.in_φ u hi,by rw [t];rfl⟩,by rw [r,t]⟩

theorem stroke (d : Stroke k.X x n y) (w : InkBase k.X) (small : 2<k.A)
    (lo : k.P≤x) (hi : y<k.X.length) : Stroke (out k) (k.φ x) n (k.φ y) := by
  induction d with
  | nil => exact .nil _
  | cons a f ih =>
    have g := f.le
    have l := a.lt
    exact .cons (h.tick a w small lo (by omega)) (ih (by omega) hi)

theorem stripes (d : Stripes k.X x L y) (w : InkBase k.X) (small : 2<k.A)
    (lo : k.P≤x) (hi : y<k.X.length) : Stripes (out k) (k.φ x) L (k.φ y) := by
  induction d with
  | nil => exact .nil _
  | @cons n x y z t L f a m ih =>
    have g := m.le
    have l := a.lt
    have r := f.lt
    obtain ⟨_,_,d⟩ := f.last
    have e : (k.row y).count≤2 := by rw [show k.row y=_ from d.row];exact Nat.le_refl _
    exact .cons (h.stroke f w small lo (by omega)) (h.divider a (by omega) (by omega)
      (.inr e)) (ih (by omega) hi)
end AtBlock

namespace ThreeRun
variable (h : ThreeRun X a b)
include h

theorem ticks (orig : Tick X a b) (w : InkBase X) (n : Nat) :
    Stroke (expand X n) b n (site X n b) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have u := h.root_next orig.row w.two (by have:=orig.high;omega) orig.high n
    have z : 2<site X n b := by
      have l := ih.le
      have := orig.high;have:=orig.lt;omega
    exact (ih.lift (h.frame.ready.more h.frame.ctrl (Nat.le_succ _))).snoc ⟨h.edge_next n,z,u⟩

theorem lengthen (orig : Tick X a b) (w : InkBase X) (n : Nat) :
    Stroke (expand X (n+1)) a (n+2) (site X (n+1) b) := by
  have e := h.atBlock n
  have f : b<X.length := h.pivot ▸ h.frame.room
  have d := orig.initial (List.dropLast_prefix X) (by rw [List.length_dropLast];omega)
  exact .cons (d.lift e.retained) (h.ticks orig w (n+1))

end ThreeRun
end IBLP.Shift
