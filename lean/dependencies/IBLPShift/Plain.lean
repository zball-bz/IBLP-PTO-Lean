import IBLPShift.At02

/-!
A raw copy at a two-point last line needs no new completion.
This theorem uses the actual transfer of stars and scan in IBLP030.
-/
namespace IBLP.Shift.Plain
open WF030
variable {X : Diagram} {a b v w : Nat} {r : Line}

def Pure (X : Diagram) := (active X).minPt = (active X).pivot

theorem addr (s : Pure X) (x : Nat) :
    shiftPt X x = if x < (active X).pivot then x else x + (X.length-(active X).pivot) := by
  unfold shiftPt Line.ap
  rw [s]
  split
  · rfl
  · rw [if_pos (by omega : (active X).pivot≤x)]

theorem mono (s : Pure X) (p : a≤b) : shiftPt X a ≤ shiftPt X b := by
  rw [addr s,addr s]; split <;> split <;> omega

theorem unmoved (s : Pure X) (f : Frame X) (va : 0<v) (vb : v≤X.length) :
    (line (copy X) (shiftPt X v)).father = shiftPt X (line X v).father := by
  by_cases hi : (active X).pivot ≤ v
  · rw [f.here hi vb]
    exact (show Mapped (shiftPt X) (line X v) (transfer X (active X) (line X v)) from
      ⟨rfl,rfl⟩).father (f.rows v va vb)
  · have lt := (f.rows v va vb).left
    have := f.room
    rw [addr s,if_pos (by omega : v<(active X).pivot),f.kept va (by omega),addr s,
      if_pos (by omega : (line X v).father < (active X).pivot)]

theorem next (s : Pure X) (f : Frame X) : Pure (copy X) := by
  have m : Mapped (shiftPt X) (active X) (transfer X (active X) (active X)) := ⟨rfl,rfl⟩
  unfold Pure
  rw [f.ready.control,m.pivot f.ctrl,Line.minPt,m.val (by have := f.ctrl.longer;omega)]
  exact congrArg _ s

theorem clean_next (s : Pure X) (f : Frame X) (h : Clean X) : Clean (copy X) := by
  intro i p l
  by_cases w : i<X.length
  · rw [f.kept p w]
    exact settled_move (f.rows i p w.le) (h i p w.le) (fun _ a t => f.kept a (by omega))
  let j := i-(X.length-(active X).pivot)
  rw [f.ready.size] at l
  have lo : (active X).pivot ≤ j := by unfold j;have:=f.room;omega
  have hi : j ≤ X.length := by unfold j;omega
  have pj := f.pos.trans_le lo
  rw [show i=shiftPt X j by rw [f.strip lo];unfold j;omega, f.here lo hi]
  have a := f.rows j pj hi
  have m : Mapped (shiftPt X) (line X j) (transfer X (active X) (line X j)) := ⟨rfl,rfl⟩
  obtain ⟨d,sorted,c⟩ := h j pj hi
  refine ⟨by simpa only [Kind,transferCount,transferPeriod],?_,?_⟩
  · exact (sorted.filter _).map (shiftPt X) (fun _ _ h => mono s h)
  · intro l
    have cp := Nat.lt_of_le_of_lt (Nat.zero_le _) a.pivotCenter
    have cl := (a.bounded ((line X j).idxMem a.within)).trans hi
    rw [m.center a,m.pivot a,unmoved s f cp cl]
    exact mono s (c l)

theorem fields (s : Pure X) (f : Frame X) (h : Clean X) (n : Nat) :
    Pure (copies X n) ∧ Frame (copies X n) ∧ Clean (copies X n) := by
  induction n with
  | zero => exact ⟨s,f,h⟩
  | succ n ih => exact ⟨next ih.1 ih.2.1,ih.2.1.next,clean_next ih.1 ih.2.1 ih.2.2⟩

theorem keeps (_s : Pure X) (f : Frame X) (n : Nat) :
    X.dropLast <+: (copies X n).dropLast := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    have a := f.each n
    obtain ⟨u,h⟩ := a.ready.start
    rw [copies,h]
    exact ih.trans (List.prefix_append _ _)

theorem raw (s : Pure X) (f : Frame X) (h : Clean X) (n : Nat) :
    expand X n = (copies X n).dropLast := by
  obtain ⟨_,u,d⟩ := fields s f h n
  have e := List.prefix_iff_eq_append.mp (keeps s f n)
  rw [List.length_dropLast] at e
  have c := d.initial u.rows (List.dropLast_prefix _)
  have g := u.rows.dropLast
  rw [expand,dry (by rw [e];exact c) (by rw [e];exact g),e]

theorem stars (s : Pure X) (r : Line) :
    transfer X (active X) r = pushLine (shiftPt X) r := by
  have pass (b : ℕ) : survives X (active X) r b = true := by
    unfold survives
    split
    · rfl
    next v e =>
      have t : decide (v < (active X).pivot) = true := List.find?_some (p:=fun j => decide (j < (active X).pivot)) e
      have l : v < (active X).pivot := of_decide_eq_true t
      rw [s,decide_eq_true l]
      rfl
  rw [transfer,List.filter_eq_self.mpr (fun _ _ => pass _)]
  rfl

#print axioms raw
end IBLP.Shift.Plain
