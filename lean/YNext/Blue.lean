import YNext.First
import YNext.Seek

/-! Re-read the first blue point of the second column and expose a
three-point control at its successor, using only actual index-one moves. -/

namespace YNext
open IBLP IBLP.Shift
namespace Track
variable {X Y : Diagram} {f g : ℕ → ℕ} {i j n : ℕ}
theorem le (a : Track X f n) (l : i≤j) (b : j≤n) : f i≤f j :=
  (a.between l b).le
theorem pos (a : Track X f n) (p : 0< i) (b : i≤n) : 0<f i :=
  Nat.zero_lt_of_lt (a.strict p b)
theorem trim (a : Track X f n) (sub : Y <+: X) (l : f n≤Y.length) : Track Y f n :=
  ⟨fun _ h => (a.edge _ h).initial sub ((a.le h le_rfl).trans l)⟩
theorem switch (a : Track X f n) (e : ∀ i, i≤n → g i=f i) : Track X g n := by
  refine ⟨?_⟩
  intro i l
  rw [e _ l.le,e _ l];exact a.edge i l
end Track
end YNext
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y : Diagram} {k : Block} {r : Line} {f g F G : ℕ → ℕ}
variable {a b c e i j l m n q t v x y z : ℕ}


structure Blue (X : Diagram) (f g : ℕ → ℕ) (n : ℕ) : Prop where
  run : ThreeRun X (g 2) (g 3)
  front : Track X f (n+1)
  side : Track X g n
  tail : g n<X.length
  sep : f (n+1)<g 0
  face : ∀ i, 0< i → i≤n → Vertical X f g i

namespace First
variable (d : First X f g n) (u : 4≤n)
include d u

theorem head_four : 4<g 0 := by
  rw [←d.head 4 (by decide)]
  exact (d.front.strict (by omega) le_rfl).trans d.sep

theorem get_blue : ∃ Y r, X=Y++[r] ∧ Seek Y r (three (g 2) (g 3) (Y.length+1)) := by
  have t := d.side.strict (by omega : 4<n+1) le_rfl
  have a := d.side.strict (by decide : 0<4) (by omega)
  have b := d.head_four u
  have ne : X≠[] := List.ne_nil_of_length_pos (by rw [←d.tail];omega)
  obtain ⟨Y,r,e⟩ : ∃ Y r, X=Y++[r] :=
    ⟨X.dropLast,X.getLast ne,(List.dropLast_append_getLast ne).symm⟩
  refine ⟨Y,r,e,?_⟩
  have p : OK Y r := by unfold OK;rw [←e];exact d.valid
  have sub : Y <+: X := by rw [e];exact List.prefix_append _ _
  have len : X.length=Y.length+1 := by rw [e,List.length_append,List.length_singleton]
  have h := d.side.edge n (by omega)
  have endAt : g (n+1)=Y.length+1 := d.tail.trans len
  have eq : r.father=g n := by
    rw [d.tail,e,List.length_append,List.length_singleton] at h
    have v := h.father
    rw [last_new Y r rfl] at v
    exact v
  have reach : Under Y (g 4) r.father := by
    rw [eq]
    exact (d.side.between (by omega) (Nat.le_succ _)).trim sub (by
      have := h.lt;omega)
  have low : line Y 4=three 2 3 4 :=
    (lineInitial sub (by omega) (by decide)).symm.trans d.base
  have w := d.face 4 (by decide) (by omega)
  have l : line X (g 4)=line Y (g 4) := lineInitial sub (by omega) (by omega)
  apply Seek.blue p reach (by omega) low
  · have c := w.cell 2 (by decide)
    rw [l,d.head 2 (by decide),d.head (2+1) (by decide)] at c
    exact c
  · have c := w.cell 3 (by decide)
    rw [l,d.head 3 (by decide),d.head (3+1) (by decide)] at c
    exact c
  rw [←l,w.pivot,d.head 4 (by decide)]

theorem turn : ∃ Y, Path X Y ∧ Blue Y f g n := by
  obtain ⟨W,r,e,t⟩ := d.get_blue u
  let Y := W++[three (g 2) (g 3) (W.length+1)]
  have p : Path X Y := e.symm ▸ t.reads
  have l : W.length+1=X.length := by rw [e,List.length_append,List.length_singleton]
  have m : Y.length=W.length+1 := List.length_append
  have pre : W <+: X := by rw [e];exact List.prefix_append _ _
  have post : W <+: Y := List.prefix_append _ _
  have bound : g n≤W.length := by
    have h := d.side.strict (Nat.lt_succ_self n) le_rfl
    rw [d.tail] at h;omega
  have a := ((d.side.slice (Nat.le_succ _)).trim pre bound).extend post
  have b := d.sep.trans_le ((d.side.le (Nat.zero_le n) (Nat.le_succ _)).trans bound)
  refine ⟨Y,p,⟨d.valid.trans p,?_,a.edge 2 (by omega)⟩,(d.front.trim pre b.le).extend post,
    a,by omega,d.sep,?_⟩
  · rw [m];exact lastLine _ _
  intro i lo hi
  have z := d.side.pos lo (by omega)
  have k := (d.side.le hi (by omega)).trans bound
  exact ((d.face i lo hi).trim pre z k).extend post z k

end First

#print axioms First.turn
end YNext.Band
