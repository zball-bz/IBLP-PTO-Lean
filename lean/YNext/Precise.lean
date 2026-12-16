import YNext.Regular
import IBLPShift.Run

/-! Exact image of one source cell in any completed copy. In particular
the possible empty branch in AtBlock.fill_or_empty cannot discard a
nonempty inner path. -/
namespace YNext
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock

variable {X : Diagram} {k : Block} {i j n v x y z b : ℕ}

theorem Under.neighbor (a : Under X x (x+1)) : Qedge X x (x+1) := by
  obtain ⟨z,h,e⟩ := a.last (Nat.lt_succ_self _)
  have := h.le
  have := e.lt
  exact (show z=x by omega) ▸ e

/-- The first n edges use consecutive addresses, and then reach y. -/
structure Inserted (X : Diagram) (x n y : ℕ) : Prop where
  track : Track X (fun j => x+j) n
  last : Qedge X (x+n) y

namespace Inserted

theorem under (e : Inserted X x n y) : Under X x y :=
  (e.track.between (i:=0) (Nat.zero_le n) le_rfl).step e.last

theorem zero (e : Qedge X x y) : Inserted X x 0 y :=
  ⟨⟨by intro _ h;omega⟩,e⟩

theorem road (e : Inserted X x n y) : Road X x (List.range' (x+1) n) y := by
  induction n generalizing y with
  | zero => exact .last e.last
  | succ n ih =>
    have prev : Inserted X x n (x+(n+1)) :=
      ⟨e.track.slice (Nat.le_succ _),e.track.edge n (Nat.lt_succ_self _)⟩
    rw [List.range'_1_concat,show x+1+n=x+(n+1) by omega]
    exact (ih prev).more e.last

theorem inner_eq (e : Inserted X x n y) :
    inner X x y=List.range' (x+1) n := e.road.inside_eq le_rfl

theorem length (e : Inserted X x n y) : (inner X x y).length=n := by
  rw [e.inner_eq,List.length_range']

end Inserted

namespace Exact
variable (h : AtBlock k)
include h

theorem row (lo : k.P≤v) (hi : v<k.X.length) :
    Regular (out k) (line (out k) (k.φ v)) (k.φ v) :=
  Regular.of_path h.out_std ⟨h.pos_φ lo,h.in_φ lo hi⟩

theorem image (p : k.InScan v (k.row v)) (c : Cell (k.row v) x y b)
    (l : j≤(k.fill v b).length) :
    Cell (line (out k) (k.φ v)) (pathAt (k.φ x) (k.fill v b) (k.φ y) j)
      (pathAt (k.φ x) (k.fill v b) (k.φ y) (j+1)) (k.φ b+j) :=
  (h.family_growth p (Nat.zero_le _)).2.2.2.2.1 _ _ _ (h.mapped_column p c l)

theorem fill (p : k.InScan v (k.row v)) (c : Cell (k.row v) x y b) :
    k.fill v b=inner (out k) (k.φ x) (k.φ y) := by
  rcases h.fill_or_empty p c with e|e
  · have a := image h p c (Nat.zero_le _)
    rw [e,pathZero,show 0+1=([] : List ℕ).length+1 by rfl,pathEnd] at a
    exact e.trans ((row h p.lo p.hi).cell a).inner.symm
  exact e

theorem source (p : k.InScan v (k.row v)) (c : Cell (k.row v) x y b) :
    Track (out k) (pathAt (k.φ x) (k.fill v b) (k.φ y)) ((k.fill v b).length+1) :=
  ⟨fun _ l => (row h p.lo p.hi).cell (image h p c (Nat.le_of_lt_succ l))⟩

theorem head (p : k.InScan v (k.row v)) (c : Cell (k.row v) x y b) :
    Track (out k) (fun j => k.φ b+j) (k.fill v b).length := by
  have a := row h p.lo p.hi
  have f : ∀ j, j≤(k.fill v b).length → Under (out k) (k.φ b+j) (k.φ v) :=
    fun _ l => a.filled _ (List.mem_of_mem_drop ((image h p c l).right a.sh))
  refine ⟨?_⟩
  intro j l
  exact ((f j l.le).left (f (j+1) l) (Nat.le_succ _)).neighbor

theorem last (p : k.InScan v (k.row v)) :
    Inserted (out k) (k.φ (k.row v).father)
      (inner (out k) (k.φ ((k.row v).atN ((k.row v).count-2)))
        (k.φ (k.row v).pivot)).length (k.φ v) := by
  rw [←fill h p p.shape.stop]
  refine ⟨head h p p.shape.stop,?_⟩
  rw [←h.parent p]
  exact (row h p.lo p.hi).father

theorem parent (p : k.InScan v (k.row v)) :
    (line (out k) (k.φ v)).father=k.φ (k.row v).father+
      (inner (out k) (k.φ ((k.row v).atN ((k.row v).count-2))) (k.φ (k.row v).pivot)).length :=
  (last h p).last.father

theorem edge (lo : k.P≤v) (hi : v<k.X.length) :
    Under (out k) (k.φ (k.row v).father) (k.φ v) := by
  by_cases q : (k.row v).period=1
  · have e := h.small_parent lo hi ((h.source lo hi.le).kind.1 q)
    rw [←e]
    exact .one (row h lo hi).father
  exact (last h (h.complex lo hi (by have:=(h.source lo hi.le).sh.pos;omega))).under

end Exact

#print axioms Exact.fill
#print axioms Exact.last
#print axioms Exact.edge
end YNext
