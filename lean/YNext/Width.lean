import YNext.CarryPath

/-! Width propagation along an ordinary pivot.  This description of the
completed parent graph makes no reference to stars, frozen records,
compatibility witnesses or any additional control conditions. -/
namespace YNext
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock

variable {k : Block} {x y z u v m n b : ℕ}

def width (k : Block) (v : ℕ) :=
  (inner (out k) (k.φ (k.row v).father) (k.φ v)).length

namespace Exact

theorem width_eq (e : Qedge k.X x y) :
    width k y=(inner (out k) (k.φ x) (k.φ y)).length := by
  rw [width,Block.row,e.father]

variable (h : AtBlock k)
include h

theorem original (lo : k.P≤v) (hi : v<k.X.length) : Regular k.X (k.row v) v :=
  Regular.of_path h.std ⟨h.pos.trans_le lo,hi.le⟩

theorem fill_path (p : k.InScan v (k.row v)) (c : Cell (k.row v) x y b) :
    k.fill v b=inner (out k) (k.φ (k.row y).father) (k.φ y) := by
  have e := (original h p.lo p.hi).cell c
  rw [Block.row,e.father,fill h p c]

theorem fill_width (p : k.InScan v (k.row v)) (c : Cell (k.row v) x y b) :
    (k.fill v b).length=width k y := congrArg List.length (fill_path h p c)

theorem pad_width (p : k.InScan v (k.row v)) :
    (k.pad v).length=width k (k.row v).center := by
  rw [h.pad_eq p.lo p.hi,if_neg p.shape.large.ne',
    width_eq ((original h p.lo p.hi).center)]

theorem inherit (p : k.InScan v (k.row v)) :
    Inserted (out k) (k.φ (k.row v).father) (width k (k.row v).pivot) (k.φ v) := by
  rw [width_eq ((original h p.lo p.hi).last_cell p.shape.size)]
  exact last h p

theorem pivot (p : k.InScan v (k.row v)) :
    width k v = width k (k.row v).pivot := (inherit h p).length

theorem same_iff (lo : k.P≤v) (hi : v<k.X.length) :
    width k v = 0 ↔ Qedge (out k) (k.φ (k.row v).father) (k.φ v) := by
  refine ⟨?_,fun e => (Inserted.zero e).length⟩
  intro e
  by_cases small : (k.row v).period=1
  · rw [←h.small_parent lo hi ((h.source lo hi.le).kind.1 small)]
    exact (row h lo hi).father
  have p := h.complex lo hi (by have:=(h.source lo hi.le).sh.pos;omega)
  rw [pivot h p] at e
  have t := (inherit h p).last
  rw [e,Nat.add_zero] at t
  exact t

theorem old_width (lo : k.P≤v) (hi : v<k.X.length) (f : (k.row v).father<k.P) :
    width k v=0 := by
  rw [same_iff h lo hi,←h.old_edge lo hi f]
  exact (row h lo hi).father

theorem thin_width (lo : k.P≤v) (hi : v<k.X.length) (f : (k.row v).count≤2) :
    width k v=0 := by
  rw [same_iff h lo hi,←h.small_parent lo hi f]
  exact (row h lo hi).father

theorem propagate (lo : k.P≤v) (hi : v<k.X.length) (f : 1<(k.row v).count) :
    width k v=width k (k.row v).pivot := by
  by_cases a : (k.row v).period=1
  · have l := (h.source lo hi.le).kind.1 a
    -- For a triple the sole paired address is the pivot.  The image of
    -- its preceding edge is preserved by copying the unchanged triple.
    have e := (original h lo hi).last_cell f
    have p := row h lo hi
    have z : k.pad v=[] := by rw [h.pad_eq lo hi,if_pos a]
    have q := h.keeps lo hi l z
    have d : (line (out k) (k.φ v)).count=(k.row v).count := by
      rw [q];simp [Line.count]
    have g := p.last_cell (by rw [d];exact f)
    have m : Mapped k.φ (k.row v) (line (out k) (k.φ v)) := by
      rw [q];exact ⟨rfl,rfl⟩
    rw [d,m.pivot (h.source lo hi.le).sh,m.val (by
      have := (h.source lo hi.le).sh.within;omega)] at g
    rw [thin_width h lo hi l,width_eq e,g.inner];rfl
  exact pivot h (h.complex lo hi (by have:=(h.source lo hi.le).sh.pos;omega))

theorem inserted (lo : k.P≤v) (hi : v<k.X.length) :
    Inserted (out k) (k.φ (k.row v).father) (width k v) (k.φ v) := by
  by_cases a : (k.row v).period=1
  · have e := thin_width h lo hi ((h.source lo hi.le).kind.1 a)
    rw [e]
    exact .zero ((same_iff h lo hi).mp e)
  have p := h.complex lo hi (by have:=(h.source lo hi.le).sh.pos;omega)
  rw [pivot h p]
  exact inherit h p

theorem inserted_edge (lo : k.P≤v) (hi : v<k.X.length) (e : Qedge k.X x v) :
    Inserted (out k) (k.φ x) (width k v) (k.φ v) := by
  rw [←e.father];exact inserted h lo hi

theorem parent_width (lo : k.P≤v) (hi : v<k.X.length) :
    (line (out k) (k.φ v)).father=k.φ (k.row v).father+width k v :=
  (inserted h lo hi).last.father

end Exact
#print axioms Exact.propagate
#print axioms Exact.inserted
#print axioms Exact.pad_width
end YNext
