import IBLPShift.Propagation

/-! Every suitable three-point control produces an unbounded number of
consecutive vertices on the q-path, with no growth in the family of
the new root. The physical addresses are not assumed consecutive. -/
namespace IBLP.Shift
open WF030
variable {X Y : Diagram} {r s : Line} {k : Block} {v i j n m a b c x y z : Nat}

theorem line_ext (e : r.period=s.period) (u : r.pts=s.pts) (m : r.marks=s.marks) : r=s := by
  cases r;cases s;congr

theorem Qedge.inner (w : Qedge X x y) : WF030.inner X x y=[] :=
  (Road.last w).inside_eq (Nat.le_refl _)

theorem Qedge.initial (e : Qedge X a b) (p : Y <+: X) (l : b≤Y.length) : Qedge Y a b := by
  refine ⟨e.lt,l,?_⟩
  rw [←lineInitial p l (by have:=e.lt;omega),e.father]

theorem Qedge.initial' (e : Qedge X a b) (l : b≤n) : Qedge (X.take n) a b :=
  e.initial (List.take_prefix _ _) (by rw [List.length_take];have:=e.bound;omega)

def short2 (x y z a b : Nat) : Line := ⟨3,[x,y,z,a,b],[]⟩

namespace AtBlock
variable (h : AtBlock k)
include h

theorem fixed_old (l : z<k.A) : k.φ z=z := h.old _ l

theorem keeps (lo : k.P≤v) (hi : v<k.X.length) (t : (k.row v).count≤2) (e : k.pad v=[]) :
    line (out k) (k.φ v) = ⟨(k.row v).period,(k.row v).pts.map k.φ,[]⟩ := by
  obtain ⟨u,z⟩ := h.trivial_row lo hi t
  rw [h.foundation lo hi,e,nativeEmpty,z]
  exact line_ext (h.mapped lo hi).per (h.mapped lo hi).pts u

theorem keeps_three (lo : k.P≤v) (hi : v<k.X.length) (t : k.row v=three a b v) :
    line (out k) (k.φ v) = three (k.φ a) (k.φ b) (k.φ v) := by
  have e : k.pad v=[] := by rw [h.pad_eq lo hi,t,if_pos rfl]
  rw [h.keeps lo hi (by rw [t];exact Nat.le_refl 2) e,t];rfl

theorem keeps_small (lo : k.P≤v) (hi : v<k.X.length) (t : k.row v=short2 x y z a v)
    (edge : Qedge (out k) (k.φ y) (k.φ z)) :
    line (out k) (k.φ v) = short2 (k.φ x) (k.φ y) (k.φ z) (k.φ a) (k.φ v) := by
  have e : k.pad v=[] := by
    rw [h.pad_eq lo hi,t,if_neg (by change ¬3=1;decide)]
    exact edge.inner
  rw [h.keeps lo hi (by rw [t];exact Nat.le_refl 2) e,t];rfl

theorem keeps_old_small (lo : k.P≤v) (hi : v<k.X.length) (t : k.row v=short2 x y z a v)
    (u : Qedge k.X y z) (l : x<k.A) (q : z<k.A) :
    line (out k) (k.φ v) = short2 x y z (k.φ a) (k.φ v) := by
  have g : y<k.A := Nat.lt_trans u.lt q
  have e : Qedge (out k) (k.φ y) (k.φ z) := by
    rw [h.old _ g,h.old _ q]
    have f : z<k.X.length := Nat.lt_trans q (Nat.lt_of_le_of_lt h.ctrl.minimum h.room)
    exact (u.initial (List.dropLast_prefix _) (by rw [List.length_dropLast];omega)).lift h.retained
  rw [h.keeps_small lo hi t e,h.old _ l,h.old _ g,h.old _ q]

end AtBlock

structure ThreeRun (X : Diagram) (a b : Nat) : Prop where
  std : Path IBLP.D X
  row : active X=three a b X.length
  edge : Qedge X a b

namespace ThreeRun
variable (h : ThreeRun X a b)
include h
theorem pivot : (active X).pivot=b := by rw [h.row];rfl
theorem positive : 0<(active X).pivot := by rw [h.pivot];have:=h.edge.lt;omega
theorem frame : Frame X := ⟨(sound030.ofPath h.std).ready h.positive,(sound030.ofPath h.std).rows⟩
theorem atBlock (n : Nat) : AtBlock ⟨X,n⟩ := AtBlock.all h.std h.positive _
theorem before (n : Nat) : site X (n+1) a=site X n b := by
  have t : shiftPt X a=b := by
    rw [shiftPt,h.row,Line.ap]
    have l := h.edge.lt
    change (if a<a then a else if b≤a then _ else _) = b
    rw [if_neg (by omega),if_neg (by omega)]
    simp [Line.atN]
  rw [h.frame.siteMid (by rw [h.row];exact Nat.le_refl _) (by rw [h.pivot];exact h.edge.lt)
    (by rw [h.row];simp),t]

theorem first : site X 1 b=X.length := h.pivot ▸ h.frame.startSite

theorem edge_next (n : Nat) :
    Qedge (expand X (n+1)) (site X n b) (site X (n+1) b) := by
  let k : Block := ⟨X,n⟩
  have d : AtBlock k := h.atBlock n
  have e : k.P=b := h.pivot
  have u : k.φ a=site X n b := h.before n
  have l : (line (AtBlock.out k) (k.φ b)).father=k.φ a := by
    have p := d.root_edge
    rw [e,show (k.row b).father=a from h.edge.father] at p
    exact p
  have w := d.out_rows _ (d.pos_φ (show k.P≤b by omega))
    (d.in_φ (by omega) (by have:=d.src_room;omega))
  rw [←u]
  exact ⟨l ▸ w.left,d.in_φ (by omega) (by have:=d.src_room;omega),l⟩

theorem root_next (orig : line X b=short2 x y z a b) (xy : Qedge X y z)
    (l : x<a) (u : z<a) (n : Nat) :
    line (expand X (n+1)) (site X (n+1) b) = short2 x y z (site X n b) (site X (n+1) b) := by
  let k : Block := ⟨X,n⟩
  have d : AtBlock k := h.atBlock n
  have e : k.P=b := h.pivot
  have f : k.A=a := by change (active X).minPt=a;rw [h.row];rfl
  rw [← h.before n]
  exact d.keeps_old_small (v:=b) (by omega) (by have:=d.src_room;omega) orig xy
    (by omega) (by omega)

theorem roots (orig : line X b=short2 x y z a b) (xy : Qedge X y z)
    (l : x<a) (u : z<a) (f : i<m) :
    line (expand X m) (site X (i+1) b) = short2 x y z (site X i b) (site X (i+1) b) := by
  rw [lineInitial (h.frame.ready.more h.frame.ctrl f) (h.edge_next i).bound
    (by have:=(h.edge_next i).lt;omega)]
  exact h.root_next orig xy l u i

theorem run (f : i<m) :
    Qedge (expand X m) (site X i b) (site X (i+1) b) :=
  (h.edge_next i).lift (h.frame.ready.more h.frame.ctrl f)

theorem along (n : Nat) : Road (expand X (n+1)) b
    ((List.range n).map fun i => site X (i+1) b) (site X (n+1) b) := by
  induction n with
  | zero => exact .last (h.edge_next 0)
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_cons,List.map_nil]
    exact (ih.lift (h.frame.ready.more h.frame.ctrl (Nat.le_succ _))).more (h.edge_next _)

theorem long (n : Nat) : (inner (op X (n+2)) b (site X (n+1) b)).length=n := by
  rw [expand_op h.positive,inner,(h.along n).inside_eq (Nat.le_refl _),
    List.length_map,List.length_range]

end ThreeRun
end IBLP.Shift
