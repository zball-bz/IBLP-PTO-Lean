import IBLPShift.SliceRead

/-! Every row of every block has the advertised central interval and
exactly the alignments dictated by the retained records. A hypothetical
overlap on the right is ruled out by the last member of the family.
Hence no assumptions on the intermediate, unselected rows survive. -/
namespace IBLP.Shift.AtBlock
open WF030
variable {X : Diagram} {k : Block} {v n i j x y b t : Nat}
variable (h : AtBlock k)
include h

theorem edge_bound (p : k.InScan v (k.row v)) (w : Cell (k.row v) x y b) :
    k.φ y ≤ (k.front v).length := by
  have l := h.frontLength p.lo
  have a : k.φ y≤k.φ (k.row v).pivot := by
    rcases Nat.eq_or_lt_of_le (w.le p.shape.toShape) with e|e
    · rw [e];exact Nat.le_refl _
    obtain ⟨u,e',_,rfl,_⟩ := w
    have u' := p.shape.within
    exact Nat.le_of_lt (p.tight ((k.row v).idxMem (by omega))
      ((k.row v).idxMem (by omega : (k.row v).count-1 < (k.row v).pts.length)) e)
  have z := p.base.pivotLt
  rw [p.map.pivot p.shape.toShape] at z
  omega

theorem recorded (p : k.InScan v (k.row v)) (e : k.Hits (v-1))
    (w : Cell (k.row v) x y b) :
    k.fill v b=[] ∨ k.fill v b=inner (k.front v) (k.φ x) (k.φ y) := by
  by_cases m : k.retains v b
  · obtain ⟨_,_,_,_,a⟩ := h.read_cell p.lo p.hi e w m
    rw [a];split <;> simp
  exact .inl (if_neg m)

theorem left_bands (p : k.InScan v (k.row v)) (e : k.Hits (v-1)) :
    Bands (k.basic v).atN (k.strips v) (k.basic v).count := by
  have a := h.front_rows p.lo (Nat.le_of_lt p.hi)
  rw [p.map.count]
  refine ⟨fun i j u l => p.base.strictly u (by
    have b := p.base.within;rw [p.map.count] at b;omega),?_,?_⟩
  · intro i u
    rw [p.strip u]
    by_cases l : i+1<(k.row v).count
    · have w := Cell.atIndex (r:=k.row v) l
      rcases h.recorded p e w with f|f
      · rw [f];simp
      rw [f];exact List.pairwise_reverse.mpr (insideSorted a (h.edge_bound p w) _ _)
    rw [show i=(k.row v).count-1 by omega,p.finalEmpty];simp
  intro i u z m
  rw [p.strip u] at m
  by_cases l : i+1<(k.row v).count
  · rw [p.left (Nat.le_of_lt u),p.left (Nat.le_of_lt l)]
    have w := Cell.atIndex (r:=k.row v) l
    rcases h.recorded p e w with f|f
    · rw [f] at m; contradiction
    rw [f,inner,List.mem_reverse] at m
    have r := insideBounds a (h.edge_bound p w) _ _ m
    exact ⟨r.1,l,r.2⟩
  rw [show i=(k.row v).count-1 by omega,p.finalEmpty] at m
  contradiction

theorem match_rows (p : k.InScan v (k.row v)) (e : k.Hits (v-1)) :
    AlignedBands (k.basic v) (k.full v) (k.strips v) (k.φ v) :=
  p.frozen.bands p.base.toShape p.base.large p.base.size p.shiftedWindow
    (h.full_nodup p.lo p.hi) (h.left_bands p e)

theorem complex_hit (p : k.InScan v (k.row v)) (e : k.Hits (v-1)) : k.Hit v := by
  have a := h.match_rows p e
  have r := h.actual_family p.lo p.hi a.largeOut
  have g := a.grow
  have x := a.pivot.trans (p.map.pivot p.shape.toShape)
  have y := a.center.trans (p.map.center p.shape.toShape)
  have m : k.φ (k.row v).center≤(k.front v).length := by
    have f := g.centerLt
    rw [y] at f
    have := h.frontLength p.lo;omega
  constructor
  · intro Y sub _
    have := g.spanMid
    have := g.large
    have := g.sum
    rw [if_neg (Nat.ne_of_gt p.shape.large),extendInner sub (h.front_rows p.lo (Nat.le_of_lt p.hi)) m,
      Block.padEq,gap,if_neg (by omega),x,y];rfl
  · intro j l
    rw [h.point p.lo l,r.pivotAt l,x,y];rfl
  intro j l
  rw [h.point p.lo l,r.centerAt l,x,y];rfl

theorem hits (hi : n<k.X.length) : k.Hits n := by
  induction n with
  | zero =>
    intro i l u
    have : 0<k.P := h.pos;omega
  | succ n ih =>
    have d := ih (by omega)
    intro i l u
    rcases Nat.eq_or_lt_of_le u with e|e
    · subst i
      by_cases q : (k.row (n+1)).period=1
      · exact h.simple_hit l hi q
      have a := (h.source l (Nat.le_of_lt hi)).sh.pos
      exact h.complex_hit (h.complex l hi (by omega)) d
    exact d i l (Nat.le_of_lt_succ e)

theorem compatible (p : k.InScan v (k.row v)) :
    AlignedBands (k.basic v) (k.full v) (k.strips v) (k.φ v) :=
  h.match_rows p (h.hits (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.hi))

theorem pad_eq (lo : k.P≤v) (hi : v<k.X.length) :
    k.pad v=if (k.row v).period=1 then []
      else inner (out k) (k.φ (k.row v).pivot) (k.φ (k.row v).center) :=
  (h.hits hi v lo (Nat.le_refl _)).padded _ (h.front_out lo (Nat.le_of_lt hi)) h.out_rows

theorem fill_or_empty (p : k.InScan v (k.row v)) (w : Cell (k.row v) x y b) :
    k.fill v b=[] ∨ k.fill v b=inner (out k) (k.φ x) (k.φ y) := by
  rw [extendInner (h.front_out p.lo (Nat.le_of_lt p.hi))
    (h.front_rows p.lo (Nat.le_of_lt p.hi)) (h.edge_bound p w)]
  exact h.recorded p (h.hits (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.hi)) w

theorem next_block : AtBlock ⟨k.X,k.m+1⟩ := by
  have hp : k.P<k.X.length := h.room
  have a : 0<k.X.length := h.ne
  have z := (h.hits (show k.X.length-1<k.X.length by omega)).pre h.toSetUp (by omega) (by omega)
  rw [Nat.sub_add_cancel a,h.terminal] at z
  exact ⟨⟨h.toBare,z⟩,h.std⟩

omit h in
theorem all (s : Path IBLP.D X) (p : 0<(active X).pivot) (i : Nat) : AtBlock ⟨X,i⟩ := by
  induction i with
  | zero => exact first s p
  | succ i ih => exact ih.next_block

#print axioms all
#print axioms compatible
#print axioms pad_eq
end IBLP.Shift.AtBlock
