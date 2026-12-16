import IBLPShift.ExactBlock

/-! Parent edges and the actual readout, also for hidden rows. -/
namespace IBLP.Shift
open WF030
variable {X Y : Diagram} {r : Line} {k : Block} {v i j n a b c x y z : Nat}

namespace AtBlock
variable (h : AtBlock k)
include h

theorem src_piv : 0<k.P := h.pos
theorem src_room : k.P<k.X.length := h.room
theorem retained : k.X.dropLast <+: out k :=
  (show k.X.dropLast <+: k.front k.P by rw [h.before];exact scanPrior ..).trans
    (h.front_out (Nat.le_refl _) (Nat.le_of_lt h.room))

theorem out_low (p : 0<v) (l : v<k.X.length) :
    line (out k) v=k.row v :=
  (lineInitial h.retained (by rw [List.length_dropLast];omega) p).trans
    (lineInitial (List.dropLast_prefix k.X) (by rw [List.length_dropLast];omega) p).symm

theorem foundation (lo : k.P≤v) (hi : v<k.X.length) :
    line (out k) (k.φ v)=native (k.φ v) (k.full v) (k.pad v) 0 :=
  h.at_out lo hi (Nat.zero_le _)

theorem main_φ : k.φ k.P = k.Q.length+1 := by
  have e := h.frontLength (Nat.le_refl k.P)
  rw [h.before] at e;exact e.symm

theorem in_φ (lo : k.P≤v) (hi : v<k.X.length) :
    k.φ v ≤ (out k).length := Nat.le_trans (Nat.le_add_right _ _) (h.below lo hi)

theorem empty_fill (p : k.InScan v (k.row v)) (w : Cell (k.row v) x y b) (l : b<k.P) :
    k.fill v b=[] := by
  by_cases m : k.retains v b
  · obtain ⟨t,f,_,_,a⟩ := h.read_cell p.lo p.hi
      (h.hits (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.hi)) w m
    rw [a,if_neg (show ¬k.P≤t by have := f.ends.2.1;omega)]
  exact if_neg m

theorem old_edge (lo : k.P≤v) (hi : v<k.X.length) (le : (k.row v).father<k.P) :
    (line (out k) (k.φ v)).father=k.φ (k.row v).father := by
  have s := h.source lo (Nat.le_of_lt hi)
  rw [h.foundation lo hi]
  by_cases d : (k.row v).period=1
  · have e := (h.trivial_row lo hi (s.kind.1 d)).2
    rw [h.pad_eq lo hi,if_pos d,nativeEmpty,e];exact (h.mapped lo hi).father s.sh
  have p := h.complex lo hi (by have:=s.sh.pos;omega)
  have w := h.compatible p
  have f := h.actual_family lo hi w.largeOut
  rw [f.father,w.parent,AlignedBands.width,p.map.father s.sh,p.map.count,
    p.strip (by have:=p.shape.size;omega),s.sh.dstFather p.shape.size,
    h.empty_fill p p.shape.stop le,List.length_nil,Nat.add_zero]

theorem root_edge : (line (out k) (k.φ k.P)).father=k.φ (k.row k.P).father :=
  h.old_edge (Nat.le_refl _) h.room (h.rows k.P h.pos (Nat.le_of_lt h.room)).left

theorem parent (p : k.InScan v (k.row v)) : (line (out k) (k.φ v)).father=
    k.φ (k.row v).father + (k.fill v (k.row v).father).length := by
  have w := h.compatible p
  have f := h.actual_family p.lo p.hi w.largeOut
  rw [h.foundation p.lo p.hi,f.father,w.parent,AlignedBands.width,p.map.father p.shape.toShape,
    p.map.count,p.strip (by have:=p.shape.size;omega),p.shape.dstFather p.shape.size]

theorem small_parent (lo : k.P≤v) (hi : v<k.X.length) (le : (k.row v).count≤2) :
    (line (out k) (k.φ v)).father=k.φ (k.row v).father := by
  have e := (h.trivial_row lo hi le).2
  have a := (h.mapped lo hi).father (h.source lo (Nat.le_of_lt hi)).sh
  rw [h.foundation lo hi]
  rcases Nat.eq_or_lt_of_le (h.full_row lo hi).1.pos with t|t
  · have g : k.pad v=[] := by rw [Block.padEq,gap,if_pos (Or.inl t.symm)]
    rw [g,nativeEmpty,e,a]
  rw [(h.actual_family lo hi t).father,e,a]

theorem parent_gap (p : k.InScan v (k.row v)) (a : (k.row v).atN ((k.row v).count-2)=x) :
    (line (out k) (k.φ v)).father=k.φ (k.row v).father ∨
    (line (out k) (k.φ v)).father=k.φ (k.row v).father+
      (inner (out k) (k.φ x) (k.φ (k.row v).pivot)).length := by
  subst x
  rw [h.parent p]
  rcases h.fill_or_empty p p.shape.stop with u|u <;> simp [u]

theorem mapped_column (p : k.InScan v (k.row v)) (w : Cell (k.row v) x y b)
    (l : j≤(k.fill v b).length) :
    Cell (k.full v) (pathAt (k.φ x) (k.fill v b) (k.φ y) j)
      (pathAt (k.φ x) (k.fill v b) (k.φ y) (j+1)) (k.φ b+j) := by
  obtain ⟨i,u,rfl,rfl,rfl⟩ := w
  have l' : i+1<(k.basic v).count := by rw [p.map.count];exact u
  have g := (h.compatible p).col l' (j:=j) (by rw [p.strip (by omega)];exact l)
  rwa [p.left (by omega),p.left (by omega),p.strip (by omega),p.dst (by omega)] at g

theorem family_growth (p : k.InScan v (k.row v)) (l : j≤(k.pad v).length) :
    let s := line (out k) (k.φ v+j)
    s.pivot=k.side v j ∧ s.center=k.side v (j+1) ∧
    s.minPt=k.φ (k.row v).minPt ∧ s.marks=(k.full v).marks++List.range' (k.φ v) j ∧
    (∀ x y b, Cell (k.full v) x y b → Cell s x y b) ∧
    ∀ t, t<j → Cell s (k.side v t) (k.side v (t+1)) (k.φ v+t) := by
  have w := h.compatible p
  have f := h.actual_family p.lo p.hi w.largeOut
  have e := h.hits p.hi v p.lo (Nat.le_refl _)
  dsimp only
  rw [out,←h.finish,h.lookup p.lo l (by have:=p.hi;omega)]
  refine ⟨e.piv _ l,e.cen _ l,?_,?_,?_,?_⟩
  · rw [h.point p.lo l,f.minAt l,w.minPt];exact p.left (Nat.zero_le _)
  · rw [h.point p.lo l,nativeMarks _ _ l]
  · intro x y b g
    rw [h.point p.lo l];exact (f.cells l).mpr (.inl g)
  intro t lt
  rw [h.point p.lo l]
  apply (f.cells l).mpr
  right
  refine ⟨t,lt,?_,?_,rfl⟩ <;>
    rw [w.pivot,p.map.pivot p.shape.toShape,w.center,p.map.center p.shape.toShape] <;> rfl

theorem inside_parent (p : k.InScan v (k.row v)) (l : j+1≤(k.pad v).length) :
    (line (out k) (k.φ v+(j+1))).father=k.φ v+j := by
  rw [h.at_out p.lo p.hi l]
  exact (h.actual_family p.lo p.hi (h.compatible p).largeOut).parent l

end AtBlock
end IBLP.Shift
