import IBLPShift.Standard
import IBLPShift.Road

/-! Arithmetic of one block in a standard expansion. Only a pivot
history for earlier whole blocks is needed. The whole history inside
the block will be derived from orderedness of the actual output.
No annotations from the proof of well-foundedness are required. -/
namespace IBLP.Shift
open WF030

structure AtBlock (k : Block) : Prop extends k.SetUp where
  std : Path IBLP.D k.X

variable {X Y : Diagram} {k : Block} {v i j n a b c x y z : Nat}

namespace AtBlock

theorem first (h : Path IBLP.D X) (p : 0<(active X).pivot) :
    AtBlock ⟨X,0⟩ :=
  ⟨⟨bare_of (sound030.ofPath h) p,fun _ u l => (Nat.not_lt_of_ge u l).elim⟩,h⟩

variable (h : AtBlock k)
include h

theorem source (lo : k.P≤v) (hi : v≤k.X.length) : Source (k.row v) v := by
  have p := Nat.lt_of_lt_of_le h.pos lo
  exact ⟨h.rows _ p hi,((sound030.ofPath h.std).indexed _ p hi).window,(clean h.std _ p hi).1⟩

theorem complex (lo : k.P≤v) (hi : v<k.X.length) (q : 1<(k.row v).period) :
    k.InScan v (k.row v) := by
  let s := h.source lo (Nat.le_of_lt hi)
  exact ⟨h.toSetUp,lo,hi,rfl,s.sh,q,by have := s.kind.2;have:=s.sh.posCount;omega⟩

def out (k : Block) := expand k.X (k.m+1)

theorem reaches : Path k.X (out k) := by
  rw [out,←expand_op h.pos]
  exact Path.single _ _ ((sound030.ofPath h.std).always _)

theorem out_std : Path IBLP.D (out k) := h.std.trans h.reaches
theorem out_rows : Rows (out k) := (sound030.ofPath h.out_std).rows

theorem front_out (lo : k.P≤v) (hi : v≤k.X.length) : k.front v <+: out k := by
  have w : k.done (k.X.length-1)=k.front k.X.length := by
    rw [Block.done,Nat.sub_add_cancel h.ne]
  rw [out,←h.finish,w]
  exact h.prior lo hi

theorem front_rows (lo : k.P≤v) (hi : v≤k.X.length) : Rows (k.front v) :=
  rows_prefix (h.front_out lo hi) h.out_rows

theorem at_out (lo : k.P≤v) (hi : v<k.X.length) (l : j≤(k.pad v).length) :
    line (out k) (k.φ v+j)=native (k.φ v) (k.full v) (k.pad v) j := by
  rw [out,←h.finish,h.lookup lo l (by omega),h.point lo l]

theorem pos_φ (lo : k.P≤v) : 0<k.φ v := by have := h.frontLength lo;omega
theorem below (lo : k.P≤v) (hi : v<k.X.length) :
    k.φ v+(k.pad v).length ≤ (out k).length := by
  have u := (h.front_out (Nat.le_succ_of_le lo) hi).length_le
  have e := h.frontLength (Nat.le_succ_of_le lo)
  have s := h.step lo
  rw [←e] at s;omega

theorem full_nodup (lo : k.P≤v) (hi : v<k.X.length) :
    (k.full v).pts.Nodup := by
  have e := h.out_rows _ (Nat.lt_of_lt_of_le (h.pos_φ lo) (Nat.le_add_right _ _)) (h.below lo hi)
  rw [h.at_out lo hi (Nat.le_refl _)] at e
  exact nativeTopNodup (e.inc.imp (fun a => Nat.ne_of_lt a))

theorem full_row (lo : k.P≤v) (hi : v<k.X.length) :
    Shape (k.full v) (k.φ v) ∧ Kind (k.full v) := by
  have e := h.out_rows _ (Nat.lt_of_lt_of_le (h.pos_φ lo) (Nat.le_add_right _ _)) (h.below lo hi)
  rw [h.at_out lo hi (Nat.le_refl _)] at e
  have b := h.raisedShape lo
  have o := h.source lo (Nat.le_of_lt hi)
  have u := h.mapped lo hi
  have g : Source (k.basic v) (k.φ v) := by
    refine ⟨b,?_,?_⟩
    · intro z hz
      obtain ⟨x,m,_,rfl⟩ := h.toSetUp.source lo hi hz
      exact (u.star o.sh b (o.window _ m)).1
    · unfold Kind
      rw [u.per,u.count]
      exact o.kind
  exact g.prepared (X:=k.front v) (b:=(stage k.X (k.atRaw v)).book) (T:=k.pad v) e

theorem actual_family (lo : k.P≤v) (hi : v<k.X.length)
    (q : 1<(k.full v).period) : FamilyData (k.full v) (k.φ v) (k.pad v) := by
  obtain ⟨s,m⟩ := h.full_row lo hi
  have u : 2≤(k.full v).count := by have := s.posCount;have:=m.2;omega
  have z := h.frontLength lo
  apply familyShape s q u
  have f := h.front_rows lo (Nat.le_of_lt hi)
  rw [←z] at s
  exact inGap f s

theorem trivial_row (lo : k.P≤v) (hi : v<k.X.length) (l : (k.row v).count≤2) :
    (k.basic v).marks=[] ∧ k.full v=k.basic v := by
  have e := (h.source lo (Nat.le_of_lt hi)).nostar l
  have z : (k.basic v).marks=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    obtain ⟨b,t,_⟩ := h.toSetUp.source lo hi m
    rw [e] at t;contradiction
  refine ⟨z,?_⟩
  change markCompletion _ _ (k.basic v)=k.basic v
  rw [markCompletion,if_pos (by simp [z])]

theorem simple_hit (lo : k.P≤v) (hi : v<k.X.length) (q : (k.row v).period=1) :
    k.Hit v := by
  have e := (h.trivial_row lo hi ((h.source lo (Nat.le_of_lt hi)).kind.1 q)).2
  have m := h.mapped lo hi
  have s := (h.source lo (Nat.le_of_lt hi)).sh
  have z : k.pad v=[] := by rw [Block.padEq,e,gap,if_pos (.inl (m.per.trans q))]
  refine ⟨by intros;rw [if_pos q,z],?_,?_⟩
  · intro j l
    rw [h.point lo l,Block.side,z,e]
    rw [z,List.length_nil] at l
    rw [Nat.eq_zero_of_le_zero l,nativeEmpty];exact m.pivot s
  intro j l
  rw [h.point lo l,Block.side,z,e]
  rw [z,List.length_nil] at l
  rw [Nat.eq_zero_of_le_zero l,nativeEmpty];exact m.center s

theorem prior_of_hits (lo : k.P≤v) (hi : v<k.X.length) (e : k.Hits (v-1)) :
    k.PriorPivots (k.atRaw v) := by
  have a : 0<k.P := h.pos
  have f := e.pre h.toSetUp (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤v)] at f

theorem read_cell (lo : k.P≤v) (hi : v<k.X.length) (e : k.Hits (v-1))
    (w : Cell (k.row v) x y b) (kept : k.retains v b) :
    ∃ t, Strand (line k.X) x t b ∧ (line k.X t).center=y ∧
      1<(line k.X t).period ∧
      k.fill v b=(if k.P≤t then inner (k.front v) (k.φ x) (k.φ y) else []) := by
  have p := Nat.lt_of_lt_of_le h.pos lo
  have s := (h.source lo (Nat.le_of_lt hi)).sh
  have m : b∈(k.row v).pts := List.mem_of_mem_drop (w.right s)
  obtain ⟨z,mz,ke,rfl'⟩ := h.toSetUp.source lo hi kept
  have eq : z=b := by
    have a := h.dom lo (Nat.le_of_lt hi) (((h.source lo (Nat.le_of_lt hi)).window z mz).data s).1
    have f := h.dom lo (Nat.le_of_lt hi) m
    rcases Nat.lt_trichotomy z b with l|l|l
    · exact (Nat.ne_of_lt (h.toSetUp.strict a f l) rfl').elim
    · exact l
    exact (Nat.ne_of_gt (h.toSetUp.strict f a l) rfl').elim
  subst z
  obtain ⟨t,g,z,u⟩ := ((sound030.ofPath h.std).indexed _ p (Nat.le_of_lt hi)).exact b mz
  have r := (h.probe lo hi (h.prior_of_hits lo hi e) mz ke g).2
  change Strand _ ((k.row v).paired b) _ _ at g
  change _ = (k.row v).afterPaired b at z
  rw [w.paired s] at g
  rw [w.after s] at z
  refine ⟨t,g,z,u,?_⟩
  unfold Block.retains at kept
  rw [Block.fill,if_pos kept,r]
  split
  · rename_i l
    have f := Nat.lt_of_le_of_lt g.ends.2.1 (w.old s)
    have a := (e t l (by omega)).padded (k.front v) (h.prior l (Nat.le_of_lt f))
      (h.front_rows lo (Nat.le_of_lt hi))
    rw [if_neg (Nat.ne_of_gt u)] at a
    rw [a,g.ends.2.2,z]
  rfl

end AtBlock
end IBLP.Shift
