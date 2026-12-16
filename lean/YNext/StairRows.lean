import YNext.StairTree

/-! Each stair row has all claimed parent edges on both sides. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

namespace Stair
open WF030 Tiles Tiles.Mode

variable {q : ℕ}
theorem Track_points {f g : ℕ → ℕ} (a : Track X f m) (d : n≤m) (u : ∀ j, j≤n → g j=f j) :
    Track X g n := by
  constructor
  intro i l
  rw [u _ l.le,u _ l]
  exact a.edge _ (l.trans_le d)

theorem complete_row (s : Shape r n) (k : Kind r) (a : Track X r.atN r.count)
    (b : Track X r.dst (dim r)) (e : Under X r.center n) : Straight X r n := by
  refine ⟨s,k,a,b,?_⟩
  intro x p
  rw [←Line.indexValue p]
  let j := r.pts.idxOf x
  change Under X (r.atN j) n
  by_cases h : j≤r.count
  · exact (a.between h le_rfl).trans e
  have w : r.period≤j := by
    have := s.kind
    rcases this with l|l|l <;> omega
  have v : j<r.pts.length := List.idxOf_lt_length_of_mem p
  have u : j-r.period≤dim r := by unfold dim;have := s.sum;omega
  have l := b.between u le_rfl
  rw [show r.dst (dim r)=n from s.dstEnd,Line.dst,Nat.add_sub_of_le w] at l
  exact l

theorem straight_begin (n : ℕ) : Straight (layer n) (line (layer n) 1) 1 ∧
    Straight (layer n) (line (layer n) 2) 2 := by
  have g := sound030.ofPath (path n)
  have sh := g.rows _ (Nat.zero_lt_succ 0) (first_edge n).bound
  have th := g.rows _ (Nat.zero_lt_succ 1) (second_edge n).bound
  have u := (clean (path n) _ (Nat.zero_lt_succ 0) (first_edge n).bound).1
  have v := (clean (path n) _ (Nat.zero_lt_succ 1) (second_edge n).bound).1
  rw [(first_two n).1] at sh u ⊢
  rw [(first_two n).2] at th v ⊢
  constructor
  · apply complete_row sh u _ _ .refl
    · constructor
      intro i h
      change i<1 at h
      rw [show i=0 by omega]
      exact first_edge n
    constructor
    intro i h
    exact (Nat.not_lt_zero _ h).elim
  apply complete_row th v _ _ .refl
  · constructor
    intro i h
    change i<2 at h
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact first_edge n
    exact second_edge n
  constructor
  intro i h
  change i<1 at h
  rw [show i=0 by omega];exact second_edge n

theorem straight_at (h : k≤n) (l : t≤k) :
    Straight (layer n) (line (layer n) (addr k t)) (addr k t) := by
  have q := live h l
  have sh := (sound030.ofPath (path n)).rows _ q.1 q.2
  have z := profile h l
  apply complete_row sh (clean (path n) _ q.1 q.2).1
  · rw [z.count]
    exact Track_points (axis n) (by omega) z.front
  · rw [dim,z.count,show t+2-1=t+1 by omega]
    exact Track_points (track h) (by omega) z.back
  rw [Line.center,z.count,z.front _ le_rfl]
  exact ((axis n).between (by omega : t+2 ≤ k+2) (by omega)).trans (below h l)

theorem straight (g : Site (layer n) i) : Straight (layer n) (line (layer n) i) i := by
  rcases find g with rfl|rfl|⟨k,t,a,b,rfl⟩
  · exact (straight_begin n).1
  · exact (straight_begin n).2
  exact straight_at a b

theorem zero (g : Site (layer n) i) : (line (layer n) i).minPt=0 := by
  rcases find g with rfl|rfl|⟨k,t,a,b,rfl⟩
  · rw [(first_two n).1];rfl
  · rw [(first_two n).2];rfl
  exact (profile a b).front 0 (Nat.zero_le _)

theorem dim_at (h : k≤n) (l : t≤k) :
    dim (line (layer n) (addr k t))=t+1 := by
  rw [dim,(profile h l).count,show t+2-1=t+1 by omega]

theorem no_high_axis (p : 0< i) (g : i≤n+3) :
    dim (line (layer n) (spine i))≤1 := by
  match i with
  | 0 => omega
  | 1 =>
    rw [show spine 1=1 by rfl,(first_two n).1]
    exact Nat.zero_le _
  | 2 =>
    rw [show spine 2=2 by rfl,(first_two n).2]
    exact le_rfl
  | k+3 =>
    exact (dim_at (n:=n) (k:=k) (by omega) (Nat.zero_le _)).le

theorem cut_low (g : Site (layer n) i) :
    (line (layer n) i).pivot=spine (dim (line (layer n) i)) ∧ dim (line (layer n) i)≤n+1 := by
  rcases find g with rfl|rfl|⟨k,t,a,b,rfl⟩
  · rw [(first_two n).1]
    exact ⟨rfl,Nat.zero_le _⟩
  · rw [(first_two n).2]
    exact ⟨rfl,Nat.succ_pos _⟩
  rw [dim_at a b]
  refine ⟨?_,by omega⟩
  change (line _ _).atN (dim (line (layer n) (addr k t)))=_
  rw [dim_at a b]
  exact (profile a b).front _ (by omega)

theorem head_not_used (a : k≤n) (b : t<k) :
    ¬ Used (line (layer n) (addr k t)) (spine (k+2)) := by
  have q := profile a b.le
  have z : headPt (line (layer n) (addr k t))=spine (k+2) := q.back 0 (Nat.zero_le _)
  rw [←z]
  exact (straight_at a b.le).head_free (by
    rw [OpenTop,dim_at a b.le,q.period,if_neg b.ne])

#print axioms straight
#print axioms cut_low
#print axioms head_not_used
end Stair
end YNext
