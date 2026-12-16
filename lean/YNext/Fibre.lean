import YNext.Paths

/-! The actual copied part of a block is the disjoint union of its
row families. Cutting at any family member commutes with the scan,
also when more complete blocks are appended. -/
namespace YNext
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y Z : Diagram} {r : Line} {x y z i j v n m a b u c : ℕ} {k : Block}

namespace Exact
variable (h : AtBlock k)
include h

theorem more_blocks (b : k.m<n) : out k <+: expand k.X n := h.ready.more h.ctrl b

theorem after_end : k.φ k.X.length=(out k).length+1 := by
  have a := h.frontLength h.room.le
  have e := h.finish
  rw [Block.done,Nat.sub_add_cancel h.ne] at e
  rw [e] at a
  exact a.symm

theorem take_front (l : k.P≤v) (u : v≤k.X.length) :
    (out k).take (k.φ v-1)=k.front v := by
  rw [←h.frontLength l,Nat.add_sub_cancel]
  exact (List.prefix_iff_eq_take.mp (h.front_out l u)).symm

theorem take_done (l : k.P≤v) (u : v<k.X.length) :
    (out k).take (k.φ v+(k.pad v).length)=k.done v := by
  have e := take_front h (Nat.le_succ_of_le l) u
  rwa [h.step l,Nat.add_sub_cancel] at e

theorem take_at (l : k.P≤v) (u : v<k.X.length) (b : j≤(k.pad v).length) :
    (out k).take (k.φ v+j)=k.front v++(k.group v).take (j+1) := by
  have e := h.frontLength l
  have z := congrArg (List.take (k.φ v+j)) (take_done h l u)
  rw [List.take_take,min_eq_left (by omega),h.split l,List.take_append,
    List.take_of_length_le (l:=k.front v) (by omega),show k.φ v+j-(k.front v).length=j+1 by omega] at z
  exact z

theorem take_future (l : k.P≤v) (u : v<k.X.length) (b : j≤(k.pad v).length) (n0 : k.m<n) :
    (expand k.X n).take (k.φ v+j)=k.front v++(k.group v).take (j+1) := by
  have e := congrArg (List.take (k.φ v+j)) (List.prefix_iff_eq_take.mp (more_blocks h n0))
  have w := h.below l u
  rw [List.take_take,min_eq_left (by omega)] at e
  rw [←e,take_at h l u b]

theorem line_future (l : k.P≤v) (u : v<k.X.length) (b : j≤(k.pad v).length) (n0 : k.m<n) :
    line (expand k.X n) (k.φ v+j)=IBLP.native (k.φ v) (k.full v) (k.pad v) j := by
  have e := h.pos_φ l
  have w := h.below l u
  rw [lineInitial (more_blocks h n0) (by omega) (by omega),h.at_out l u b]

theorem members (l : k.P≤v) (u : v<k.X.length) :
    Track (out k) (fun i => k.φ v+i) (k.pad v).length := by
  refine ⟨?_⟩
  intro i b
  have d : 1<(k.row v).period := by
    rcases Nat.eq_or_lt_of_le (h.source l u.le).sh.pos with q|q
    · rw [h.pad_eq l u,if_pos q.symm,List.length_nil] at b;omega
    exact q
  have e := h.below l u
  exact ⟨by omega,by omega,h.inside_parent (h.complex l u d) b⟩

theorem next_site (l : k.P≤v) : k.φ (v+1)=k.φ v+(k.pad v).length+1 := h.step l

theorem blocks_ordered (l : k.P≤x) (lt : x<y) (b : j≤(k.pad x).length) :
    k.φ x+j<k.φ y := by
  have w : k.φ (x+1)≤k.φ y := by
    rcases (show x+1≤y from lt).eq_or_lt with eq|eq
    · rw [eq]
    exact (h.toSetUp.strict (fun _ t => ((l.trans (Nat.le_succ _)).not_gt t).elim)
      (fun _ t => ((l.trans lt.le).not_gt t).elim) eq).le
  rw [h.step l] at w;omega

theorem cover_aux (l : k.P≤n) (a : k.φ k.P≤x) (u : x<k.φ n) :
    ∃ v, k.P≤v ∧ v<n ∧ ∃ j, j≤(k.pad v).length ∧ x=k.φ v+j := by
  induction l with
  | refl => omega
  | @step n q ih =>
    rcases lt_or_ge x (k.φ n) with e|e
    · obtain ⟨v,l,z,g⟩ := ih e
      exact ⟨v,l,by omega,g⟩
    rw [h.step q] at u
    exact ⟨n,q,Nat.lt_succ_self _,x-k.φ n,by omega,by omega⟩

theorem locate (a : k.Q.length<x) (b : x≤(out k).length) :
    ∃! p : ℕ×ℕ, k.P≤p.1 ∧ p.1<k.X.length ∧ p.2≤(k.pad p.1).length ∧ x=k.φ p.1+p.2 := by
  obtain ⟨v,l,u,j,c,e⟩ := cover_aux (x:=x) h h.room.le (by rw [h.main_φ];exact a)
    (by rw [after_end h];exact Nat.lt_succ_of_le b)
  refine ⟨(v,j),⟨l,u,c,e⟩,?_⟩
  rintro ⟨w,d⟩ ⟨m,_,z,f⟩
  change x=k.φ w+d at f
  change d≤(k.pad w).length at z
  rcases lt_trichotomy v w with lt|rfl|lt
  · have := blocks_ordered h l lt c;omega
  · exact Prod.ext rfl (by dsimp;omega)
  have : k.φ w+d<k.φ v := blocks_ordered h m lt z
  omega

theorem base_family (l : k.P≤v) (u : v<k.X.length) (b : j≤(k.pad v).length) :
    let r := line (out k) (k.φ v+j)
    r.pivot=k.side v j ∧ r.center=k.side v (j+1) := by
  have t := h.hits u v l le_rfl
  have e : line (out k) (k.φ v+j)=k.atNew (k.φ v+j) :=
    (h.at_out l u b).trans (h.point l b).symm
  dsimp only
  rw [e];exact ⟨t.piv _ b,t.cen _ b⟩

#print axioms take_future
#print axioms members
#print axioms locate
#print axioms base_family
end Exact
end YNext
