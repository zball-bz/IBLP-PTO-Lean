import YNext.Protections

/-! If a copied stage was a head hit, its old head was outside the
moving interval. Terminal visits cannot be followed by a return to
a sibling. This is essential for a two-point controller. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

namespace Cut
local notation "C" => active X
local notation "P" => Line.pivot (active X)
local notation "L" => Line.minPt (active X)
local notation "N" => X.length
local notation "K" => dim (active X)
local notation "W" => IBLP.copy X
local notation "σ" => shiftPt X
variable (a : Cut X)
include a

theorem prefix_head (g : Site X i) (e : i<N) (z : 2≤dim (line X i))
    (l : P ≤ j) (b : j≤N) (branch : Under W i (σ j))
    (h : Used (line W (σ j)) (headPt (line X i))) :
    i<P ∧ Used (line X j) (headPt (line X i)) := by
  have r := a.row g
  have hi := r.head_lt (by omega)
  obtain ⟨x,u,s,t⟩ := a.old_origin l b h (hi.trans e)
  have dom := a.dom l b ((a.row (a.live l b)).member u)
  rcases a.cases_low dom s with q|⟨k,lo,w⟩
  · rw [a.past q] at t
    rw [t] at q u
    refine ⟨?_,u⟩
    by_contra! y
    rcases Nat.eq_zero_or_pos K with zero|pos
    · exact (Nat.not_lt.mpr y) ((a.boundary_zero e zero).mp (a.seam_at branch l b e.le)).1
    have t := r.tip
    obtain ⟨k,f,o,v⟩ := a.reaches r.back (i:=i) (by rw [t];exact .refl) y g.2 q
      (by rw [t];exact a.ctrl.minimum.trans y)
    exact a.block pos y g.2 (.inr ⟨k,f,o,v⟩)
  subst x
  rw [a.maps lo.le] at t
  cases k with
  | zero => exact (a.block (Nat.zero_lt_of_lt lo) l b u).elim
  | succ k =>
    have branch' := a.bounds branch l b e
    have v : (C).dst 0 ≤ i :=
      (a.top.back.strict (i:=0) (Nat.zero_lt_succ k) lo.le).le.trans (t.le.trans hi.le)
    obtain ⟨m,f,w⟩ := a.top.back.index (by rw [a.top.tip];exact branch') v
    have l : k+1<m := by
      by_contra! q
      have := (a.top.back.between q lo.le).le
      omega
    have dh := a.back_eq (i:=N) (t:=m) ⟨Nat.zero_lt_of_lt a.room,le_rfl⟩ (by omega)
      (by rw [activeLine];exact f) (Nat.zero_le m)
    rw [activeLine,w] at dh
    have r' : (C).dst (k+1) = (C).dst 0 := t.trans dh
    exact (a.top.back.strict (Nat.zero_lt_succ _) lo.le).ne r'.symm |>.elim

theorem terminal_jump (z : K=0) (w : Under X i N) (q : Visit X i j) (b : j<N) :
    j<P := by
  have p : Qedge X P N :=
    ⟨a.room,le_rfl,by rw [activeLine,(a.top.flat z).2]⟩
  have r := (q.2.2.2 _ b.le le_rfl w).pop p b
  rcases r.le.eq_or_lt with e|e
  · subst j
    have openP := a.lastLow (by omega) (by rw [(a.top.flat z).2];exact a.pos)
      (by rw [(a.top.flat z).2];exact q.1)
    rw [(a.top.flat z).2,OpenTop,q.2.1] at openP
    omega
  exact e

theorem old_visit (g : Site X i) (e : i<N) (p : 2≤dim (line X i))
    (s : Site X j) (h : j<N) (v : Under W i j)
    (q : Used (line X j) (headPt (line X i))) : Visit W i j := by
  have k := a.visit g p s.2 (a.early_path v h) q
  unfold Visit
  rw [a.kept g.1 e,a.kept s.1 h]
  refine ⟨k.1,k.2.1,k.2.2.1,?_⟩
  intro t l b f
  have t0 : 0<t := s.1.trans_le l
  rcases a.old_or_new (show Site W t from ⟨t0,b⟩) with ⟨c,z⟩|⟨u,d,z,rfl⟩
  · exact a.kept_path (k.2.2.2 t l c.2 (a.early_path f z)) z
  have upper := a.bounds f d z e
  have r := k.2.2.2 _ h.le le_rfl upper
  refine Under.trans ?_ (a.tail_under d z)
  rcases Nat.eq_zero_or_pos K with y|y
  · have jj := a.terminal_jump y upper k h
    exact (a.boundary_zero h y).mpr ⟨jj,r.left a.top.root jj.le⟩
  exact (a.boundary h y).mpr r

theorem new_visit (g : Site X i) (e : i<N) (p : 2≤dim (line X i))
    (l : P ≤ j) (b : j≤N) (branch : Under W i (σ j))
    (h : Used (line W (σ j)) (headPt (line X i))) : Visit W i (σ j) := by
  obtain ⟨f,m⟩ := a.prefix_head g e p l b branch h
  have r := a.visit g p b ((a.old_below branch l b f).trans (a.allUnder l b)) m
  have q := a.face l b
  unfold Visit
  rw [a.kept g.1 e,dim_map q,q.per,head_map q (a.row (a.live l b)).sh,r.2.2.1]
  refine ⟨r.1,r.2.1,?_,?_⟩
  · obtain ⟨x,k,s,t⟩ := a.old_origin l b h ((a.row g).head_lt (by omega) |>.trans e)
    have xx := a.dom l b ((a.row (a.live l b)).member k)
    rcases a.cases_low xx s with h'|⟨u,lo,w⟩
    · rw [←t,a.past h',a.past h']
    rw [←w,a.maps lo.le] at t
    have lt := (a.top.back.between (Nat.zero_le _) lo.le).le
    have v := (a.row g).head_lt (by omega)
    have b : P≤(C).dst 0 := a.top.lowHead
    omega
  intro t u d k
  have v := (a.shifted l b).1
  rcases a.old_or_new (show Site W t from ⟨v.trans_le u,d⟩) with ⟨_,z⟩|⟨x,l',b',rfl⟩
  · exact (z.not_ge ((a.in_block l b).1.trans u)).elim
  have m := a.old_below k l' b' f
  rw [a.strip l,a.strip l'] at u
  exact a.upwards (r.2.2.2 _ (by omega) b' (m.trans (a.allUnder l' b'))) l

theorem tail_visit (l : P≤ i) (b : i≤N) (p : 2≤dim (line X i))
    (d : j≤(W).length) (branch : Under W (σ i) j)
    (h : Used (line W j) (headPt (line W (σ i)))) : Visit W (σ i) j := by
  have r := a.row (a.live l b)
  have f := (a.in_block l b).1.trans branch.le
  have jp : Site W j := ⟨(Nat.zero_lt_of_lt a.room).trans_le f,d⟩
  obtain ⟨y,u,z,rfl⟩ := (a.old_or_new jp).resolve_left (fun t => t.2.not_ge f)
  have s := a.row (a.live u z)
  rw [head_map (a.face l b) r.sh] at h
  obtain ⟨x,m,t⟩ := used_map (a.face u z) s.sh h
  have old := a.send_eq (a.dom u z (s.member m)) (a.dom l b (r.right (Nat.zero_le _))) t
  rw [old] at m
  have k := a.visit (a.live l b) p z (a.back_inside branch l u z) m
  unfold Visit
  rw [dim_map (a.face u z),(a.face u z).per,head_map (a.face u z) s.sh,
    head_map (a.face l b) r.sh,k.2.2.1]
  refine ⟨k.1,k.2.1,rfl,?_⟩
  intro t v q h'
  have g := (a.in_block u z).1.trans v
  have st : Site W t := ⟨(Nat.zero_lt_of_lt a.room).trans_le g,q⟩
  obtain ⟨m,c,e,rfl⟩ := (a.old_or_new st).resolve_left (fun t => t.2.not_ge g)
  rw [a.strip u,a.strip c] at v
  exact a.upwards (k.2.2.2 _ (by omega) e (a.back_inside h' l c e)) u

theorem visits (g : Site W i) (p : 2≤dim (line W i)) (h : j≤(W).length)
    (q : Under W i j) (w : Used (line W j) (headPt (line W i))) : Visit W i j := by
  rcases a.old_or_new g with ⟨l,b⟩|⟨m,l,b,rfl⟩
  · rw [a.kept l.1 b] at p w
    rcases a.old_or_new (show Site W j from ⟨l.1.trans_le q.le,h⟩) with ⟨s,e⟩|⟨t,u,v,rfl⟩
    · rw [a.kept s.1 e] at w
      exact a.old_visit l b p s e q w
    exact a.new_visit l b p u v q w
  rw [dim_map (a.face l b)] at p
  exact a.tail_visit l b p h q w

#print axioms visits
end Cut
end YNext
