import YNext.Location

/-! Two forms of the leading barrier at an arbitrary seam. -/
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

theorem before_seam {x : ℕ} (_h : CanSend C x) (e : σ x < N) : x<P := by
  by_contra! l
  rw [a.strip l] at e
  have := a.room
  omega

theorem old_origin (l : P ≤ i) (b : i≤N) (h : Used (line W (σ i)) x) (s : x<N) :
    ∃ z, Used (line X i) z ∧ z<P ∧ σ z=x := by
  obtain ⟨z,t,rfl⟩ := used_map (a.face l b) (a.row (a.live l b)).sh h
  exact ⟨z,t,a.before_seam (a.dom l b ((a.row (a.live l b)).member t)) s,rfl⟩

theorem kept_wall (g : Site X i) (e : i<N) (p : 0<dim (line X i))
    (l : P ≤ j) (b : j≤N) (branch : Under W (line X i).pivot (σ j)) :
    ¬ Used (line W (σ j)) (line X i).minPt := by
  intro h
  have r := a.row g
  have pt := r.sh.pivotLt.trans e
  have hi := r.sh.minimum.trans_lt pt
  obtain ⟨x,u,s,t⟩ := a.old_origin l b h hi
  have d := a.dom l b ((a.row (a.live l b)).member u)
  rcases a.cases_low d s with q|⟨k,lo,w⟩
  · rw [a.past q] at t
    rw [t] at q u
    have f : (line X i).pivot<P := by
      by_contra! y
      have m := a.ctrl.minimum.trans y
      obtain ⟨k,f,o,v⟩ := a.reaches r.frontTrack r.root (y.trans r.sh.pivotLt.le) g.2 q m
      rcases Nat.eq_zero_or_pos K with zero|pos
      · exact (Nat.not_lt.mpr y) ((a.boundary_zero pt zero).mp (a.seam_at branch l b pt.le)).1
      exact a.block pos (y.trans r.sh.pivotLt.le) g.2 (.inl ⟨k,f,o.trans (by rw [r.count];omega),v⟩)
    exact a.wall g p b ((a.old_below branch l b f).trans (a.allUnder l b)) u
  subst x
  cases k with
  | zero => exact a.block (Nat.zero_lt_of_lt lo) l b u
  | succ k =>
    rw [a.maps lo.le] at t
    exact a.wallTop g p (a.bounds branch l b pt) (.inr ⟨_,by omega,lo.le,t⟩)

theorem moving_wall (l : P ≤ i) (b : i≤N) (p : 0<dim (line X i))
    (e : (line X i).pivot<P) (q : L≤(line X i).pivot)
    (h : j<N) (branch : Under W (σ (line X i).pivot) j) :
    ¬ Used (line W j) (σ (line X i).minPt) := by
  obtain ⟨d,u,w⟩ := a.source_position l b p q e
  rw [w,a.maps d.le] at branch
  have t := (a.top.back.between p d.le).le.trans branch.le
  have v := a.top.atPos (by decide : 0<1) (by omega)
  rw [u,show σ L=(C).dst 0 from a.maps (Nat.zero_le _),a.kept (v.1.trans_le t) h]
  exact a.prior (by omega) t h

theorem copied_wall (l : P ≤ i) (b : i≤N) (p : 0<dim (line X i)) (u : j≤(W).length)
    (branch : Under W (σ (line X i).pivot) j) :
    ¬ Used (line W j) (σ (line X i).minPt) := by
  have g := a.live l b
  have r := a.row g
  have d := a.dom l b r.sh.minMem
  have pi := a.dom l b (r.left (by rw [r.count];unfold dim;omega : (line X i).count-1 ≤ _))
  have hj : Site W j := by
    have q := (a.straight l b).pin (by rw [dim_map (a.face l b)];exact p)
    rw [(a.face l b).pivot r.sh] at q
    exact ⟨q.1.trans_le branch.le,u⟩
  rcases a.old_or_new hj with ⟨s,h⟩|⟨y,t,z,rfl⟩
  · have f := a.before_seam pi (branch.le.trans_lt h)
    by_cases w : (line X i).pivot<L
    · rw [a.past w] at branch
      rw [a.past (r.sh.minimum.trans_lt w),a.kept s.1 h]
      exact a.wall g p h.le (a.early_path branch h)
    exact a.moving_wall l b p f (Nat.le_of_not_gt w) h branch
  intro m
  have v := a.row (a.live t z)
  obtain ⟨x,n,e⟩ := used_map (a.face t z) v.sh m
  obtain rfl := a.send_eq (a.dom t z (v.member n)) d e
  by_cases low : (line X i).pivot<P
  · by_cases low' : (line X i).pivot<L
    · rw [a.past low'] at branch
      exact a.wall g p z ((a.old_below branch t z low).trans (a.allUnder t z)) n
    obtain ⟨q,w,_⟩ := a.source_position l b p (Nat.le_of_not_gt low') low
    rw [w] at n
    exact a.block (by omega) t z n
  exact a.wall g p z (a.back_inside branch (Nat.le_of_not_gt low) t z) n

theorem wall_next (g : Site W i) (p : 0<dim (line W i)) (h : j≤(W).length)
    (q : Under W (line W i).pivot j) : ¬Used (line W j) (line W i).minPt := by
  rcases a.old_or_new g with ⟨l,b⟩|⟨m,l,b,rfl⟩
  · rw [a.kept l.1 b] at p q ⊢
    have s : Site W j := ⟨((a.row l).pin p).1.trans_le q.le,h⟩
    rcases a.old_or_new s with ⟨k,r⟩|⟨m,t,z,rfl⟩
    · rw [a.kept k.1 r]
      exact a.wall l p k.2 (a.early_path q r)
    exact a.kept_wall l b p t z q
  have o := (a.row (a.live l b)).sh
  rw [dim_map (a.face l b)] at p
  rw [(a.face l b).pivot o] at q
  rw [min_map (a.face l b) o]
  exact a.copied_wall l b p h q

#print axioms wall_next
end Cut
end YNext
