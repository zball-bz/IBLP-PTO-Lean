import YNext.Cover

/-! A copied cut uses a bridge whenever its old left endpoint is
moved. A copied target-chain endpoint can instead use the basic
relation at the old cut. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open OneY.PairPTO (Score Scores)
variable {F G : Score} {side : Bool}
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

theorem crossing_cut (v : Cover X F) (l : P≤ i) (b : i≤N)
    (m : 0<dim (line X i)) (d : L≤(line X i).pivot) (e : (line X i).pivot<P) :
    dim (line X i)<F P i := by
  obtain ⟨q,_,w⟩ := a.source_position l b m d e
  rcases l.eq_or_lt with h|t
  · rw [←h] at q ⊢
    exact a.base_diag v q
  have lt : i<N := by
    rcases b.eq_or_lt with p|p
    · subst i
      rw [activeLine] at e
      exact (Nat.lt_irrefl _ e).elim
    exact p
  have c : Site X N := ⟨Nat.zero_lt_of_lt a.room,le_rfl⟩
  have h := v.bridge (side:=false) (t:=K) (a.live l b) lt c (by
    rw [activeLine]
    exact ⟨m,q,le_rfl,w,t,a.allUnder l b⟩)
  rw [activeLine] at h
  exact h

theorem pay_pivot (v : Cover X F) (l : P ≤ i) (b : i≤N) :
    dim (line X i) < update X F (σ (line X i).pivot) (σ i) := by
  have g := a.live l b
  have h := a.row g
  by_cases d : (line X i).pivot<L
  · rw [a.score_fixed d l]
    exact v.cut g
  by_cases t : P≤(line X i).pivot
  · rw [a.score_shift t l]
    exact v.cut g
  have p := Nat.lt_of_not_ge t
  have l0 := Nat.le_of_not_gt d
  by_cases z : 0<dim (line X i)
  · obtain ⟨q,_,w⟩ := a.source_position l b z l0 p
    rw [w,a.maps q.le]
    exact a.score_cross v l le_rfl q (a.crossing_cut v l b z l0 p)
  have e : i=P := by
    rcases l.eq_or_lt with y|m
    · exact y.symm
    have j : Qedge X (line X i).pivot i := ⟨h.sh.pivotLt,b,(h.flat (by omega)).2⟩
    exact (p.not_ge ((a.allUnder l b).pop j m).le).elim
  have y : 0<K := by
    by_contra! n
    have := (a.top.flat (by omega)).1
    omega
  have t0 := h.flat (by omega)
  have pos : (line X i).pivot=(C).atN (K-1) := by rw [←t0.2,e,a.top.fwd y]
  rw [pos,a.maps (Nat.sub_le _ _),e]
  exact a.score_cross v le_rfl (by rw [e] at z;omega) (by omega)
    (a.base_diag v (by rw [e] at z;omega))

theorem moved_end (v : Cover X F) (l : P≤ i) (b : i≤N)
    (r : t<dim (line X i)) (d : L ≤ (line X i).dst t) (e : (line X i).dst t<P) :
    ∃ j, t≤j ∧ j<K ∧ (line X i).dst t=(C).atN j ∧ t<F P i := by
  have g := a.live l b
  have h := a.row g
  have q := a.dom l b (h.right r.le)
  obtain ⟨j,jk,w⟩ := (a.cases_low q e).resolve_left (Nat.not_lt.mpr d)
  have s := (a.moved_position (d:=true) l b r.le w.symm jk).1
  refine ⟨j,s,jk,w.symm,?_⟩
  rcases l.eq_or_lt with m|m
  · rw [←m];exact a.base_diag v (s.trans_lt jk)
  have k := (h.back.between (Nat.zero_le _) r.le).le.trans e.le
  obtain ⟨u,y,p⟩ := h.back.index (by rw [h.tip];exact a.allUnder l b) k
  have t0 : t<u := by
    by_contra! f
    have := (h.back.between f r.le).le
    omega
  have u0 : u<dim (line X i) := by
    rcases y.eq_or_lt with y|y
    · rw [y,h.tip] at p;omega
    exact y
  rw [←p]
  exact t0.trans (v.ends g u0)

theorem pay_target (v : Cover X F) (l : P ≤ i) (b : i≤N)
    (r : t<dim (line X i)) :
    t < update X F (σ ((line X i).dst t)) (σ i) := by
  by_cases d : (line X i).dst t<L
  · rw [a.score_fixed d l]
    exact v.ends (a.live l b) r
  by_cases f : P≤(line X i).dst t
  · rw [a.score_shift f l]
    exact v.ends (a.live l b) r
  obtain ⟨j,s,q,w,u⟩ := a.moved_end v l b r (Nat.le_of_not_gt d) (Nat.lt_of_not_ge f)
  rw [w,a.maps q.le]
  exact a.score_cross v l s q u

theorem cut_next (v : Cover X F) (g : Site W i) :
    dim (line W i) < update X F (line W i).pivot i := by
  rcases a.old_or_new g with ⟨s,t⟩|⟨m,l,b,rfl⟩
  · rw [a.kept s.1 t,update,Score.copy_internal t]
    exact v.cut s
  rw [dim_map (a.face l b),(a.face l b).pivot (a.row (a.live l b)).sh]
  exact a.pay_pivot v l b

theorem ends_next (v : Cover X F) (g : Site W i) (h : t<dim (line W i)) :
    t < update X F ((line W i).dst t) i := by
  rcases a.old_or_new g with ⟨s,t⟩|⟨m,l,b,rfl⟩
  · rw [a.kept s.1 t] at h ⊢
    rw [update,Score.copy_internal t]
    exact v.ends s h
  rw [dim_map (a.face l b)] at h
  rw [dst_map (a.face l b) (a.row (a.live l b)).sh h.le]
  exact a.pay_target v l b h

#print axioms cut_next
#print axioms ends_next
end Cut
end YNext
