import YNext.Heads

/-! Prefix protection at the second target point. The delicate
case occurs when a zero-interface copy moves the old high cut past
a row which might already have touched its head. -/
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

theorem zero_prior (z : K=0) (l : P≤ i) (b : i≤N) (q : 2≤dim (line X i))
    (t : (line X i).dst 1≤j) (e : j<N) (d : (line X i).dst 1<P) :
    ¬Used (line X j) (headPt (line X i)) := by
  obtain ⟨m,w,h,u,v⟩ := a.dst_cross l b q d
  have s := a.live l b
  have g := a.live le_rfl a.room.le
  have high : 2≤dim (line X P) := by omega
  have k := a.back_eq s (t:=m) (by omega) h (show 1≤m by omega)
  have f := a.back_eq s (t:=m) (by omega) h (Nat.zero_le _)
  rw [u] at k f
  rw [headPt,←f]
  by_cases early : j<P
  · exact a.earlier g high (k.le.trans t) early
  intro hit
  have r := a.allUnder (Nat.le_of_not_gt early) e.le
  have a' := a.visit g high e.le r hit
  exact early (a.terminal_jump z a.top.root a' e)

theorem crossing_prior (l : P≤ i) (b : i≤N) (q : 2≤dim (line X i))
    (t : σ ((line X i).dst 1)≤j) (e : j<N) :
    ¬Used (line W j) (σ (headPt (line X i))) := by
  have s := a.row (a.live l b)
  have e' := a.before_seam (a.dom l b (s.right (by omega : 1≤dim (line X i)))) (t.trans_lt e)
  rcases Nat.eq_zero_or_pos K with z|p
  · have lo : (line X i).dst 1<L := by rw [(a.top.flat z).1];exact e'
    rw [a.past lo] at t
    have jt := (s.atPos (by decide : 0<1) (by omega)).1.trans_le t
    have hg : headPt (line X i)<L :=
      (s.back.strict (by decide : 0<1) (by omega)).trans lo
    rw [a.past hg,a.kept jt e]
    exact a.zero_prior z l b q t e e'
  obtain ⟨h,_,_,f⟩ := a.high_cross l b p q e'
  rw [f _ (by omega),a.maps (by omega)] at t
  have jt := (a.top.atPos (by decide : 0<1) (by omega)).1.trans_le t
  rw [headPt,f _ (by omega),a.maps (by omega),a.kept jt e]
  exact a.prior h t e

theorem prior_next (g : Site W i) (h : 2 ≤ dim (line W i))
    (d : (line W i).dst 1 ≤ j) (v : j< i) : ¬Used (line W j) (headPt (line W i)) := by
  rcases a.old_or_new g with ⟨l,b⟩|⟨m,l,b,rfl⟩
  · rw [a.kept l.1 b] at h d ⊢
    have p := ((a.row l).atPos (by decide : 0<1) (by omega)).1
    rw [a.kept (p.trans_le d) (v.trans b)]
    exact a.earlier l h d v
  have u := a.face l b
  have t := a.row (a.live l b)
  rw [dim_map u] at h
  rw [dst_map u t.sh (show 1 ≤ dim (line X m) by omega)] at d
  rw [head_map u t.sh]
  by_cases z : j<N
  · exact a.crossing_prior l b h d z
  have lo : Site W j := ⟨by have := a.room;omega,v.le.trans g.2⟩
  obtain ⟨x,px,xn,rfl⟩ := (a.old_or_new lo).resolve_left (fun r => z r.2)
  have e : (line X m).dst 1 ≤ x := by
    by_contra! p
    exact d.not_gt (a.order (fun _ f => (f.not_ge px).elim) (a.dom l b (t.right (by omega))) p)
  intro y
  have gg := (a.row (a.live px xn)).sh
  obtain ⟨c,hc,ec⟩ := used_map (a.face px xn) gg y
  have ex := a.send_eq (a.dom px xn ((a.row (a.live px xn)).member hc))
    (a.dom l b (t.right (Nat.zero_le _))) ec
  rw [ex] at hc
  rw [a.strip px,a.strip l] at v
  exact a.earlier (a.live l b) h e (by omega) hc

#print axioms zero_prior
#print axioms prior_next
end Cut
end YNext
