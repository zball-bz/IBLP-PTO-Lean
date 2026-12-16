import YNext.Carried

/-! A chosen vertical face and its entire native family are lifted
using paired lower intervals. This works both inside a copy and at
the first copied column. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}

open OneY OneY.RootGeometry OneY.PairPTO.Native
variable {M N : Mountains} {F G J : Grid} {d : ℕ}

namespace Deal
variable {p : Deal}
namespace Pass
variable (s : Pass p X F G b)
local notation "K" => Block.mk X b
local notation "W" => expand X (b+1)
local notation "V" => expand X b
local notation "N₀" => p.edge b
local notation "L" => p.edge (b+1)
local notation "E" => p.new (b+1)
local notation "T₁" => p.moved (b+1)
local notation "Z" => grid p X b F G
local notation "P₀" => p.point (p.srcShape p.src)
local notation "P₁" => p.point (p.dstShape (p.edge b))
include s


theorem projected (a : p.src≤j) (u : j≤p.last) (v : l≤p.depth)
    (e : Par p.old l t j i) (x0 : x≤B (t+1))
    (fit : pt (p.srcShape j) l x≤p.limit j) :
    Aligned K (T₁ i)
      (F j ∘ crossing (p.srcShape i) (p.srcShape j) l)
      (Z (E j) ∘ crossing (p.after (b+1) i) (p.after (b+1) j) l)
      (pt (p.srcShape i) l x) := by
  have h := p.paired u v e (b+1)
  have g := Nat.lt_succ_of_le u
  have x1 : x≤B (p.srcShape i l) :=
    x0.trans (B_le (e.lo.trans_lt (p.good.size v (e.lt.trans g))))
  have y1 : x≤B (p.srcShape j l) :=
    x0.trans (B_le (e.hi.trans (p.good.size v g)))
  have same : p.add (b+1) i l=p.add (b+1) j l ∨ x+1<B (p.cut l) := by
    rcases le_or_gt (p.floor l) t with r|r
    · exact .inl (p.copy_level e r _)
    right;unfold cut B at *;omega
  rcases a.eq_or_lt with c|c
  · have z := e.lt.trans_eq c.symm
    intro t' k' m q
    obtain ⟨w,_⟩ := h.through x1 y1 same k' q
    have y' := (crossing (p.srcShape i) (p.srcShape j) l).mon k'
    rw [h.old.after] at y'
    rw [Function.comp_apply,moved,w,Function.comp_apply]
    rw [Warp.inc,p.stay_early z,p.stay_early z] at q
    rw [show m=0 by omega,Nat.add_zero,Nat.add_zero]
    exact s.mark (y'.trans fit)
  apply h.through_target x1 y1 same
  rw [fresh c]
  exact aligned_restore

theorem lifted (a : p.src≤j) (u : j≤p.last) (v : l≤p.depth)
    (e : Par p.old l t j i) (c : j=p.src → ¬p.prior l t) (y : j=p.last → p.prior l t)
    (slot : x=A t ∨ x=B (t+1))
    (m0 : m≤more (B (p.cut l)) (2*p.add (b+1) i l) x) :
    Arrow W (Z (E i)) (Z (E j)) (p.after (b+1) i) (p.after (b+1) j)
      l (liftAt (B (p.cut l)) (2*p.add (b+1) i l) x+m) := by
  have g := Nat.lt_succ_of_le u
  have bound := p.visible_old v u e y
  have r := e.lt.trans_le u
  have q1 : t<p.srcShape i l := e.lo.trans_lt (p.good.size v (e.lt.trans g))
  have q2 : t<p.srcShape j l := e.hi.trans (p.good.size v g)
  have x0 : A t≤x ∧ x≤B (t+1) := by rw [B_step] at slot ⊢;omega
  have fit : pt (p.srcShape j) l x≤p.limit j := (pt_mon x0.2).trans bound
  have fit' : pt (p.srcShape i) l x+1≤p.limit i := by
    rw [p.cut_old r]
    exact (Nat.succ_le_succ (pt_mon x0.2)).trans (beta_fit v q1)
  have mid : j=p.src → P₀≤pt (p.srcShape j) l x := by
    intro q
    subst j
    exact (p.lead q2 p.both.1 (c rfl)).trans (pt_mon x0.1)
  obtain ⟨lo,hi⟩ := s.in_zone a u fit mid
  have tr := p.good.flow v g e
  have atPair : (F j ∘ crossing (p.srcShape i) (p.srcShape j) l) (pt (p.srcShape i) l x) =
      F j (pt (p.srcShape j) l x) := by rw [Function.comp_apply,tr.after]
  rw [←atPair] at lo hi
  have ar := s.input.sheet.read v g bound e
  have zz : Arrow X (F i) (F j) (p.srcShape i) (p.srcShape j) l x :=
    slot.elim (fun eq => eq.symm ▸ ar.1) (fun eq => eq.symm ▸ ar.2)
  have w := p.stable (b+1) i
  have t0 : x≤B (p.srcShape i l) := x0.2.trans (B_le q1)
  have k := Nat.lt_succ_of_le v
  have mc : m≤(T₁ i).inc (pt (p.srcShape i) l x) := by
    rw [moved,w.increment k t0]
    exact m0
  unfold Arrow at zz
  have z := vertical (k:=K) zz s.stage lo hi ((s.column r.le).slice fit')
    (s.projected a u v e x0.2 fit) mc
  rw [moved,w.local_point k (Nat.le_succ_of_le t0),pt,Nat.add_assoc] at z
  exact z

#print axioms lifted
end Pass
end Deal
end YNext.Tower
