import YNext.JointColumn

/-! Compute all incoming widths by induction on the original column.
Each active layer may fire its own threshold, simultaneously. -/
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


theorem rate (l : j≤p.last) (pos : 0< i) (q : i≤p.limit j) :
    width K (F j i) = (T₁ j).inc (i-1) := by
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    rcases lt_trichotomy j p.src with a|rfl|a
    · rw [Exact.fixed_width s.stage (s.input.early a q),Warp.inc,p.stay_early a,p.stay_early a]
      omega
    · have e := (s.input.sheet.col p.root).edge (i-1) (by omega)
      have f := s.seam.inner_len (i:=i-1) (by omega)
      rw [Nat.sub_add_cancel pos] at e f
      rw [Exact.width_eq e]
      exact f
    have w := s.stage
    have hi := s.input.live l q
    have lo := (s.input.after a l q).le
    by_cases k : Spare (p.srcShape j) p.depth i
    · have f := s.input.sheet.clear (Nat.lt_succ_of_le l) q k
      rw [p.no_charge a k]
      apply Exact.rate w lo hi
      rcases f with h|h|⟨x,t,lt,hot,e⟩
      · exact .inl h
      · right;left
        have z : F 0 0≤(active X).minPt := by rw [s.input.start];exact s.input.base_le p.sl.le
        exact h.trans_le z
      right;right
      have s0 : t≤p.limit x := by rw [p.cut_old (lt.trans_le l)];exact hot.limit
      change width K (line X (F j i)).pivot=0
      rw [e,ih x lt (lt.trans_le l).le hot.spare.pos s0]
      exact (p.stable _ _).unchanged hot
    obtain ⟨x,y,v⟩ := s.input.link l pos q k
    have cost := Exact.pivot w (w.complex lo hi v.large)
    refine cost.trans ?_
    change width K (line X (F j i)).pivot=_
    rw [v.target,ih x v.before (v.before.trans_le l).le v.positive v.fit,v.rate]

theorem column (l : j≤p.last) :
    Stretch K (T₁ j) (F j) (Z (E j)) (p.limit j) := by
  rcases lt_trichotomy j p.src with a|rfl|a
  · refine ⟨?_,fun _ h => s.mark h⟩
    rw [p.early a,s.fixed a,p.stay_early a]
    have e := s.input.live l (i:=p.limit j) le_rfl
    exact (((s.input.sheet.col (Nat.lt_succ_of_le l)).trim (List.dropLast_prefix _)
      (by rw [List.length_dropLast];omega))).extend s.stage.retained
  · exact s.seam
  rw [fresh a]
  refine stretch_high s.stage (s.input.sheet.col (Nat.lt_succ_of_le l)) ?_ ?_
  · intro i h;exact ⟨(s.input.after a l h).le,s.input.live l h⟩
  intro i h
  exact s.rate l (Nat.succ_pos i) h

theorem in_zone (l : p.src≤j) (u : j≤p.last) (q : i≤p.limit j)
    (post : j=p.src → P₀≤ i) :
    (K).P≤F j i ∧ F j i<(K).X.length := by
  refine ⟨?_,s.input.live u q⟩
  rcases l.eq_or_lt with v|v
  · subst j
    change (active X).pivot≤_
    rw [s.input.pivot]
    exact (s.input.sheet.col p.root).le (post rfl) q
  exact (s.input.after v u q).le

#print axioms rate
#print axioms column
end Pass
end Deal
end YNext.Tower
