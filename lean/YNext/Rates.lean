import YNext.Stitch

/-! Compute the width of every displayed edge in every copied column.
A single slot can widen. The amount is determined by membership in
the lower parent cone of the numeric bad root. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}

namespace Plan
variable {p : Plan}

namespace BlockStep
variable (s : BlockStep p X F R G b)
local notation "K" => Block.mk X b
local notation "W" => expand X (b+1)
local notation "V" => expand X b
local notation "N" => p.edge b
local notation "L" => p.edge (b+1)
local notation "E" => p.new (b+1)
local notation "T" => p.stretch (b+1)
local notation "S" => stitch p R X b F G
include s


theorem rate (l : j≤p.last) (pos : 0< i) (q : i≤p.stop j) :
    width K (F j i) = more p.seam (2*p.inc (b+1) j) (i-1) := by
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    rcases lt_trichotomy j p.src with a|rfl|a
    · rw [Exact.fixed_width s.stage (s.input.prev a q),p.inc_early a]
      simp
    · have e := (s.input.sheet.col p.root).edge (i-1) (by omega)
      have f := s.seam_stretch.inner_len (i:=i-1) (by omega)
      rw [Nat.sub_add_cancel pos] at e f
      rw [Exact.width_eq e]
      exact f
    have w := s.stage
    have hi := s.input.live l q
    have lo := (s.input.after a l q).le
    by_cases k : free (p.L.height j) i
    · have f := s.input.sheet.clear (Nat.lt_succ_of_le l) q k
      have zero : more p.seam (2*p.inc (b+1) j) (i-1)=0 := by
          rcases Nat.eq_zero_or_pos (p.inc (b+1) j) with h|h
          · simp [h]
          have r := p.cone_lt (p.inc_pos h) a
          rw [more,if_neg]
          unfold free seam B at *
          omega
      rw [zero]
      apply Exact.rate w lo hi
      rcases f with h|h|⟨x,t,lt,hot,ub,e⟩
      · exact .inl h
      · right;left
        have z : F 0 0≤(active X).minPt := by rw [s.input.start];exact s.input.base_le p.sl.le
        exact h.trans_le z
      right;right
      have s0 : t≤p.stop x := by rw [stop,p.span_left (lt.trans_le l)];exact ub
      change width K (line X (F j i)).pivot=0
      rw [e,ih x lt (lt.trans_le l).le hot.1 s0]
      exact p.inert_rate _ hot
    obtain ⟨x,v⟩ := s.input.lower_at l pos q k
    have cost := Exact.pivot w (w.complex lo hi v.large)
    refine cost.trans ?_
    change width K (line X (F j i)).pivot=_
    rw [v.next,ih x v.before (v.before.trans_le l).le pos v.fit]
    by_cases e : i=p.seam
    · rw [v.rate e]
    simp [more,show i-1+1≠p.seam by omega]

theorem column (l : j≤p.last) :
    Stretch K (F j) (S (E j)) p.seam (2*p.inc (b+1) j) (p.stop j) := by
  rcases lt_trichotomy j p.src with a|rfl|a
  · refine ⟨p.seam_pos,?_,fun _ h => s.mark h⟩
    rw [p.stable a,s.fixed a,p.inc_early a,Nat.mul_zero,lift_nil]
    have e := s.input.live l (i:=p.stop j) le_rfl
    exact (((s.input.sheet.col (Nat.lt_succ_of_le l)).trim (List.dropLast_prefix _)
      (by rw [List.length_dropLast];omega))).extend s.stage.retained
  · exact s.seam_stretch
  rw [fresh a]
  refine stretch_high s.stage p.seam_pos (s.input.sheet.col (Nat.lt_succ_of_le l)) ?_ ?_
  · intro i h;exact ⟨(s.input.after a l h).le,s.input.live l h⟩
  intro i h
  exact s.rate l (Nat.succ_pos i) h

theorem aligned (l : p.src≤j) (m : j=p.src → p.upper=false) :
    Aligned K (F j) (S (E j)) p.seam (2*p.inc (b+1) j) (p.stop j) := by
  rcases l.eq_or_lt with a|a
  · intro i h z u
    rw [p.inc_off (m a.symm),Nat.mul_zero,more_nil] at u
    rw [show z=0 by omega,Nat.add_zero,Nat.add_zero]
    exact s.mark h
  rw [fresh a]
  exact aligned_insert p.seam_pos

#print axioms rate
#print axioms column
end BlockStep
end Plan
end YNext.Band
