import YNext.Dispatch

/-! A previous column, or the initial part of a seam, is reused
literally. In particular its upper arrows can skip earlier lower
positions and still have exactly the same right column. -/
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


omit s in
theorem reuses (l : y≤N) (q : i≤p.atStep R b y) : S y i=G y i := by
  rcases l.eq_or_lt with e|e
  · subst y
    rw [atStep,p.span_last] at q
    exact lent (by have:=p.point_pos (R.height N);omega)
  rw [kept e]

theorem reuses_row (l : y≤N) (q : i≤p.atStep R b y) (a : 0< i) :
    line W (S y i)=line V (G y i) := by
  rw [reuses l q]
  have t := Nat.lt_succ_of_le l
  exact lineInitial s.prior (s.prev.sheet.below t q) ((s.prev.sheet.col t).pos a q)

theorem vertical_before (l : y≤N) (q : t≤p.atStep R b y) (a : 0<t) (u : x<y)
    (v : Vertical V (G x) (G y) t) : Vertical W (S x) (S y) t := by
  unfold Vertical
  rw [s.reuses_row l q a,kept (u.trans_le l)]
  exact Face.congr v (fun _ _ => rfl) (fun _ h => reuses l (h.le.trans q))

theorem lower_before (l : y≤N) (q : B (t+1)≤p.atStep R b y) (e : R.low t y=some x) :
    Lower W S x y t := by
  have j := s.rules.low_left l q e
  obtain ⟨m,n⟩ := s.prev.sheet.low (Nat.lt_succ_of_le l) q e
  exact ⟨s.vertical_before l (by rw [B_step] at q;omega) (Nat.succ_pos _) j m,
    s.vertical_before l q (B_pos _) j n⟩

theorem upper_before (l : y≤N) (a : t<p.cap)
    (q : H (R.height y+1)+t≤p.atStep R b y) (e : R.high t y=some x) :
    Upper W R S x y t := by
  obtain ⟨lt,h⟩ := s.rules.high_left l q e
  have v := s.prev.sheet.high (Nat.lt_succ_of_le l) a q e
  have m := Nat.succ_le_succ h.le
  unfold Upper Vertical
  rw [Function.comp_apply,skip_top m,s.reuses_row l q (by unfold H;omega),kept (lt.trans_le l)]
  unfold Upper Vertical at v
  rw [Function.comp_apply,skip_top m] at v
  refine Face.congr v (fun _ _ => rfl) ?_
  intro i p
  rw [Function.comp_apply,Function.comp_apply]
  have z : skip (R.height x+1) (R.height y+1) i <
      skip (R.height x+1) (R.height y+1) (H (R.height x+1)+t) := lift_strict p
  rw [skip_top m] at z
  exact reuses l (z.le.trans q)

end BlockStep
end Plan
end YNext.Band
