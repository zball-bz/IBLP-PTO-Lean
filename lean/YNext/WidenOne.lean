import YNext.Expose
import YNext.FastSite

attribute [local csimp] YNext.Fast.site_eq

/-! One three-point expansion increases the selected lower band by
two positions. Later rows are copied literally along the old arrows. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g F G M N S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}

variable {d h a : ℕ}
namespace Init

namespace Armed
def widened (X : Diagram) (g : Sizes) (a i : ℕ) :=
  if i<4*a+4 then g i else site X 2 (g (i-2))
variable (s : Armed X f g d a n)
local notation "K" => Block.mk X 1
local notation "W" => expand X 2
local notation "U" => 4*a+2
local notation "R" => 4*a+3
local notation "N" => spread a n
local notation "M" => spread (a+1) n
local notation "G₁" => widened X g a
include s


theorem block : AtBlock K := s.run.atBlock 1
theorem start : (active X).minPt=g U := by rw [s.run.row];rfl
theorem pivot : (active X).pivot=g R := s.run.pivot
theorem bound : 4*a+6≤N := by
  have := s.live;have := s.large
  rw [later (by omega)];omega
theorem extra : M=N+2 := paid (by have:=s.live;have:=s.large;omega)
theorem kept (l : i≤n) : f i<(active X).minPt := by
  rw [s.start]
  exact (s.old l).trans_le (s.route.le (Nat.zero_le _) (by have:=s.bound;omega))

theorem old (pos : 0< i) (l : i≤N) : line W (g i)=line X (g i) :=
  s.block.out_low (s.route.pos pos l) ((s.route.le l le_rfl).trans_lt s.tail)

theorem foundation (i : ℕ) :
    G₁ (spread (a+1) i)=site X 2 (g (spread a i)) := by
  rcases lt_or_ge i (2*a+2) with l|l
  · have e : spread a i<U := by rw [←blue_spread];exact (spread _).lt l
    rw [keep l,widened,if_pos (by omega)]
    exact (s.block.old _ (by
      change _<(active X).minPt
      rw [s.start]
      exact s.route.strict e (by have:=s.bound;omega))).symm
  have e : U≤spread a i := by rw [←blue_spread];exact (spread _).mon l
  rw [paid l,widened,if_neg (by omega),Nat.add_sub_cancel]

theorem range (l : R≤ i) (b : i≤N) :
    (active X).pivot≤g i ∧ g i<X.length :=
  ⟨by rw [s.pivot];exact s.route.le l b,(s.route.le b le_rfl).trans_lt s.tail⟩

theorem no_growth (l : R≤ i) (b : i≤N) : width K (g i)=0 := by
  have h := s.range l b
  apply Exact.rate s.block h.1 h.2
  right;left
  let j := i-2*a
  have t : 2*a+3≤j := by unfold j;omega
  have u : j≤n := by
    rw [later (by have:=s.live;have:=s.large;omega)] at b
    unfold j;omega
  have v := s.row j (by omega) u (by intro k r;omega)
  have z := v.pivot
  rw [Function.comp_apply,later (by omega),show j+2*a=i by unfold j;omega] at z
  change (line X _).pivot<(active X).minPt
  rw [z]
  exact s.kept u

theorem copied (l : R≤ i) (b : i≤N) :
    Qedge W (site X 2 (g (i-1))) (site X 2 (g i)) := by
  have h := s.range l b
  have p := s.route.edge (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at p
  have q := (Exact.same_iff s.block h.1 h.2).mp (s.no_growth l b)
  change Qedge _ (site X 2 (line X _).father) _ at q
  rw [p.father] at q
  exact q

theorem chain : Track W G₁ M := by
  constructor
  intro i l
  have t := s.bound
  have w := s.extra
  rcases lt_trichotomy i R with m|m|m
  · rw [widened,widened,if_pos (by omega),if_pos (by omega)]
    have z : i+1≤N := by omega
    have e := s.route.edge i z
    have r := (s.route.le z le_rfl).trans_lt s.tail
    exact (e.initial (List.dropLast_prefix _) (by rw [List.length_dropLast];omega)).lift s.block.retained
  · subst i
    have z : G₁ (R+1)=site X 2 (g U) := by
      rw [widened,if_neg (by omega),show R+1-2=U by omega]
    rw [z,s.run.before 1,widened,if_pos (by omega)]
    exact s.run.run (by decide : 0<2)
  rw [widened,widened,if_neg (by omega),if_neg (by omega)]
  have q := s.copied (i:=i+1-2) (by omega) (by omega)
  rwa [show i+1-2-1=i-2 by omega] at q

theorem front : Track W f n := by
  have h := Exact.fixed_track s.block s.frame (s.kept le_rfl)
  change Track (out K) f n
  simpa only [lift_nil] using h.data

theorem fits : G₁ M≤(W).length := by
  have e := s.chain.edge (M-1) (by have:=s.extra;omega)
  rw [Nat.sub_add_cancel (by have:=s.extra;omega)] at e
  exact e.bound

end Armed
end Init
end YNext.Tower
