import YNext.WidenRows

/-! The completed two-column scaffold has the right little arrows
for growing each dynamic stripe, and all required top positions. -/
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

local notation "U" => scale d h 0
local notation "V" => scale d h 1
local notation "C" => tip (scale d h 0) (d+1)
local notation "D₁ₛ" => tip (scale d h 1) (d+1)
local notation "H" => reserve d h d


theorem odd (d i : ℕ) : Open d (2*i+1) := by intro j _;omega

theorem static_open (l : 1≤t) : Open d (pt U d t) := by
  intro i b;rw [pt,origin le_rfl];omega

theorem fixed_before (u : x≤2*i+1) (l : i≤d) : spread d x=spread i x := by
  rw [spread,spread,weave_cut l (by rw [tip_eq,zi];exact u)]

theorem first_shift (d h : ℕ) : spread d (tip (scale d h 0) (d+1))=tip (scale d h 1) (d+1) :=
  (congrArg (fun w : Warp => w (tip (scale d h 0) (d+1))) (pay d h).symm).trans
    ((flow _ _).guard_point le_rfl)

namespace Ready
variable (s : Ready X f g d h d)
include s

theorem trigger : Face (active X) f (g ∘ spread d) H := by
  have q := s.row H (by have:=s.large;omega) le_rfl
    (by intro j u;have := s.large;omega)
  unfold Vertical at q
  rw [Function.comp_apply,s.stop,activeLine] at q
  exact q

theorem positive : 0<(active X).pivot := by
  rw [s.trigger.pivot]
  exact s.frame.pos (by have:=s.large;omega) le_rfl

theorem block (m : ℕ) : AtBlock (Block.mk X m) := AtBlock.all s.valid s.positive _

theorem first_span : Track X f C := s.frame.slice (by have:=ost d h;omega)
theorem second_span : Track X g D₁ₛ := by
  rw [←first_shift]
  exact s.route.slice ((spread _).mon (by have:=ost d h;omega))
theorem before : f C<g 0 := s.old (by have:=ost d h;omega)

theorem high (b : i≤D₁ₛ) : (active X).pivot≤g i ∧ g i<X.length := by
  constructor
  · rw [s.trigger.pivot];exact s.sep.le.trans (s.second_span.le (Nat.zero_le _) b)
  rw [←s.stop]
  rw [←first_shift] at b
  exact s.route.strict (b.trans_lt ((spread _).lt (by have:=ost d h;omega))) le_rfl

theorem step (m i : ℕ) (l : i≤C) :
    site X (m+1) (f i)=site X m (g (spread d i)) := by
  have w := s.trigger
  have u : i<H := by have:=ost d h;omega
  have c := w.cell i u
  have z := s.block m
  have a : (active X).minPt≤f i := by rw [w.left];exact s.frame.le (Nat.zero_le _) u.le
  have b : f i<(active X).pivot := by rw [w.pivot];exact s.frame.strict u le_rfl
  have x : shiftPt X (f i)=g (spread d i) := c.mate z.ctrl
  rw [z.siteMid a b (List.mem_of_mem_take (c.left z.ctrl)),x]

theorem under (q : i≤d) (t : ℕ) (r : 1≤t)
    (v : (i<d ∧ t≤2) ∨ (i=d ∧ t≤B (U i)+1)) : Arrow X f g U V i t := by
  rw [Arrow,crossing_at q]
  rcases v with ⟨l,u⟩|⟨eq,u⟩
  · rw [pt,origin q]
    rcases (show t=1 ∨ t=2 by omega) with rfl|rfl
    · have z : 2*i+1≤H := by have:=s.large;omega
      have w := s.row _ (by omega) z (odd d i)
      exact Band.Vertical.congr w (fun _ _ => rfl) (by
        intro j u;rw [Function.comp_apply,Function.comp_apply,fixed_before u q])
    exact s.blue i l
  subst i
  have e : pt U d t≤C := small_slot le_rfl u
  exact s.row _ (by unfold pt;omega) (by have:=ost d h;omega) (static_open r)

theorem barrier (l : i<d) (v : 3≤t) (q : t≤5) :
    (line X (g (4*i+t))).pivot=f (2*i+3) := by
  rcases lt_or_ge t 5 with lt|ge
  · exact s.spare _ l _ v (by omega)
  have area : 2*i+3≤H := by have:=s.large;omega
  have w := s.row _ (by omega) area (by intro j _;omega)
  have e := w.pivot
  have a : spread d (2*i+3)=4*i+t := by
    rw [fixed_before (i:=i+1) (by omega) l,paid (by omega),next_spread]
    omega
  rwa [Function.comp_apply,a] at e

end Ready
end Init
end YNext.Tower
