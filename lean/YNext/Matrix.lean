import YNext.Unit

/-! A zero-height column and a unit column are enlarged by the same
number of levels in each nonfinal band. Their left and right maps
therefore translate positions through all previous bands in order. -/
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


def adjust (d h u m : ℕ) := weave (scale d h u) zero (grow d m) (d+1)
abbrev jump (d h m : ℕ) := adjust d h 0 m
abbrev carry (d h m : ℕ) := adjust d h 1 m

theorem scaled (d h u m : ℕ) :
    Widen (scale d h u) (scale d h (m+u)) zero (grow d m) (d+1) := by
  refine ⟨?_,fun _ _ _ => Nat.zero_le _⟩
  intro i _
  unfold scale grow;split <;> omega

theorem paired (l : i≤d) (m : ℕ) :
    Pair U (scale d h m) V (scale d h (m+1)) zero (grow d m) (grow d m) (d+1) i := by
  refine ⟨Nat.lt_succ_of_le l,scaled d h 0 m,scaled d h 1 m,?_⟩
  intro k q
  have b := q.trans_le l
  rw [mobile b,mobile b]
  exact ⟨by decide,fun _ => ⟨le_rfl,rfl⟩,fun g z => (g.ne' z).elim⟩

theorem scaled_slot (r : i≤d) (n : t≤B (scale d h u i)+1) :
    adjust d h u m (pt (scale d h u) i t)=
      pt (scale d h (m+u)) i (liftAt 2 (2*grow d m i) t) :=
  (scaled d h u m).local_point (Nat.lt_succ_of_le r) n

theorem scaled_inc (r : i≤d) (n : t≤B (scale d h u i)+1) (s : 1≤t) :
    (adjust d h u m).inc (pt (scale d h u) i t-1)=more 2 (2*grow d m i) (t-1) := by
  rw [show pt (scale d h u) i t-1=pt (scale d h u) i (t-1) by unfold pt;omega]
  exact (scaled d h u m).increment (Nat.lt_succ_of_le r) (by omega)

theorem composition (l : i≤C) (m : ℕ) :
    carry d h m (spread d i)=jump d h (m+1) i := by
  rcases le_or_gt i 1 with q|q
  · rw [spread,carry,jump,adjust,adjust,weave_early q,weave_early q,weave_early q]
  obtain ⟨k,t,a,b,c,rfl⟩ := position q l
  have z := Nat.le_of_lt_succ a
  have t' : skip (U k) (V k) t≤B (V k)+1 := by
    have := flow d h _ a
    unfold skip liftAt B at *;split <;> omega
  rw [←pay d h,(flow d h).local_point a c,carry,scaled_slot z t',jump,scaled_slot z c]
  rcases z.eq_or_lt with u|u
  · subst k
    simp [static,grow,skip,liftAt]
  rw [mobile u,mobile u,show grow d m k=m from if_pos u,
      show grow d (m+1) k=m+1 from if_pos u]
  rw [skip,show B 0=2 by rfl,lift_high (d:=2*(1-0)) b,lift_high (by omega),lift_high b]
  congr 1;omega

theorem carry_zero (d h i : ℕ) : carry d h 0 i=i := by
  have w (n : ℕ) : weave (scale d h 1) zero (grow d 0) n i=i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [weave_next,ih];simp [grow]
  exact w _

theorem tip_source (d h m : ℕ) :
    jump d h m (tip (scale d h 0) (d+1))=tip (scale d h m) (d+1) :=
  (scaled d h 0 m).address le_rfl

theorem tip_target (d h m : ℕ) :
    carry d h m (tip (scale d h 1) (d+1))=tip (scale d h (m+1)) (d+1) :=
  (scaled d h 1 m).address le_rfl

theorem phase (m : ℕ) (l : i≤d) :
    Flows (scale d h m) (scale d h (m+1)) i := by
  intro k a
  rw [mobile (a.trans_le l),mobile (a.trans_le l)]
  omega

end Init
end YNext.Tower
