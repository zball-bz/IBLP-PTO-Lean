import YNext.Reference
import YNext.FastSite

attribute [local csimp] YNext.Fast.site_eq

/-! Fill the columns required for the actual numerical power term.
Each pass increases every moving height by one while leaving the
top capacity fixed. -/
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

def col (X : Diagram) (g : Sizes) (d h m : ℕ) :=
  (carry d h m).restore (site X m ∘ g)
def extent (d h m : ℕ) := tip (scale d h (m+1)) (d+1)

namespace Ready
variable (s : Ready X f g d h d)
local notation "K" => Block.mk X m
local notation "W" => expand X (m+1)
local notation "L" => col X g d h m
local notation "R" => col X g d h (m+1)


theorem mark (m i : ℕ) :
    col X g d h m (carry d h m i)=site X m (g i) :=
  (carry d h m).original _ _

theorem mark_zero (X : Diagram) (g : Sizes) (d h i : ℕ) :
    col X g d h 0 i=g i := by
  have t := mark (X:=X) (g:=g) (d:=d) (h:=h) 0 i
  rw [carry_zero] at t;exact t

theorem mark_end (m : ℕ) : col X g d h m (extent d h m)=site X m (g D₁ₛ) := by
  rw [extent,←tip_target,mark]

include s

theorem fit (m : ℕ) : col X g d h m (extent d h m)≤(expand X m).length := by
  rw [mark_end]
  obtain ⟨a,b⟩ := s.high (i:=D₁ₛ) le_rfl
  cases m with
  | zero =>
    rw [expand_zero,List.length_dropLast]
    change g D₁ₛ≤_
    omega
  | succ m => exact (s.block m).in_φ a b

theorem fixed (l : i≤C) (b : ℕ) :
    col X g d h b (jump d h (b+1) i)=site X (b+1) (f i) := by
  rw [←composition l,mark,s.step _ _ l]

theorem old (q : Track (expand X m) L (extent d h m)) :
    Stretch K (jump d h (m+1)) f L C := by
  refine ⟨?_,fun _ l => s.fixed l m⟩
  rw [tip_source]
  exact q.extend (Exact.prior (s.block m))

theorem source_rate (q : Track (expand X m) L (extent d h m)) (p : 0< i) (b : i≤C) :
    width K (f i)=(jump d h (m+1)).inc (i-1) := by
  have e := s.first_span.edge (i-1) (by omega)
  have v := (s.old q).inner_len (i:=i-1) (by omega)
  rw [Nat.sub_add_cancel p] at e v
  rw [Exact.width_eq e]
  exact v

theorem rate (q : Track (expand X m) L (extent d h m)) (p : 0< i) (b : i≤D₁ₛ) :
    width K (g i)=(carry d h (m+1)).inc (i-1) := by
  obtain ⟨j,e⟩ := s.reference p b
  have a := s.block m
  obtain ⟨u,v⟩ := s.high b
  have w : width K ((K).row (g i)).pivot=(carry d h (m+1)).inc (i-1) := by
    change width K (line X _).pivot=_
    rw [e.which,s.source_rate q e.pos e.bound,e.move]
  rcases e.cold with t|t
  · exact (Exact.pivot a (a.complex u v t)).trans w
  rw [t] at w ⊢
  exact Exact.rate a u v (.inr (.inr w))

theorem spread_copy (q : Track (expand X m) L (extent d h m)) :
    Stretch K (carry d h (m+1)) g R D₁ₛ := by
  apply stretch_high (s.block m) s.second_span
  · exact fun i l => s.high l
  intro i l
  exact s.rate q (Nat.succ_pos i) l

theorem track (m : ℕ) :
    Track (expand X m) (col X g d h m) (extent d h m) := by
  induction m with
  | zero =>
    have b := s.fit 0
    rw [mark_zero,expand_zero] at b
    rw [expand_zero]
    exact (s.second_span.trim (List.dropLast_prefix _) b).switch (fun _ _ => mark_zero ..)
  | succ m ih =>
    have z := (s.spread_copy ih).data
    rw [tip_target] at z
    exact z

theorem source : Stretch K (jump d h (m+1)) f L C := s.old (s.track m)

theorem order (m : ℕ) :
    col X g d h m (extent d h m)< col X g d h (m+1) 0 := by
  have l := s.block m
  have q := s.high (Nat.zero_le _)
  have a := l.frontLength q.1
  have v := (l.prior le_rfl q.1).length_le
  rw [l.before] at v
  have e := mark (X:=X) (g:=g) (d:=d) (h:=h) (m+1) 0
  rw [(carry _ _ _).zero] at e
  rw [e]
  exact (s.fit m).trans_lt (v.trans_lt ((Nat.lt_succ_self _).trans_eq a))

#print axioms track
end Ready
end Init
end YNext.Tower
