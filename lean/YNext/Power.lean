import YNext.NewRows

/-! Assemble exactly the two physical rows for every actual parent
of the numerical power (1,d+3)[h] on every level. -/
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

namespace Ready
variable (s : Ready X f g d h d)
local notation "K" => Block.mk X m
local notation "W" => expand X (m+1)
local notation "L" => col X g d h m
local notation "R" => col X g d h (m+1)

open OneY.PairPTO.Native

def profile (d h : ℕ) := Tower.native (power (d+1) h)

theorem height (a : l≤d) (b : j≤h) : (profile d h l).height j=j :=
  power_height (Nat.lt_succ_of_le a) b

theorem size (u : j≤h) : shape (profile d h) d h j=scale d h (j+1) := by
  funext i
  rcases lt_or_ge i d with a|a
  · rw [shape_low a,height a.le u,mobile a]
  simp only [shape,scale,if_neg a.not_gt]

theorem top (u : j≤h) : Tower.stop (profile d h) d h j=extent d h j := by
  rw [Tower.stop,size u];rfl

theorem parent (a : l≤d) (b : j≤h) (e : Par (profile d h) l t j i) :
    j=i+1 ∧ t≤ i := by
  have v := e.hi
  rw [height a b] at v
  obtain ⟨m,rfl⟩ : ∃ m, j=m+1 := ⟨j-1,by omega⟩
  have f : Par (profile d h) l t (m+1) m := power_parent (Nat.lt_succ_of_le a) b (Nat.le_of_lt_succ v)
  have q := Option.some.inj (e.symm.trans f)
  rw [q]
  exact ⟨rfl,Nat.le_of_lt_succ v⟩

include s
theorem warm (a : Spare (scale d h (m+2)) d x) :
    ∃ i, Anchor (scale d h (m+1)) d i ∧ (line W (R x)).pivot=L i := by
  rcases a with rfl|⟨i,t,z,u,b,rfl,q⟩
  · exact ⟨1,.inl rfl,(s.all_slots (m:=m) (i:=0) (Nat.zero_le _) (t:=1) le_rfl (by unfold B;omega)).pivot
      (phase _ (Nat.zero_le _))⟩
  rcases z.eq_or_lt with w|w
  · subst i
    rw [static] at b
    exact ⟨_,.inr ⟨d,t,le_rfl,u,by rw [static];exact b,rfl,.inl rfl⟩,
      s.last_pivot (by omega) b⟩
  rw [mobile w] at b q
  rcases q.resolve_left w.ne with rfl|v
  · have h' : 2≤B (scale d h (m+1) i) := by unfold B;omega
    exact ⟨_,.inr ⟨i,2,w.le,le_rfl,h'.trans (Nat.le_succ _),rfl,.inr (.inl rfl)⟩,
      (s.all_slots w.le (by decide) h').pivot (phase _ w.le)⟩
  have q' : B (m+1)<t := by unfold B at *;omega
  exact ⟨guard (scale d h (m+1)) i,
    .inr ⟨i,_,w.le,by unfold B;omega,le_rfl,guard_eq _ _,.inr (.inr rfl)⟩,
    s.spare_pivot w q' b⟩

theorem sub (l : i≤h) : expand X i <+: expand X h :=
  (s.block 0).ready.more (s.block 0).ctrl l

theorem chain (l : j≤h) : Track (expand X h) (col X g d h j) (extent d h j) :=
  (s.track _).extend (s.sub l)

theorem apart (l : i<j) (u : j≤h) :
    col X g d h i (extent d h i) < col X g d h j 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|b
    · exact s.order _
    exact ((ih b (by omega)).trans_le ((s.track j).le (Nat.zero_le _) le_rfl)).trans (s.order _)

theorem room (l : i≤h) : col X g d h i (extent d h i) ≤ (expand X h).length :=
  (s.fit i).trans (s.sub l).length_le

theorem clear_first (l : 0<x) (u : x≤extent d h 0) :
    Calm (expand X h) (col X g d h) (shape (profile d h) d h) d 0 (col X g d h 0 x) := by
  rw [mark_zero]
  right;left
  have e := s.sub (Nat.zero_le h)
  rw [expand_zero] at e
  have w : x≤D₁ₛ := u
  have b : g x≤X.dropLast.length := by
    rw [List.length_dropLast]
    have := (s.high w).2
    omega
  have z := s.second_span.pos l w
  rw [mark_zero,lineInitial e b z,←lineInitial (List.dropLast_prefix _) b z]
  exact s.initial_calm l w

theorem clear_succ (l : j<h) (u : x≤extent d h (j+1)) (a : Spare (scale d h (j+2)) d x) :
    Calm (expand X h) (col X g d h) (shape (profile d h) d h) d (j+1)
      (col X g d h (j+1) x) := by
  have z := (s.track (j+1)).pos a.pos u
  have b := ((s.track (j+1)).le u le_rfl).trans (s.fit _)
  obtain ⟨i,w,t⟩ := s.warm (m:=j) a
  right;right
  exact ⟨j,i,Nat.lt_succ_self _,by rw [size l.le];exact w,(lineInitial (s.sub l) b z) ▸ t⟩

theorem ports (l : i<h) (a : t≤ i) (z : q≤d) :
    Ports (expand X h) (col X g d h) (shape (profile d h) d h) i (i+1) q t := by
  have c := a.trans l.le
  obtain ⟨α,β⟩ := s.terminals (m:=i) (Nat.lt_succ_of_le a) z c
  have rel := phase (h:=h) (i:=q) (i+1) z
  have f : t<scale d h (i+2) q := by unfold scale;split <;> omega
  have e : beta (scale d h (i+2)) q t≤extent d h (i+1) := Nat.le_of_succ_le (beta_fit z f)
  have g : alpha (scale d h (i+2)) q t≤extent d h (i+1) := by rw [beta_eq] at e;omega
  have bnd := s.fit (i+1)
  have tr := s.track (i+1)
  unfold Ports
  rw [size l.le,size (show i+1≤h from l)]
  exact ⟨α.change rel (lineInitial (s.sub l) ((tr.le g le_rfl).trans bnd) (tr.pos (alpha_pos ..) g)),
    β.change rel (lineInitial (s.sub l) ((tr.le e le_rfl).trans bnd) (tr.pos (beta_pos ..) e))⟩

theorem full : Full (expand X h) (profile d h) (col X g d h) d h (h+1) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro j u;rw [top (Nat.le_of_lt_succ u)];exact s.chain (Nat.le_of_lt_succ u)
  · intro j u;rw [top (Nat.le_of_lt_succ u)];exact s.room (Nat.le_of_lt_succ u)
  · intro i j a u;rw [top (by omega : i≤h)];exact s.apart a (Nat.le_of_lt_succ u)
  · intro j i a l q
    rw [top (Nat.le_of_lt_succ a)] at l
    rw [size (Nat.le_of_lt_succ a)] at q
    cases j with
    | zero => exact s.clear_first q.pos l
    | succ j => exact s.clear_succ (by omega) l q
  intro i j l t b a _ q
  obtain ⟨rfl,p⟩ := parent b (Nat.le_of_lt_succ a) q
  exact s.ports (by omega) p b

theorem reach : Path X (expand X h) := by
  cases h with
  | zero => rw [expand_zero];exact .ofPrefix (List.dropLast_prefix _)
  | succ m => exact (s.block m).reaches

#print axioms full
end Ready
end Init
end YNext.Tower
