import YNext.Matrix

/-! Where each pivot of a unit column points, and the exact
increment of its incoming edge at every future block number. -/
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


structure Ref (X : Diagram) (f g : Sizes) (d h i j : ℕ) : Prop where
  pos : 0<j
  bound : j≤tip (scale d h 0) (d+1)
  which : (line X (g i)).pivot=f j
  move : ∀ m, (jump d h m).inc (j-1)=(carry d h m).inc (i-1)
  cold : 1<(line X (g i)).period ∨ ∀ m, (carry d h m).inc (i-1)=0

namespace Ready
variable (s : Ready X f g d h d)
include s

theorem source_ref (z : i≤d) (k : 1≤t)
    (v : (i<d ∧ t≤2) ∨ (i=d ∧ t≤B (U i)+1)) :
    Ref X f g d h (pt V i t) (pt U i t) := by
  have w := s.under z t k v
  have a : Flows U V i := fun _ l => flow d h _ (l.trans_le (Nat.le_succ_of_le z))
  have m : t≤B (U i)+1 := by
    rcases v with ⟨_,b⟩|⟨_,b⟩
    · unfold B;omega
    exact b
  have b : t≤B (V i)+1 :=
    m.trans (Nat.succ_le_succ (B_le (flow d h i (Nat.lt_succ_of_le z))))
  refine ⟨by unfold pt;omega,small_slot z m,w.pivot a,?_,.inl (w.large a)⟩
  intro n
  rw [jump,carry,scaled_inc z m k,scaled_inc z b k]

theorem guard_ref (l : i<d) (b : 3≤t) (q : t≤5) :
    Ref X f g d h (pt V i t) (pt U i 3) := by
  have x : 3≤B (U i)+1 := by rw [mobile l];decide
  have y : t≤B (V i)+1 := by rw [mobile l];exact q
  have zero (b' : ℕ) : (carry d h b').inc (pt V i t-1)=0 := by
    rw [carry,scaled_inc l.le y (by omega),more,if_neg (by omega)]
  refine ⟨by unfold pt;omega,small_slot l.le x,?_,?_,.inr zero⟩
  · rw [pt,pt,unit l.le,origin l.le]
    exact s.barrier l b q
  intro n
  rw [zero,jump,scaled_inc l.le x (by decide),more,if_neg (by decide)]

theorem reference (l : 0< i) (b : i≤D₁ₛ) : ∃ j, Ref X f g d h i j := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · have u : 0≤d := Nat.zero_le _
    have q : (0<d ∧ 1≤2) ∨ (0=d ∧ 1≤B (U 0)+1) := by omega
    rw [←e]
    exact ⟨1,s.source_ref u (Nat.le_refl 1) q⟩
  obtain ⟨j,t,a,z,w,rfl⟩ := position e b
  have u := Nat.le_of_lt_succ a
  rcases u.eq_or_lt with k|k
  · subst j
    rw [static] at w
    exact ⟨_,s.source_ref le_rfl (by omega : 1≤t) (.inr ⟨rfl,by rw [static];exact w⟩)⟩
  rw [mobile k] at w
  rcases le_or_gt t 2 with v|v
  · exact ⟨_,s.source_ref k.le (by omega) (.inl ⟨k,v⟩)⟩
  exact ⟨_,s.guard_ref k v w⟩

theorem initial_calm (l : 0< i) (b : i≤D₁ₛ) : (line X (g i)).pivot<g 0 := by
  obtain ⟨j,e⟩ := s.reference l b
  rw [e.which]
  exact s.old (e.bound.trans (by have:=ost d h;omega))

end Ready
end Init
end YNext.Tower
