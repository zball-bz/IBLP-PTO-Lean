import YNext.Trace

/-! The native family just before a lower blue point, followed by
the copied blue itself, supplies an entire new stripe of arrows. -/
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

include s

theorem lifted (z : i≤d) (t : ℕ) (a : 1≤t)
    (w : (i<d ∧ t≤2) ∨ (i=d ∧ t≤B (U i)))
    (q : j≤more 2 (2*grow d (m+1) i) t) :
    Arrow W L R (scale d h (m+1)) (scale d h (m+2)) i
      (liftAt 2 (2*grow d (m+1) i) t+j) := by
  have src : t≤B (U i) := by
    rcases w with ⟨_,b⟩|⟨_,b⟩
    · unfold B;omega
    exact b
  have target := src.trans (B_le (flow d h i (Nat.lt_succ_of_le z)))
  have target1 : pt V i t≤D₁ₛ := small_slot z (Nat.le_succ_of_le target)
  have source1 : pt U i t+1≤C := small_slot z (t:=t+1) (Nat.succ_le_succ src)
  have v := s.under z t a (w.imp_right (fun f => ⟨f.1,Nat.le_succ_of_le f.2⟩))
  have p := paired (h:=h) z (m+1)
  obtain ⟨lo,hi⟩ := s.high target1
  have eq : g (pt V i t)=(g ∘ crossing U V i) (pt U i t) := by
    rw [Function.comp_apply,p.old.after]
  rw [eq] at lo hi
  have right : Aligned K (jump d h (m+1)) (g ∘ crossing U V i)
      (R ∘ crossing (scale d h (m+1)) (scale d h (m+2)) i) (pt U i t) :=
    p.through_target src target (.inl rfl) aligned_restore
  have extra : j≤(jump d h (m+1)).inc (pt U i t) := by
    rw [jump,adjust,p.src.increment (Nat.lt_succ_of_le z) src]
    exact q
  unfold Arrow at v
  have r := vertical (k:=K) v (s.block m) lo hi (s.source.slice source1) right extra
  rw [jump,scaled_slot z (Nat.le_succ_of_le src),pt,Nat.add_assoc] at r
  exact r

theorem all_slots (z : i≤d) (a : 1≤t) (b : t≤B (scale d h (m+1) i)) :
    Arrow W L R (scale d h (m+1)) (scale d h (m+2)) i t := by
  rcases z.eq_or_lt with e|e
  · subst i
    rw [static] at b
    have u := s.lifted (m:=m) le_rfl t a (.inr ⟨rfl,by rw [static];exact b⟩) (Nat.zero_le _)
    rw [grow,if_neg (lt_irrefl _),Nat.mul_zero,lift_nil,Nat.add_zero] at u
    exact u
  rw [mobile e] at b
  rcases b.eq_or_lt with rfl|lt
  · have w := s.lifted (m:=m) e.le 2 (by decide) (.inl ⟨e,le_rfl⟩) (Nat.zero_le _)
    rw [lift_high le_rfl,Nat.add_zero,grow,if_pos e,Nat.add_comm 2] at w
    exact w
  have z : t-1≤more 2 (2*grow d (m+1) i) 1 := by
    rw [more,if_pos rfl,grow,if_pos e];unfold B at lt;omega
  have w := s.lifted e.le 1 le_rfl (.inl ⟨e,by decide⟩) z
  rw [lift_low (by decide : 1<2),Nat.add_sub_of_le a] at w
  exact w

theorem terminals (a : t<m+1) (z : l≤d) (c : t≤h) :
    Arrow W L R (scale d h (m+1)) (scale d h (m+2)) l (A t) ∧
    Arrow W L R (scale d h (m+1)) (scale d h (m+2)) l (B (t+1)) := by
  have u : B (t+1)≤B (scale d h (m+1) l) := by
    apply B_le
    unfold scale;split <;> omega
  exact ⟨s.all_slots z (Nat.succ_pos _) (by rw [B_step] at u;omega),s.all_slots z (B_pos _) u⟩

theorem pivot_move (l : x≤C) (q : y≤D₁ₛ) (z : (line X (g y)).pivot=f x) :
    (line W (R (carry d h (m+1) y))).pivot=L (jump d h (m+1) x) := by
  rw [mark,s.fixed l]
  have w := s.high q
  exact (Exact.forward_pivot (s.block m) w.1 w.2).trans
    (congrArg (site X (m+1)) z)

theorem spare_pivot (l : i<d) (g0 : B (m+1)<t) (g1 : t≤B (m+2)+1) :
    (line W (R (pt (scale d h (m+2)) i t))).pivot=
      L (guard (scale d h (m+1)) i) := by
  let z := t-2*(m+1)
  have z0 : 3≤z := by unfold B at *;unfold z;omega
  have z1 : z≤5 := by unfold B at *;unfold z;omega
  have p : pt U i 3≤C := small_slot l.le (by rw [mobile l];decide)
  have q : z≤B (V i)+1 := by rw [mobile l];exact z1
  have e : (line X (g (pt V i z))).pivot=f (pt U i 3) := by
    rw [pt,pt,unit l.le,origin l.le];exact s.barrier l z0 z1
  have r := s.pivot_move (m:=m) p (small_slot l.le q) e
  have p' : 3≤B (U i)+1 := by rw [mobile l];decide
  rw [carry,jump,scaled_slot l.le q,scaled_slot l.le p',
    lift_high (by omega),lift_high (by omega),grow,if_pos l,
    show z+2*(m+1)=t by unfold z;unfold B at g0;omega] at r
  rw [guard_eq,mobile l,show B (m+1)+1=3+2*(m+1) by unfold B;omega]
  exact r

theorem last_pivot (a : 1≤t) (b : t≤B (h+1)+1) :
    (line W (R (pt (scale d h (m+2)) d t))).pivot=L (pt (scale d h (m+1)) d t) := by
  have x : t≤B (U d)+1 := by rw [static];exact b
  have y : t≤B (V d)+1 := by rw [static];exact b
  have w := (s.under (le_refl d) t a (.inr ⟨rfl,x⟩)).pivot
    (fun i z => flow d h i (Nat.lt_succ_of_lt z))
  have r := s.pivot_move (m:=m) (small_slot le_rfl x) (small_slot le_rfl y) w
  rw [carry,jump,scaled_slot le_rfl y,scaled_slot le_rfl x,grow,if_neg (lt_irrefl _),
    Nat.mul_zero,lift_nil] at r
  exact r

#print axioms all_slots
#print axioms spare_pivot
end Ready
end Init
end YNext.Tower
