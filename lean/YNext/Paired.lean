import YNext.Weave

/-! Exchange the coordinate translation of an upper arrow with the
simultaneous widening of all its lower layers. This includes insertions
at a blue point, immediately after the preceding guard. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g F G M N S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}


theorem skip_le (a : m≤n) (b : t≤B m) : skip m n t≤B n := by
  unfold skip liftAt B at *
  split <;> omega

theorem receive_bound {d : ℕ} (b : t≤B m) (q : j≤more (B n) (2*d) t) :
    liftAt (B n) (2*d) t+j≤B (m+d) := by
  unfold B more liftAt at *
  split_ifs at * <;> omega

structure Pair (S M T N C D₀ D₁ : Sizes) (n l : ℕ) : Prop where
  length : l<n
  src : Widen S M C D₀ n
  dst : Widen T N C D₁ n
  agree : ∀ i, i<l → Together (S i) (T i) (C i) (D₀ i) (D₁ i)

namespace Pair
variable (h : Pair S M T N C D₀ D₁ n l)
local notation "L" => weave S C D₀ n
local notation "R" => weave T C D₁ n
local notation "E" => crossing S T l
local notation "E'" => crossing M N l
include h

theorem old : Flows S T l := fun _ u => (h.agree _ u).lt.le
theorem strict (a : i<l) : M i<N i := by
  have d := h.agree i a
  have b := a.trans h.length
  rw [h.src.height _ b,h.dst.height _ b]
  have t := d.lt
  rcases Nat.eq_zero_or_pos (D₀ i) with f|f
  · omega
  rw [(d.together f).2]
  omega
theorem new : Flows M N l := fun _ u => (h.strict u).le

theorem before (u : i<tip S l) (v : j≤(L).inc i) :
    E' (L i+j) = R (E i)+j ∧ j≤(R).inc (E i) := by
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · have b : (L).inc 0=0 := by
      rw [Warp.inc,weave_early (by decide : 0+1≤1),weave_early (by decide : 0≤1)]
    rw [b] at v
    rw [show j=0 by omega,(L).zero,Nat.add_zero,(E).zero,(E').zero,(R).zero]
    exact ⟨rfl,Nat.zero_le _⟩
  obtain ⟨k,t,a,_,m,rfl⟩ := layer pos u
  have z := a.trans h.length
  have pair := h.agree k a
  rw [h.src.increment z m] at v
  have upper := receive_bound m v
  rw [←h.src.height _ z] at upper
  have e := skip_le pair.lt.le m
  obtain ⟨w,f⟩ := pair.space v
  rw [h.src.local_point z (by omega),pt,Nat.add_assoc,←pt,h.new.local_point a (by omega),
      h.old.local_point a (by omega),h.dst.increment z e,h.dst.local_point z (by omega)]
  rw [h.src.height _ z,h.dst.height _ z,w,pt,pt,Nat.add_assoc]
  exact ⟨rfl,f⟩

theorem through (xmax : t≤B (S l)) (ymax : t≤B (T l))
    (same : D₀ l=D₁ l ∨ t+1<B (C l)) (u : i≤pt S l t) (v : j≤(L).inc i) :
    E' (L i+j) = R (E i)+j ∧ j≤(R).inc (E i) := by
  rcases lt_or_ge i (tip S l) with a|a
  · exact h.before a v
  obtain ⟨k,b,f⟩ : ∃ k, k≤t ∧ i=pt S l k :=
    ⟨i-base S l,by unfold pt at u;omega,by rw [pt];rw [tip_eq] at a;omega⟩
  subst i
  have x := b.trans xmax
  have y := b.trans ymax
  have q := h.length
  rw [h.src.increment q x] at v
  rw [h.src.local_point q (by omega),pt,Nat.add_assoc,←pt,h.new.after,h.old.after,
    h.dst.increment q y,h.dst.local_point q (by omega),pt,pt,Nat.add_assoc]
  rcases same with e|e
  · rw [e] at v ⊢;exact ⟨rfl,v⟩
  rw [more,if_neg (by omega)] at v
  rw [lift_low (by omega),lift_low (by omega)]
  exact ⟨rfl,by omega⟩

theorem through_target (xmax : t≤B (S l)) (ymax : t≤B (T l))
    (same : D₀ l=D₁ l ∨ t+1<B (C l))
    (place : Aligned k R g G (pt T l t)) :
    Aligned k L (g ∘ E) (G ∘ E') (pt S l t) := by
  intro i u j a
  obtain ⟨w,f⟩ := h.through xmax ymax same u a
  have s : E i ≤ pt T l t := ((E).mon u).trans_eq (h.old.after t)
  rw [Function.comp_apply,w,Function.comp_apply]
  exact place _ s j f

end Pair
end YNext.Tower
