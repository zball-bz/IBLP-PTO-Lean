import YNext.Paired

/-! The spare final lower pair may be read as a source but has no
incoming edge in the numeric mountain. The last band is a capacity
shared by all columns and never widens. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g F G M N S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}

variable {d : ℕ}

def Anchor (S : Sizes) (d x : ℕ) :=
  x=1 ∨ ∃ i t, i≤d ∧ 2≤t ∧ t≤B (S i)+1 ∧ x=pt S i t ∧
    (i=d ∨ t=2 ∨ t=B (S i)+1)

def Spare (S : Sizes) (d x : ℕ) :=
  x=1 ∨ ∃ i t, i≤d ∧ 2≤t ∧ t≤B (S i)+1 ∧ x=pt S i t ∧
    (i=d ∨ t=2 ∨ B (S i)<t+2)

theorem Anchor.spare (h : Anchor S d x) : Spare S d x := by
  rcases h with rfl|⟨i,t,a,b,c,rfl,g⟩
  · exact .inl rfl
  exact .inr ⟨i,t,a,b,c,rfl,by omega⟩

theorem Spare.pos (h : Spare S d x) : 0<x := by
  rcases h with rfl|⟨i,t,_,b,_,rfl,_⟩ <;> first | decide | unfold pt;omega

theorem Anchor.limit (h : Anchor S d x) : x≤tip S (d+1) := by
  rcases h with rfl|⟨i,t,a,b,c,rfl,_⟩
  · exact tip_pos S _
  exact le_trans (show pt S i t≤guard S i by rw [guard_eq];exact pt_mon c)
    (tip_mon (Nat.succ_le_succ a))

theorem Spare.classify (p : 0<x) (u : x≤tip S (d+1)) (h : ¬Spare S d x) :
    ∃ i t, i<d ∧ t+1<S i ∧ (x=alpha S i t ∨ x=beta S i t) := by
  have z : 1<x := lt_of_le_of_ne p (fun e => h (.inl e.symm))
  obtain ⟨k,v,a,b,c,rfl⟩ := position z u
  have w : ¬(k=d ∨ v=2 ∨ B (S k)<v+2) :=
    fun r => h (.inr ⟨k,v,Nat.le_of_lt_succ a,b,c,rfl,r⟩)
  unfold B at *
  refine ⟨k,(v-3)/2,by omega,by omega,?_⟩
  unfold alpha beta pt A B
  omega

theorem earlier_slot (a : j< i) (b : t≤B (S j)+1) (u : 2≤x) :
    pt S j t<pt S i x := by
  have h : pt S j t≤tip S (j+1) := by
    rw [tip_eq,successor,pt];omega
  have e := h.trans (tip_mon (show j+1≤ i from a))
  rw [tip_eq] at e;unfold pt at e ⊢;omega

theorem slot_before (p : pt S i t≤pt S j x) (w : 2≤t) (b : x≤B (S j)+1) :
    i<j ∨ (i=j ∧ t≤x) := by
  rcases lt_trichotomy i j with u|rfl|u
  · exact .inl u
  · exact .inr ⟨rfl,Nat.le_of_add_le_add_left p⟩
  exact ((earlier_slot u b w).not_ge p).elim

theorem small_slot (l : i≤d) (a : t≤B (S i)+1) :
    pt S i t≤tip S (d+1) := by
  refine le_trans ?_ (tip_mon (Nat.succ_le_succ l))
  change pt S i t≤guard S i
  rw [guard_eq];exact pt_mon a

structure Stable (S T C D₀ : Sizes) (d : ℕ) : Prop extends Widen S T C D₀ (d+1) where
  pos : ∀ i, i≤d → 0<C i
  last : D₀ d=0

namespace Stable
variable (h : Stable S T C D₀ d)
local notation "L" => weave S C D₀ (d+1)
include h

theorem push (a : Anchor S d x) : Anchor T d (L x) := by
  rcases a with rfl|⟨i,t,u,b,c,rfl,g⟩
  · exact .inl (weave_early le_rfl)
  have lt := Nat.lt_succ_of_le u
  let v := liftAt (B (C i)) (2*D₀ i) t
  have size := h.height i lt
  have low := h.pos i u
  have fit := h.fits i lt
  have f : 0<D₀ i → C i≤S i := fit
  have kk : D₀ i=0 ∨ C i≤S i :=
    (Nat.eq_zero_or_pos _).imp_right f
  refine .inr ⟨i,v,u,?_,?_,h.local_point lt c,?_⟩
  · unfold v liftAt B;split <;> omega
  · unfold v liftAt B at *;split <;> omega
  unfold v liftAt B at *
  split <;> omega

theorem unchanged (a : Anchor S d x) : (L).inc (x-1)=0 := by
  rcases a with rfl|⟨i,t,u,b,c,rfl,g⟩
  · rw [Warp.inc,weave_early (by decide),weave_early (by decide)]
  have r := h.pos i u
  have z : D₀ i=0 ∨ C i≤S i := (Nat.eq_zero_or_pos _).imp_right
    (h.fits i (Nat.lt_succ_of_le u))
  rw [show pt S i t-1=pt S i (t-1) by unfold pt;omega,
    h.increment (Nat.lt_succ_of_le u) (by omega),more]
  have q := h.last
  rcases g with rfl|g
  · rw [q];simp
  unfold B at *
  split <;> omega

theorem pull (a : Spare T d x)
    (skipGrowing : ∀ i, i<d → 0<D₀ i → C i=S i → guard T i≤x) :
    ∃ y, Spare S d y ∧ L y=x := by
  rcases a with rfl|⟨i,t,u,b,c,rfl,g⟩
  · exact ⟨1,.inl rfl,weave_early le_rfl⟩
  have l := Nat.lt_succ_of_le u
  have e := h.height i l
  have v := h.pos i u
  by_cases z : D₀ i=0
  · have same : T i=S i := by omega
    rw [same] at c g
    refine ⟨_,.inr ⟨i,t,u,b,c,rfl,g⟩,?_⟩
    rw [h.local_point l c,z,Nat.mul_zero,lift_nil]
  have m := Nat.pos_of_ne_zero z
  have w := h.fits i l m
  have neq : i≠d := by rintro rfl;exact z h.last
  rcases g.resolve_left neq with rfl|last
  · have ax : 2≤B (S i)+1 := by unfold B;omega
    refine ⟨_,.inr ⟨i,2,u,le_rfl,ax,rfl,.inr (.inl rfl)⟩,?_⟩
    rw [h.local_point l ax,lift_low (by unfold B;omega)]
  have q : C i=S i → B (T i)+1≤t := by
    intro f
    have le := skipGrowing i (by omega) m f
    rw [guard_eq] at le
    exact Nat.le_of_add_le_add_left le
  let y := t-2*D₀ i
  have law : 2≤y ∧ y≤B (S i)+1 ∧ B (S i)<y+2 ∧ B (C i)≤y ∧ y+2*D₀ i=t := by
    unfold y B at *;omega
  obtain ⟨u0,u1,u2,u3,u4⟩ := law
  refine ⟨_,.inr ⟨i,y,u,u0,u1,rfl,.inr (.inr u2)⟩,?_⟩
  rw [h.local_point l u1,lift_high u3,u4]

end Stable
end YNext.Tower
