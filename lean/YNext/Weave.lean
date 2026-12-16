import YNext.Layout

/-! Widen one position in each of finitely many bands. The update is
a simultaneous translation, so tests use old coordinates throughout. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g F G M N S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}


def weave (S C D₀ : Sizes) : ℕ→Warp
  | 0 => ⟨id,rfl,fun _ _ h => h⟩
  | n+1 =>
    let w := weave S C D₀ n
    ⟨fun t => w t + if pt S n (B (C n))≤t then 2*D₀ n else 0,
      by
        have p : 0<pt S n (B (C n)) := by unfold pt B;omega
        rw [w.zero,if_neg p.not_ge],
      by
        intro i j h
        have q := w.lt h
        dsimp only
        split_ifs <;> omega⟩

theorem weave_next (S C D₀ : Sizes) (n i : ℕ) :
    weave S C D₀ (n+1) i=weave S C D₀ n i+
      if pt S n (B (C n))≤ i then 2*D₀ n else 0 := by rw [weave]

theorem weave_early (h : i≤1) : weave S C D₀ n i=i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [weave_next,ih,if_neg (by unfold pt B;omega),Nat.add_zero]

theorem weave_cut (l : i≤n) (b : t≤tip S i) :
    weave S C D₀ n t=weave S C D₀ i t := by
  induction l with
  | refl => rfl
  | @step n l ih =>
    have h := b.trans (tip_mon l)
    rw [weave_next,ih,if_neg (by rw [tip_eq] at h;unfold pt B;omega),Nat.add_zero]

theorem Warp.eq {u v : Warp} (h : ∀ t, u t=v t) : u=v := by
  have e := funext h
  cases u;cases v;congr

theorem weave_same (s : Agree S M n) (c : Agree C N n) (d : Agree D₀ D₁ n) :
    weave S C D₀ n=weave M N D₁ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have f := ih (s.trim (Nat.le_succ n)) (c.trim (Nat.le_succ n)) (d.trim (Nat.le_succ n))
    apply Warp.eq
    intro t
    rw [weave_next,weave_next,f,s.pt_eq (Nat.le_succ n),c n (Nat.lt_succ_self _),d n (Nat.lt_succ_self _)]

structure Widen (S T C D₀ : Sizes) (n : ℕ) : Prop where
  height : ∀ i, i<n → T i=S i+D₀ i
  fits : ∀ i, i<n → 0<D₀ i → C i≤S i

namespace Widen
variable (h : Widen S T C D₀ n)
include h

theorem trim (l : i≤n) : Widen S T C D₀ i :=
  ⟨fun _ a => h.height _ (a.trans_le l),fun _ a => h.fits _ (a.trans_le l)⟩

theorem after (l : base S n≤t) :
    weave S C D₀ n t=base T n+(t-base S n) := by
  induction n with
  | zero => simp [weave]
  | succ n ih =>
    rw [successor] at l
    rw [weave_next,ih (h.trim (Nat.le_succ n)) (by omega),successor,successor,h.height _ (Nat.lt_succ_self _)]
    by_cases q : D₀ n=0
    · rw [q];unfold B at *;split <;> omega
    have g := B_le (h.fits _ (Nat.lt_succ_self n) (Nat.pos_of_ne_zero q))
    rw [if_pos (by unfold pt;omega)]
    unfold B at *;omega

theorem terminal (t : ℕ) :
    weave S C D₀ n (pt S n t)=pt T n t := by
  rw [pt,pt,h.after (by omega),Nat.add_sub_cancel_left]

theorem local_point (l : i<n) (u : t≤B (S i)+1) :
    weave S C D₀ n (pt S i t) =
      pt T i (liftAt (B (C i)) (2*D₀ i) t) := by
  have z : pt S i t≤tip S (i+1) := by rw [pt,tip_eq,successor];omega
  rw [weave_cut (show i+1≤n from l) z,weave_next,(h.trim l.le).terminal,
    pt,pt,pt,pt,liftAt]
  split_ifs <;> omega

theorem increment (l : i<n) (u : t≤B (S i)) :
    (weave S C D₀ n).inc (pt S i t)=more (B (C i)) (2*D₀ i) t := by
  have w := (weave S C D₀ n).step (pt S i t)
  rw [show pt S i t+1=pt S i (t+1) by rfl,h.local_point l (by omega),
      h.local_point l (by omega),lift_step] at w
  unfold pt at *
  omega

theorem address (l : i≤n) : weave S C D₀ n (tip S i)=tip T i := by
  rw [weave_cut l le_rfl];exact (h.trim l).terminal _

end Widen

def crossing (S T : Sizes) (d : ℕ) := weave S S (fun i => T i-S i) d
def Flows (S T : Sizes) (d : ℕ) := ∀ i, i<d → S i≤T i

theorem crossing_agree (s : Agree S M n) (t : Agree T N n) :
    crossing S T n=crossing M N n :=
  weave_same s s (fun i l => by rw [s i l,t i l])

namespace Flows
variable (h : Flows S T n)
include h

theorem widen : Widen S T S (fun i => T i-S i) n :=
  ⟨fun i l => by have := h i l;omega,fun _ _ _ => le_rfl⟩

theorem after (t : ℕ) :
    crossing S T n (pt S n t)=pt T n t := h.widen.terminal t

theorem local_point (l : i<n) (u : t≤B (S i)+1) :
    crossing S T n (pt S i t)=pt T i (skip (S i) (T i) t) :=
  h.widen.local_point l u

theorem guard_point (l : i≤n) :
    crossing S T n (tip S i)=tip T i := h.widen.address l

end Flows
end YNext.Tower
