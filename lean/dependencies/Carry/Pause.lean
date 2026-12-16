import Carry.Stabilize

/-! Insert any prescribed number of strict trims at a block discarded
by the simulated move. The calculation will absorb a factor omega on
the left of the fixed-width geometric rank. -/
namespace OneY.PairPTO.Window.Relax.Pause
open Neighbour (S S_lt S_le S_width S_old SP Track Good)
open Price (old)
variable {r n m H k p c u x y j : ℕ} {D E F T : Scores}

def Pad (n : ℕ) (E : Scores) := ∀ ⦃x⦄, x<n → 0<E 0 (S x) (S x+1)

structure Map (r n : ℕ) (D E : Scores) : Prop extends Track r n D E where
  pad : Pad n E

theorem beginAt (r H n : ℕ) : Map (r+1) n (Cap.seed (r+1) H) (Cap.seed (r+1) H) := by
  refine ⟨⟨Neighbour.cap_good ..,Neighbour.cap_good ..,?_,?_⟩,?_⟩
  · intro i hi
    have e : Cap.seed (r+1) H i=Scores.initial i := by
      funext x y;simp [Cap.seed,hi,Scores.initial]
    rw [e];exact (Neighbour.initial (r+1) n).bands hi
  · intro x y xy yn
    simp only [Cap.seed,if_neg (Nat.lt_irrefl _)]
    rw [if_congr (show S x=S y ↔ x=y by unfold S;omega) rfl rfl]
    unfold S;omega
  intro x xn;simp [Cap.seed]

theorem Pad.keep (a : Pad n E) (cu : c<u) (un : u<n) :
    Pad (n+(u-c)) (update r E (S c) (S u) k p) := by
  intro x xn
  by_cases l : x<u
  · rw [Relax.keep (S_lt.mpr cu) (by unfold S;omega : S x+1<S u)]
    exact a (l.trans un)
  obtain ⟨b,bn,rfl⟩ := (Neighbour.splitPoint cu un xn).resolve_left (by omega)
  rw [← S_old cu (Nat.le_refl 1),←SP cu]
  exact old_positive (S_lt.mpr cu) (Nat.le_succ _) (a bn)

theorem Map.more (h : Map r n D E) (p : Neighbour.Extend r n D m F) :
    ∃ A, Kept r (S n) E (S m) A ∧ Map r m F A := by
  induction p with
  | refl => exact ⟨_,.refl,h⟩
  | @more m F c u k p _ cu un kr v e ih =>
    obtain ⟨A,t,w⟩ := ih
    obtain ⟨q,a,b,f,d⟩ := w.toTrack.pay cu un kr v e
    have z := Kept.step t (S_lt.mpr cu) (S_lt.mpr un) (Nat.lt_succ_of_le kr) a b
    rw [S_width _ _ _ cu] at z
    exact ⟨_,z,w.toTrack.next cu un kr v a f d,w.pad.keep cu un⟩

theorem Map.trim (h : Map r n D E) (l : m≤n) : Map r m D E :=
  ⟨h.toTrack.trim l,fun _ e => h.pad (e.trans_le l)⟩

theorem Map.frame (h : Map r n D E) (g : Good r (S n) F)
    (e : ∀ i x y, y<S n → F i x y=E i x y) : Map r n D F := by
  refine ⟨⟨h.src,g,?_,?_⟩,?_⟩
  · intro i hi
    have o := h.bands hi
    refine ⟨?_,?_,?_,?_⟩
    · intro x b;rw [e _ _ _ (S_lt.mpr b)];exact o.pin b
    · intro x y xy b;rw [e _ _ _ (S_lt.mpr b)];exact o.pos xy b
    · intro x y t xy b;rw [e _ _ _ (S_lt.mpr b)];exact o.pair xy b
    intro a x y t ax xy b;rw [e _ _ _ (S_lt.mpr b)];exact o.read ax xy b
  · intro x y xy b;rw [e _ _ _ (S_lt.mpr b)];exact h.last xy b
  intro x b;rw [e _ _ _ (by unfold S;omega)];exact h.pad b

theorem stretch (h : Good r n D) (l : m≤x) (un : x+1<n) (g : 0<D 0 x (x+1))
    (p : D 0 0 x=1) (z : 0<x) (j : ℕ) :
    ∃ F, Kept r n D (n+j) F ∧ Good r (n+j) F ∧ (∀ i a b, b<m → F i a b=D i a b) ∧
      0<F 0 (x+j) (x+j+1) ∧ F 0 0 (x+j)=1 := by
  induction j with
  | zero => exact ⟨_,.refl,h,by intros;rfl,g,p⟩
  | succ j ih =>
    obtain ⟨F,k,w,e,s,t⟩ := ih
    have ok : Legal r F 0 0 (x+j) := Or.inr ⟨Nat.zero_le _,t⟩
    have cu := Nat.lt_succ_self (x+j)
    have nu : x+j+1<n+j := by omega
    have a := Kept.step k cu nu (Nat.zero_lt_succ r) s ok
    have b := w.next cu nu (Nat.zero_le r) s
    have p0 := old_positive (r:=r) (D:=F) (k:=0) (j:=0) cu cu.le s
    rw [Price.old_cut cu,Price.old_of_ge cu.le,show x+j+1-(x+j)=1 by omega] at p0
    have p1 := old_positive (r:=r) (D:=F) (k:=0) (j:=0) cu (Nat.zero_le (x+j))
      (show 0<F 0 0 (x+j) by omega)
    rw [Price.old_of_lt (by omega : 0<x+j),Price.old_cut cu] at p1
    rw [show x+j+1-(x+j)=1 by omega] at a b
    have eq := b.1 (Nat.zero_le _) (Nat.zero_le (x+j+1)) (by omega)
    refine ⟨_,a,b,?_,p0,le_antisymm eq p1⟩
    intro i a v vm
    exact (Relax.keep cu (show v<x+j+1 by omega)).trans (e _ _ _ vm)

#print axioms Map.more
#print axioms stretch
end OneY.PairPTO.Window.Relax.Pause
