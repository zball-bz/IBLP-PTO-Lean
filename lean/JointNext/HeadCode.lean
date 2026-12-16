import Joint.Low
import ZThree.BaseSpectrum
import OneYTruth.Gap.HeadBackground

/-! Ordinary second-order formulas inside the old membership structure.
Variable 1 holds omega and variable 2 never occurs free. -/
namespace GapStudy.Joint.Old
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open OmegaY.PTO.Gap Reduct Thin

def depth : Formula → ℕ
  | .neg p => depth p
  | .and p q => max (depth p) (depth q)
  | .ex _ p | .exSet _ p => depth p + 1
  | _ => 0

def sub (i : ℕ) := Formula.all 2 (.imp (bel 2 i) (bel 2 1))

def render (f g : ℕ → ℕ) : Formula → Formula
  | .eq i j => .eq (f i) (f j)
  | .mem i j => bel (f i) (g j)
  | .rel k i j => (BareRun.formula k).form 1 (f i) (f j)
  | .neg p => .neg (render f g p)
  | .and p q => .and (render f g p) (render f g q)
  | .ex i p => .ex (depth p+3) (.and (bel (depth p+3) 1) (render (update f i (depth p+3)) g p))
  | .exSet i p => .ex (depth p+3) (.and (sub (depth p+3)) (render f (update g i (depth p+3)) p))

theorem pure (p : Formula) (f g : ℕ → ℕ) : Matrix false (render f g p) := by
  induction p generalizing f g with
  | eq => exact .eq _ _
  | mem => exact .mem _ _
  | rel k => exact (BareRun.formula k).small _ _ _
  | neg _ ih => exact .neg (ih _ _)
  | and _ _ ih jh => exact .both (ih _ _) (jh _ _)
  | ex _ _ ih => exact .exists' _ rfl (.both (.mem _ _) (ih _ _))
  | exSet _ _ ih =>
    exact .exists' _ rfl (.both (Val.all_matrix _ (.neg (.both (.mem _ _) (.neg (.mem _ _))))) (ih _ _))

def Space (d : ℕ) (f : ℕ → ℕ) := ∀ i, f i = 0 ∨ d+3 ≤ f i
variable {d b : ℕ} {f g : ℕ → ℕ}

theorem Space.more (h : Space d f) (e : b ≤ d) : Space b f := by
  intro i
  have := h i
  omega

theorem Space.move (h : Space (d+1) f) (i : ℕ) : Space d (update f i (d+3)) := by
  intro j
  by_cases e : j=i
  · rw [e,update_self]
    exact .inr le_rfl
  rw [update_of_ne e]
  exact h.more (Nat.le_succ _) j

theorem Space.spare (h : Space d f) (i : ℕ) : 2 ≠ f i := by have := h i;omega
theorem Space.skip (h : Space (d+1) f) (i : ℕ) : f i ≠ d+3 := by have := h i;omega

theorem fresh (p : Formula) (h : Space (depth p) f) (s : Space (depth p) g) :
    ¬(render f g p).free false 2 := by
  induction p generalizing f g with
  | eq i j | mem i j =>
    have := h.spare i
    have := h.spare j
    have := s.spare j
    simp only [render,bel,free]
    grind
  | rel k i j =>
    intro a
    rcases (BareRun.formula k).slots _ _ _ _ a with e|e|e
    · contradiction
    · exact h.spare _ e
    exact h.spare _ e
  | neg _ ih => exact ih h s
  | and p q ih jh =>
    rw [depth] at h s
    exact fun a => Or.elim a (ih (h.more (Nat.le_max_left _ _)) (s.more (Nat.le_max_left _ _)))
      (jh (h.more (Nat.le_max_right _ _)) (s.more (Nat.le_max_right _ _)))
  | ex i p ih =>
    rw [depth] at h s
    intro a
    rcases a.2 with b|b
    · simp only [bel,free] at b
      omega
    exact ih (h.move i) (s.more (Nat.le_succ _)) b
  | exSet i p ih =>
    rw [depth] at h s
    intro a
    rcases a.2 with b|b
    · exact b.1 rfl rfl
    exact ih (h.more (Nat.le_succ _)) (s.move i) b

variable {U : Type} {V : ℕ → U → U → Prop} (H : HeadData V)
open OldInduction (old)
open NatPlus (wObj)

def RealName (r : Old V) : Prop := ∀ u, Mem (part V) u r → Mem (part V) u (wObj H)
def readR (r : Old V) : Num V → Prop := fun n => Mem (part V) (old H n) r
def sets (A : Num V → Prop) := ∃ r, RealName H r ∧ readR H r = A

theorem sub_real (σ : ℕ → Old V) (z : ℕ → Old V → Prop) (k : ℕ) (u : σ 1 = wObj H) :
    (sub (k+3)).Real (part V) (fun _ => True) σ z ↔ RealName H (σ (k+3)) := by
  simp (disch:=omega) only [sub,real_all,real_imp,bel,Real,update_of_ne,update_self,u,RealName,Mem]

structure Fits (f g : ℕ → ℕ) (σ : ℕ → Old V) (ρ : ℕ → Num V) (η : ℕ → Num V → Prop) : Prop where
  w : σ 1 = wObj H
  num (i) : σ (f i) = old H (ρ i)
  real (i) : RealName H (σ (g i))
  eqn (i) : readR H (σ (g i)) = η i

end GapStudy.Joint.Old
