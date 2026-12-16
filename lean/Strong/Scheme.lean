import Strong.Syntax

namespace GapStudy.GapNext.Strong
open ThreeSort ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open Weak (Before)
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}


namespace Syntax
open Weak.Syntax (clock ex ex_eval clock_eval tagGuard tags skip)
variable (B : Local.Ground M)

def prefixAx : Low := .all .real ((Low.elem 0 0).iff (.and (.elem 0 1)
  (ex .real (ex .real (.and (.and Weak.Syntax.clock (cut 0 1 3 4)) (ex .real (label 1 2 0 3)))))))

def bit : Low := ex .real (.and (label 2 3 1 0) (.elem 0 1))

def body (p : Low) := (p.renameN (·+2)).rename (skip 1)

def solve (p : Low) : Full := Full.exF (.all .real (.all .real
  (.neg (.and (.low Weak.Syntax.clock) (.neg (.exF (.and (.low prefixAx)
    (.low (.all .real (bit.iff (body p)))))))))))

def axiomFor (p : Low) : Full := .neg (.and (.low tagGuard) (.neg (solve p)))

def tail (ρ : ThreeSort.Env M) : ThreeSort.Env M := ⟨fun i => ρ.n (i+2),ρ.r,ρ.f⟩
def row (ρ : ThreeSort.Env M) (F : M.F) (I E : M.R) (G : M.F) :=
  ((((ρ.top F).bind .real E).bind .real I).top G)

theorem prefix_eval (ρ : ThreeSort.Env M) (F : M.F) (J L : M.R) (G : M.F)
    (a : ρ.n 0=B.zero) (b : ρ.n 1=B.one) :
    prefixAx.eval (row ρ F J L G) ↔ Restricts B F J L G := by
  refine forall_congr' fun z => (Low.iff_eval _ _ _).trans (iff_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [ex_eval]
  let w := (row ρ F J L G).bind .real z
  have f (E I : M.R) :
      (Low.and (.and Weak.Syntax.clock (cut 0 1 3 4)) (ex .real (label 1 2 0 3))).eval
        ((w.bind .real E).bind .real I) ↔
      Earlier B I E J L ∧ ∃ x, address B I E x=z := by
    rw [Low.eval,Low.eval,clock_eval B,cut_eval B,ex_eval]
    exact and_congr Iff.rfl (exists_congr fun x => label_eval B 1 2 0 3
      (((w.bind .real E).bind .real I).bind .real x) a b)
  rw [exists_comm]
  refine exists_congr fun E => ?_
  rw [ex_eval]
  exact exists_congr (f E)

theorem bit_eval (ρ : ThreeSort.Env M) (F : M.F) (I E : M.R) (G : M.F) (x : M.R)
    (a : ρ.n 0=B.zero) (b : ρ.n 1=B.one) :
    bit.eval ((row ρ F I E G).bind .real x) ↔ Bit B F I E x := by
  rw [bit,ex_eval]
  have r (z : M.R) := label_eval B 2 3 1 0
    (((row ρ F I E G).bind .real x).bind .real z) a b
  exact (exists_congr fun z => and_congr (r z) Iff.rfl).trans
    ⟨fun ⟨z,h,m⟩ => by unfold Bit;rw [show address B I E x=z from h];exact m,
      fun h => ⟨_,rfl,h⟩⟩

theorem body_eval (p : Low) (ρ : ThreeSort.Env M) (F : M.F) (I E : M.R)
    (G : M.F) (x : M.R) :
    (body p).eval ((row ρ F I E G).bind .real x) ↔ p.eval (input (tail ρ) I E x G) := by
  rw [body,Low.rename_eval,Low.renameN_eval]
  have e : ((((row ρ F I E G).bind .real x).pull (skip 1)).pullN (·+2)) =
      input (tail ρ) I E x G := by
    change ThreeSort.Env.mk _ _ _ = ThreeSort.Env.mk _ _ _
    congr 1
    funext i;cases i <;> rfl
  rw [e]

theorem solve_eval (p : Low) (ρ : ThreeSort.Env M)
    (a : ρ.n 0=B.zero) (b : ρ.n 1=B.one) :
    (solve p).eval ρ ↔ ∃ F, Solution B p (tail ρ) F := by
  rw [solve,Full.exF_eval]
  refine exists_congr fun F => ?_
  unfold Solution
  rw [show (∀ I E, Weak.Clock B I E → ∃ G, Restricts B F I E G ∧
      ∀ x, Bit B F I E x ↔ p.eval (input (tail ρ) I E x G)) ↔ _ from forall_comm]
  refine forall_congr' fun E => forall_congr' fun I => ?_
  simp only [Full.eval,not_and,not_not,Full.exF_eval,clock_eval B]
  refine imp_congr_right fun _ => exists_congr fun G =>
    and_congr (prefix_eval B ρ F I E G a b) (forall_congr' fun x => ?_)
  exact (Low.iff_eval _ _ _).trans (iff_congr (bit_eval B ρ F I E G x a b) (body_eval p ρ F I E G x))

theorem axiom_eval (p : Low) (ρ : ThreeSort.Env M) :
    (axiomFor p).eval ρ ↔ (ρ.n 0=B.zero → ρ.n 1=B.one →
      ∃ F, Solution B p (tail ρ) F) := by
  simp only [axiomFor,Full.eval,tags B,not_and,not_not,and_imp]
  exact imp_congr_right fun u => imp_congr_right fun v => solve_eval B p ρ u v

theorem all_iff :
    (∀ p, ∀ ρ : ThreeSort.Env M, (axiomFor p).eval ρ) ↔ Scheme B := by
  constructor
  · intro s p ρ
    let w : ThreeSort.Env M := ⟨cons (cons ρ.n B.one) B.zero,ρ.r,ρ.f⟩
    exact (axiom_eval B p w).mp (s p w) rfl rfl
  intro s p ρ
  exact (axiom_eval B p ρ).mpr fun _ _ => s p _

#print axioms all_iff
end Syntax

end GapStudy.GapNext.Strong


