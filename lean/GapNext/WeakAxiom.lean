import GapNext.WeakCodes

/-! The weak axiom quantifies over one real domain and one real
relation, interpreted on numbers. A single family encodes the entire
answer. At each stage a separate family gives exactly the restriction
to earlier indices. Arbitrary parameters of all types are allowed. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

variable (B : Local.Ground M)

def Clock (I E : M.R) :=
  (∀ i, M.lower i I → ¬ Before B E i i) ∧
  (∀ i j k, M.lower i I → M.lower j I → M.lower k I →
    Before B E i j → Before B E j k → Before B E i k) ∧
  (∀ i j, M.lower i I → M.lower j I → Before B E i j ∨ i=j ∨ Before B E j i) ∧
  ∀ Z : M.R, (∃ i, M.lower i I ∧ M.lower i Z) →
    ∃ i, M.lower i I ∧ M.lower i Z ∧ ∀ j, M.lower j I → Before B E j i → ¬ M.lower j Z

def Restricts (I E : M.R) (F : M.F) (i : M.N) (G : M.F) :=
  ∀ z, M.upper z G ↔ M.upper z F ∧
    ∃ j, M.lower j I ∧ Before B E j i ∧ ∃ x, address B j x=z

def input (ρ : ThreeSort.Env M) (i : M.N) (x : M.R) (g : M.F) :=
  ((ρ.top g).bind .num i).bind .real x

def Solution (I E : M.R) (p : Low) (ρ : ThreeSort.Env M) (F : M.F) :=
  ∀ i, M.lower i I → ∃ G, Restricts B I E F i G ∧
    ∀ x, Bit B F i x ↔ p.eval (input ρ i x G)

def Scheme :=
  ∀ (I E : M.R), Clock B I E →
  ∀ (p : Low) (ρ : ThreeSort.Env M), ∃ F, Solution B I E p ρ F

namespace Syntax

def clock : Low :=
  .and (.all .num ((Low.mem 0 0).imp (.neg (edge 1 0 0))))
   (.and (.all .num (.all .num (.all .num
      ((Low.mem 2 0).imp ((Low.mem 1 0).imp ((Low.mem 0 0).imp
        ((edge 1 2 1).imp ((edge 1 1 0).imp (edge 1 2 0)))))))))
    (.and (.all .num (.all .num ((Low.mem 1 0).imp ((Low.mem 0 0).imp
      (alt (edge 1 1 0) (alt (.eq 1 0) (edge 1 0 1)))))))
      (.all .real ((ex .num (.and (.mem 0 1) (.mem 0 0))).imp
        (ex .num (.and (.mem 0 1) (.and (.mem 0 0)
          (.all .num ((Low.mem 0 1).imp ((edge 2 0 1).imp (.neg (.mem 0 0))))))))))))

theorem clock_eval (ρ : ThreeSort.Env M) :
    clock.eval ρ ↔ Clock B (ρ.r 0) (ρ.r 1) := by
  simp only [clock,Low.eval,Low.imp_eval,ex_eval,edge_eval B,alt_eval,Env.bind,cons]
  rfl

/-- At the root, n₀ and n₁ name 0 and 1. Under the stage binder
n₀ is the current number. Under the predecessor binder it is j. -/
def tagGuard : Low := .and (.rel Raw.zeroIndex 0 0) (.rel Raw.succIndex 0 1)

theorem tags (ρ : ThreeSort.Env M) :
    tagGuard.eval ρ ↔ ρ.n 0=B.zero ∧ ρ.n 1=B.one := by
  simp only [tagGuard,Low.eval,B.ar.raw.zero_graph,B.ar.raw.succ_graph]
  exact and_congr_right fun e => by rw [e]

def prefixAx : Low :=
  .all .real ((Low.elem 0 0).iff (.and (.elem 0 1)
    (ex .num (.and (.mem 0 1) (.and (edge 2 0 1) (ex .real (tagged 2 3 0 0 1)))))))

def skip (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => i+1+k

def body (p : Low) := ((p.renameN (skip 2)).renameR (skip 2)).rename (skip 1)
def solve (p : Low) := Full.exF (.all .num (.neg (.and (.low (.mem 0 0))
  (.neg (.exF (.and (.low prefixAx)
    (.low (.all .real ((taggedBit 1 2 0 0 1).iff (body p))))))))))
def axiomFor (p : Low) : Full :=
  .neg (.and (.low (.and tagGuard clock)) (.neg (solve p)))

def tail (ρ : ThreeSort.Env M) : ThreeSort.Env M :=
  ⟨fun i => ρ.n (i+2),fun i => ρ.r (i+2),ρ.f⟩

def atRow (ρ : ThreeSort.Env M) (F : M.F) (i : M.N) (G : M.F) :=
  ((ρ.top F).bind .num i).top G

theorem prefix_eval (ρ : ThreeSort.Env M) (F : M.F) (i : M.N) (G : M.F)
    (u : ρ.n 0=B.zero) (v : ρ.n 1=B.one) :
    prefixAx.eval (atRow ρ F i G) ↔ Restricts B (ρ.r 0) (ρ.r 1) F i G := by
  refine forall_congr' fun z => (Low.iff_eval _ _ _).trans (iff_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [ex_eval]
  refine exists_congr fun j => and_congr Iff.rfl ?_
  rw [Low.eval,edge_eval B,ex_eval]
  refine and_congr Iff.rfl (exists_congr fun x => ?_)
  exact tagged_eval B _ _ _ _ _ (((atRow ρ F i G).bind .real z).bind .num j |>.bind .real x) u v

theorem body_eval (p : Low) (ρ : ThreeSort.Env M) (F : M.F) (i : M.N) (G : M.F) (x : M.R) :
    (body p).eval ((atRow ρ F i G).bind .real x) ↔ p.eval (input (tail ρ) i x G) := by
  rw [body,Low.rename_eval,Low.renameR_eval,Low.renameN_eval]
  have eq : ((((atRow ρ F i G).bind .real x).pull (skip 1)).pullR (skip 2)).pullN (skip 2) =
      input (tail ρ) i x G := by
    change ThreeSort.Env.mk _ _ _ = ThreeSort.Env.mk _ _ _
    congr 1 <;> funext j <;> cases j <;> rfl
  rw [eq]

theorem solve_eval (p : Low) (ρ : ThreeSort.Env M) (u : ρ.n 0=B.zero) (v : ρ.n 1=B.one) :
    (solve p).eval ρ ↔ ∃ F, Solution B (ρ.r 0) (ρ.r 1) p (tail ρ) F := by
  rw [solve,Full.exF_eval]
  refine exists_congr fun F => forall_congr' fun i => ?_
  simp only [Full.eval,not_and,not_not,Full.exF_eval]
  refine imp_congr_right fun _ => exists_congr fun G =>
    and_congr (prefix_eval B ρ F i G u v) (forall_congr' fun x => ?_)
  exact (Low.iff_eval _ _ _).trans (iff_congr
    (taggedBit_eval B 1 2 0 0 1 ((atRow ρ F i G).bind .real x) u v) (body_eval p ρ F i G x))

theorem axiom_eval (p : Low) (ρ : ThreeSort.Env M) :
    (axiomFor p).eval ρ ↔ (ρ.n 0=B.zero → ρ.n 1=B.one → Clock B (ρ.r 0) (ρ.r 1) →
      ∃ F, Solution B (ρ.r 0) (ρ.r 1) p (tail ρ) F) := by
  simp only [axiomFor,Full.eval,Low.eval,tags B,clock_eval B,not_and,not_not,and_imp]
  exact imp_congr_right fun u => imp_congr_right fun v => imp_congr_right fun _ => solve_eval B p ρ u v

theorem all_iff :
    (∀ p, ∀ ρ : ThreeSort.Env M, (axiomFor p).eval ρ) ↔ Scheme B := by
  constructor
  · intro s I E h p ρ
    let w : ThreeSort.Env M :=
      ⟨cons (cons ρ.n B.one) B.zero,cons (cons ρ.r E) I,ρ.f⟩
    exact (axiom_eval B p w).mp (s p w) rfl rfl h
  intro s p ρ
  exact (axiom_eval B p ρ).mpr fun _ _ h => s _ _ h p _

end Syntax
#print axioms Syntax.clock_eval
#print axioms Syntax.body_eval
#print axioms Syntax.all_iff
end GapStudy.GapNext.Weak

