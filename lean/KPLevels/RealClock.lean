import Strong.Theory

/-! A second, more general version of low-type transfinite
recursion. Both the domain and the relation of the clock are
families. Every existing nonempty family restricted to the domain
must have a least point. A row is a family, parameterized by the
current real. The family in slot 0 is exactly the earlier table. -/
namespace GapStudy.RealClock
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open GapStudy.GapNext
noncomputable section
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}
variable (B : Local.Ground M)

def Clock (I E : M.F) :=
  (∀i, M.upper i I → ¬B.edge E i i) ∧
  (∀i j k, M.upper i I → M.upper j I → M.upper k I →
    B.edge E i j → B.edge E j k → B.edge E i k) ∧
  (∀i j, M.upper i I → M.upper j I → B.edge E i j ∨ i=j ∨ B.edge E j i) ∧
  ∀Z : M.F, (∃i, M.upper i I ∧ M.upper i Z) →
    ∃i, M.upper i I ∧ M.upper i Z ∧
      ∀j, M.upper j I → B.edge E j i → ¬M.upper j Z

def Restricts (I E F : M.F) (i : M.R) (G : M.F) :=
  ∀z, M.upper z G ↔ M.upper z F ∧
    ∃j, M.upper j I ∧ B.edge E j i ∧ ∃x, B.pair j x=z

def input (ρ : ThreeSort.Env M) (i x : M.R) (g : M.F) :=
  ((ρ.top g).bind .real i).bind .real x

def Solution (I E : M.F) (p : Low) (ρ : ThreeSort.Env M) (F : M.F) :=
  ∀i, M.upper i I → ∃G, Restricts B I E F i G ∧
    ∀x, B.edge F i x ↔ p.eval (input ρ i x G)

def Scheme :=
  ∀I E, Clock B I E → ∀p ρ, ∃F, Solution B I E p ρ F

namespace Syntax
open Weak.Syntax (ex ex_eval alt alt_eval tagGuard tags skip)
open Strong.Syntax (pair pair_eval)

def edge (e x y : ℕ) : Low :=
  ex .real (.and (pair (x+1) (y+1) 0) (.elem 0 e))

theorem edge_eval (e x y : ℕ) (ρ : ThreeSort.Env M) (u : ρ.n 0=B.zero) (v : ρ.n 1=B.one) :
    (edge e x y).eval ρ ↔ B.edge (ρ.f e) (ρ.r x) (ρ.r y) := by
  rw [edge,ex_eval]
  refine Iff.trans (b:=∃z, B.pair (ρ.r x) (ρ.r y)=z ∧ M.upper z (ρ.f e))
    (exists_congr fun z => and_congr (pair_eval B _ _ _ (ρ.bind .real z) u v) Iff.rfl) ?_
  exact ⟨by rintro ⟨_,rfl,t⟩;exact t,fun k => ⟨_,rfl,k⟩⟩

def order : Low :=
  .and (.all .real ((Low.elem 0 0).imp (.neg (edge 1 0 0))))
   (.and (.all .real (.all .real (.all .real
      ((Low.elem 2 0).imp ((Low.elem 1 0).imp ((Low.elem 0 0).imp
        ((edge 1 2 1).imp ((edge 1 1 0).imp (edge 1 2 0)))))))))
    (.all .real (.all .real ((Low.elem 1 0).imp ((Low.elem 0 0).imp
      (alt (edge 1 1 0) (alt (.realEq 1 0) (edge 1 0 1))))))))

def minimum : Low :=
  (ex .real (.and (.elem 0 1) (.elem 0 0))).imp
    (ex .real (.and (.elem 0 1) (.and (.elem 0 0)
      (.all .real ((Low.elem 0 1).imp ((edge 2 0 1).imp (.neg (.elem 0 0))))))))

def clock : Full := .and (.low order) (.allF (.low minimum))

theorem clock_eval (ρ : ThreeSort.Env M) (u : ρ.n 0=B.zero) (v : ρ.n 1=B.one) :
    clock.eval ρ ↔ Clock B (ρ.f 0) (ρ.f 1) := by
  simp (disch:=first | exact u | exact v) only [clock,order,minimum,Full.eval,Low.eval,Low.imp_eval,
    Low.realEq_eval,ex_eval,alt_eval,edge_eval B,Env.bind,cons,Env.top]
  exact ⟨fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c⟩,d⟩⟩

def cut : Low :=
  .all .real ((Low.elem 0 0).iff (.and (.elem 0 1)
    (ex .real (.and (.elem 0 2) (.and (edge 3 0 2) (ex .real (pair 1 0 2)))))))

def body (p : Low) := (p.renameN (·+2)).rename (skip 3)
def solve (p : Low) : Full := Full.exF (.all .real (.neg (.and (.low (.elem 0 1))
  (.neg (.exF (.and (.low cut) (.low (.all .real ((edge 1 1 0).iff (body p))))))))))
def axiomFor (p : Low) : Full :=
  .neg (.and (.and (.low tagGuard) clock) (.neg (solve p)))

def tail (ρ : ThreeSort.Env M) : ThreeSort.Env M :=
  ⟨fun i => ρ.n (i+2),ρ.r,fun i => ρ.f (i+2)⟩

def atRow (ρ : ThreeSort.Env M) (F : M.F) (i : M.R) (G : M.F) :=
  ((ρ.top F).bind .real i).top G

theorem cut_eval (ρ : ThreeSort.Env M) (F : M.F) (i : M.R) (G : M.F)
    (u : ρ.n 0=B.zero) (v : ρ.n 1=B.one) :
    cut.eval (atRow ρ F i G) ↔ Restricts B (ρ.f 0) (ρ.f 1) F i G := by
  refine forall_congr' fun z => (Low.iff_eval _ _ _).trans (iff_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [ex_eval]
  refine exists_congr fun j => and_congr Iff.rfl ?_
  let w := ((atRow ρ F i G).bind .real z).bind .real j
  exact and_congr (edge_eval B _ _ _ w u v) ((ex_eval _ _ _).trans
    (exists_congr fun x => pair_eval B 1 0 2 (w.bind .real x) u v))

theorem body_eval (p : Low) (ρ : ThreeSort.Env M) (F : M.F) (i : M.R) (G : M.F) (x : M.R) :
    (body p).eval ((atRow ρ F i G).bind .real x) ↔ p.eval (input (tail ρ) i x G) := by
  rw [body,Low.rename_eval,Low.renameN_eval]
  have eq : ((((atRow ρ F i G).bind .real x).pull (skip 3)).pullN (·+2)) =
      input (tail ρ) i x G := by
    change ThreeSort.Env.mk _ _ _ = ThreeSort.Env.mk _ _ _
    congr 1
    funext j;cases j <;> rfl
  rw [eq]

theorem solve_eval (p : Low) (ρ : ThreeSort.Env M) (u : ρ.n 0=B.zero) (v : ρ.n 1=B.one) :
    (solve p).eval ρ ↔ ∃ F, Solution B (ρ.f 0) (ρ.f 1) p (tail ρ) F := by
  rw [solve,Full.exF_eval]
  refine exists_congr fun F => forall_congr' fun i => ?_
  simp only [Full.eval,not_and,not_not,Full.exF_eval]
  refine imp_congr_right fun _ => exists_congr fun G =>
    and_congr (cut_eval B ρ F i G u v) (forall_congr' fun x => ?_)
  exact (Low.iff_eval _ _ _).trans (iff_congr
    (edge_eval B 1 1 0 ((atRow ρ F i G).bind .real x) u v) (body_eval p ρ F i G x))

theorem axiom_eval (p : Low) (ρ : ThreeSort.Env M) :
    (axiomFor p).eval ρ ↔ (ρ.n 0=B.zero → ρ.n 1=B.one → Clock B (ρ.f 0) (ρ.f 1) →
      ∃F, Solution B (ρ.f 0) (ρ.f 1) p (tail ρ) F) := by
  simp only [axiomFor,Full.eval,tags B,not_and,not_not,and_imp]
  refine imp_congr_right fun u => imp_congr_right fun v =>
    imp_congr (clock_eval B ρ u v) (solve_eval B p ρ u v)

theorem all_iff :
    (∀p, ∀ρ : ThreeSort.Env M, (axiomFor p).eval ρ) ↔ Scheme B := by
  constructor
  · intro h I E k p ρ
    let t : ThreeSort.Env M := ⟨cons (cons ρ.n B.one) B.zero,ρ.r,cons (cons ρ.f E) I⟩
    exact (axiom_eval B p t).mp (h p t) rfl rfl k
  intro h p ρ
  exact (axiom_eval B p ρ).mpr fun _ _ l => h _ _ l p _

#print axioms all_iff
end Syntax
end
end GapStudy.RealClock
