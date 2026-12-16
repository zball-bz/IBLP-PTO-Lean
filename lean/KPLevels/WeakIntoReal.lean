import KPLevels.RealSolver

/-! Singleton reals present the original countable clock exactly.
The weak system and the real-clock system use the same history
address for a numeral and a payload real. -/
namespace GapStudy.RealClock
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open GapStudy.GapNext
noncomputable section
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}
open Local
open OmegaY.PTO.Gap.SetTree (Term)

structure OnNumbers (B : Local.Ground M) (I E : M.R) (A D : M.F) : Prop where
  dom : ∀x, M.upper x A ↔ ∃i, M.lower i I ∧ B.numeral i=x
  cmp : ∀i j, B.edge D (B.numeral i) (B.numeral j) ↔ Weak.Before B E i j

theorem lift_numbers (B : Local.Ground M) (I E : M.R) : ∃A D, OnNumbers B I E A D := by
  have d : Unary (M:=M) (fun x => ∃i, M.lower i I ∧ B.numeral i=x) := by
    intro X Γ x t
    refine Local.exN ?_
    intro Y Δ π m i h
    exact (Simple.mem h (.const _)).and (B.numeral_def h (m.real t))
  let R := fun x y => ∃i j, B.numeral i=x ∧ B.numeral j=y ∧ Weak.Before B E i j
  have r : Local.Binary (M:=M) R := by
    intro X Γ x y t s
    unfold R
    refine Local.exN ?_
    intro Y Δ π m i h
    refine Local.exN ?_
    intro Z Θ ρ n j q
    exact (B.numeral_def (n.num h) ((m.trans n).real t)).and
      ((B.numeral_def q ((m.trans n).real s)).and
        (B.bits (Term.const E) (n.num h) q))
  obtain ⟨A,p⟩ := unary_family (P:=fun x => ∃i, M.lower i I ∧ B.numeral i=x) B.low d
  obtain ⟨D,h⟩ := binary_family (E:=R) B r
  refine ⟨A,D,p,fun i j => (h _ _).trans ?_⟩
  constructor
  · rintro ⟨x,y,e,f,k⟩
    obtain rfl := B.numeral_inj e
    obtain rfl := B.numeral_inj f
    exact k
  exact fun k => ⟨_,_,rfl,rfl,k⟩

variable {B : Local.Ground M} {I E : M.R} {A D : M.F}

theorem OnNumbers.clock (u : OnNumbers B I E A D) (k : Weak.Clock B I E) : Clock B A D := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x t h
    obtain ⟨i,v,rfl⟩ := (u.dom _).mp t
    exact k.1 _ v ((u.cmp _ _).mp h)
  · intro x y z x0 y0 z0 h l
    obtain ⟨i,m,rfl⟩ := (u.dom _).mp x0
    obtain ⟨j,n,rfl⟩ := (u.dom _).mp y0
    obtain ⟨v,a,rfl⟩ := (u.dom _).mp z0
    exact (u.cmp _ _).mpr (k.2.1 _ _ _ m n a ((u.cmp _ _).mp h) ((u.cmp _ _).mp l))
  · intro x y x0 y0
    obtain ⟨i,m,rfl⟩ := (u.dom _).mp x0
    obtain ⟨j,n,rfl⟩ := (u.dom _).mp y0
    exact (k.2.2.1 _ _ m n).imp (u.cmp _ _).mpr
      (fun k => k.imp (congrArg B.numeral) (u.cmp _ _).mpr)
  rintro Z ⟨x,m,t⟩
  obtain ⟨i,l,rfl⟩ := (u.dom _).mp m
  have q : Simple (numCtx M) (fun i => M.upper (B.numeral i) Z) := by
    have d : Simple (numCtx M) (fun i => ∃x, B.numeral i=x ∧ M.upper x Z) := by
      refine Local.exR ?_
      intro X Γ π n x y
      exact (B.numeral_def (n.num (numId M)) y).and (Simple.elem y (.const _))
    exact d.congr fun _ => by simp
  obtain ⟨z,r⟩ := q.realizeN B.low
  obtain ⟨j,w,h,f⟩ := k.2.2.2 z ⟨i,l,(r _).mpr t⟩
  refine ⟨_,(u.dom _).mpr ⟨j,w,rfl⟩,(r _).mp h,?_⟩
  intro y n e p
  obtain ⟨a,b,rfl⟩ := (u.dom _).mp n
  exact f a b ((u.cmp _ _).mp e) ((r _).mpr p)

theorem OnNumbers.cut (u : OnNumbers B I E A D) {F G : M.F} {i : M.N}
    (t : Restricts B A D F (B.numeral i) G) : Weak.Restricts B I E F i G := by
  intro z
  refine (t z).trans (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨j,m,v,x,l⟩
    obtain ⟨k,n,rfl⟩ := (u.dom _).mp m
    exact ⟨k,n,(u.cmp _ _).mp v,x,l⟩
  rintro ⟨j,m,v,x,l⟩
  exact ⟨_,(u.dom _).mpr ⟨j,m,rfl⟩,(u.cmp _ _).mpr v,x,l⟩

theorem weak_step (B : Local.Ground M) (p : Low) (ρ : ThreeSort.Env M) :
    Step (M:=M) (fun F i x => ∃ n, B.numeral n=i ∧ p.eval (Weak.input ρ n x F)) := by
  apply make_step
  intro X Γ F i x h t k
  refine Local.exN ?_
  intro Y Δ π m n v
  refine (B.numeral_def v (m.real t)).and ?_
  apply Code.low_iff.mpr
  refine ⟨p,fun y => Weak.input ρ (n y) (x (π y)) (F (π y)),⟨?_,?_,?_⟩,fun _ => Iff.rfl⟩
  · rintro (_|j)
    · exact v
    exact .const _
  · rintro (_|j)
    · exact m.real k
    exact .const _
  rintro (_|j)
  · exact m.fam h
  exact .const _

theorem Scheme.weak (h : Scheme B) : Weak.Scheme B := by
  intro I E e p ρ
  obtain ⟨A,D,u⟩ := lift_numbers B I E
  obtain ⟨F,q⟩ := h.solve (u.clock e) (weak_step B p ρ)
  refine ⟨F,?_⟩
  intro i m
  obtain ⟨G,t,j⟩ := q _ ((u.dom _).mpr ⟨i,m,rfl⟩)
  refine ⟨G,u.cut t,fun x => (j x).trans ?_⟩
  exact ⟨fun ⟨n,k,v⟩ => B.numeral_inj k ▸ v,fun v => ⟨_,rfl,v⟩⟩

theorem includes_weak {Q : Declared.Order} (h : derives Weak.W Q) : derives R Q :=
  (real_wo Q).mpr fun M B k => (Weak.weak_wo Q).mp h M B k.weak

theorem lower_weak : Fragments.size convention Weak.W ≤ Fragments.size convention R :=
  Fragments.upper convention fun _ h => Fragments.instance_le convention (includes_weak h)

#print axioms Scheme.weak
#print axioms includes_weak
end
end GapStudy.RealClock
