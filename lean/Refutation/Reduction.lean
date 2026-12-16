import ZThree.LowArithmetic

/-! Reduction of a specific WO proof to a minimum principle for an
open real parameter. Only pure numerical truths and the single ordinary
zero/successor induction axiom are needed in addition to comprehension. -/
namespace GapStudy.Refutation
open ThreeSort ThreeSort.Arithmetic ThreeSort.Arithmetic.Primitive
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap
open Function

def Pure : Low → Prop
  | .eq _ _ | .rel _ _ _ => True
  | .mem _ _ | .elem _ _ | .all .real _ => False
  | .neg p | .all .num p => Pure p
  | .and p q => Pure p ∧ Pure q

def Numerical (p : Low) := Pure p ∧ ∀ a : Env ordinary, p.eval a

def start : Low := .all .num (.imp (.rel Raw.zeroIndex 0 0) (.mem 0 0))
def advance : Low := .all .num (.all .num
  (.imp (.rel Raw.succIndex 1 0) (.imp (.mem 1 0) (.mem 0 0))))
def inductionAx : Low := .imp (.and start advance) (.all .num (.mem 0 0))

def falls (r : ℕ) : Low :=
  .neg (.all .num (.imp (.mem 0 0) (.neg (.rel r 0 1))))

def closed (d r : ℕ) : Low :=
  .all .num (.imp (.mem 0 0) (.and (.rel d 0 0) (falls r)))

def empty : Low := .all .num (.neg (.mem 0 0))

def prevent (q : Presented) : Low :=
  .imp (closed (indexOf q.domain_code) (indexOf q.relation_code)) empty

def law (p : Low) := Tagged.statement (.low p)
def core : Set Formula := {p | p = law inductionAx ∨ ∃ a, Numerical a ∧ p = law a}

variable {M : Model} {r : ℕ}

theorem embed_pure (p : Formula) (b : p.firstOrder) (f g : ℕ → ℕ) : Pure (embed p f g) := by
  induction p generalizing f g with
  | eq | rel => trivial
  | mem | exSet => exact b.elim
  | neg _ ih => exact ih b _ _
  | and _ _ ih jh => exact ⟨ih b.1 _ _,jh b.2 _ _⟩
  | ex _ _ ih => exact ih b _ _

theorem embed_true (p : Formula) (b : numberTruth p) : Numerical (embed p id id) := by
  refine ⟨embed_pure p b.1 _ _,?_⟩
  intro a
  rw [embed_eval]
  exact (Formula.forget_real _ b.1 _ _ (fun _ => False) _ _).mpr (b.2 _)

def I (M : Model) :=
  ∀ X : M.R, (∀ z, M.pred Raw.zeroIndex z z → M.lower z X) →
    (∀ x y, M.pred Raw.succIndex x y → M.lower x X → M.lower y X) → ∀ y, M.lower y X

theorem induction_of (e : ∀ a : Env M, inductionAx.eval a) : I M := by
  obtain ⟨n⟩ := M.num
  obtain ⟨c⟩ := M.fam
  intro X b t
  have h := e ⟨fun _ => n,fun _ => X,fun _ => c⟩
  rw [inductionAx,Low.imp_eval] at h
  exact h ⟨fun z => (Low.imp_eval _ _ _).mpr (b z),fun x y =>
    (Low.imp_eval _ _ _).mpr fun a => (Low.imp_eval _ _ _).mpr (t x y a)⟩

def firstZero : Low := .imp (.rel Raw.zeroIndex 0 0) (.neg (.rel lessIndex 1 0))
def beforeSucc : Low := .imp (.rel Raw.succIndex 0 1)
  (.imp (.rel lessIndex 2 1) (.imp (.neg (.eq 2 0)) (.rel lessIndex 2 0)))

theorem zt : Numerical firstZero := by
  refine ⟨by unfold firstZero Low.imp; simp [Pure],?_⟩
  intro a
  rw [firstZero,Low.imp_eval]
  change standard Raw.zeroIndex _ _ → ¬ standard lessIndex _ _
  rw [Raw.standardModel.zero_graph,standard_less]
  change a.n 0 = 0 → ¬ a.n 1 < a.n 0
  exact fun h => h.symm ▸ Nat.not_lt_zero _

theorem st : Numerical beforeSucc := by
  refine ⟨by unfold beforeSucc Low.imp; simp [Pure],?_⟩
  intro a
  simp only [beforeSucc,Low.imp_eval,Low.eval]
  rw [Raw.standardModel.succ_graph,standard_less]
  change a.n 1 = (a.n 0).succ → a.n 2 < a.n 1 → a.n 2 ≠ a.n 0 → a.n 2 < a.n 0
  exact (show ∀ x y z : ℕ, y=x.succ → z<y → z ≠ x → z<x by omega) _ _ _

theorem numeric (l : LowRealCA M) (i : I M)
    (t : ∀ p, Numerical p → ∀ a : Env M, p.eval a) : Numeric M := by
  obtain ⟨n⟩ := M.num
  obtain ⟨c⟩ := M.fam
  obtain ⟨X⟩ := M.real
  refine ⟨⟨_,X,rfl⟩,?_⟩
  intro p hp
  cases hp with
  | number h => exact (low_iff M _).mp (t _ (embed_true _ (pa_correct _ h)))
  | comp _ a => exact Inner.lower_full l _ _ _ a
  | induction =>
    apply induction_valid
    rintro _ ⟨Y,rfl⟩ h
    let a : Env M := ⟨fun _ => n,fun _ => Y,fun _ => c⟩
    let p : Low := .all .num (.imp (.rel lessIndex 0 1) (.mem 0 0))
    obtain ⟨Q,u⟩ := l p a
    have e (x : M.N) : M.lower x Q ↔ ∀ y, M.pred lessIndex y x → M.lower y Y := by
      apply (u x).trans
      exact forall_congr' fun y => Low.imp_eval _ _ _
    have all : ∀ x, M.lower x Q := by
      apply i
      · intro z b
        apply (e _).mpr
        intro y f
        have d := t _ zt ((a.bind .num y).bind .num z)
        exact ((Low.imp_eval _ _ _).mp d b f).elim
      intro x y b g
      apply (e _).mpr
      intro z f
      by_cases d : z=x
      · subst z
        exact h x ((e _).mp g)
      have v := t _ st (((a.bind .num z).bind .num y).bind .num x)
      simp only [beforeSucc,Low.imp_eval] at v
      exact (e _).mp g z (v b f d)
    exact fun x => h x ((e x).mp (all x))

theorem prevent_of {q : Presented} (h : HasMin M q.declared) (a : Env M) : (prevent q).eval a := by
  rw [prevent,Low.imp_eval]
  intro b x t
  have z (y) (v : M.lower y (a.r 0)) :
      M.pred (indexOf q.domain_code) y y ∧ (falls (indexOf q.relation_code)).eval (a.bind .num y) :=
    (Low.imp_eval _ _ _).mp (b y) v
  obtain ⟨y,_,f,g⟩ := h (a.r 0) ⟨x,(z x t).1,t⟩
  apply (z y f).2
  intro j
  exact (Low.imp_eval _ _ _).mpr fun d r => g j (z j d).1 r d

theorem reduce (q : Presented) (d : derives (Tagged.T r) q.declared) :
    Derives (calculus core woAll) (Tagged.Family r) (law (prevent q)) := by
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne b t
  have m := (Tagged.Family_models ne).mp t
  obtain ⟨h,a⟩ := (Tagged.T_models ne).mp m
  have l := (both_outputs.mp a).1
  have u (p : Low) (e : law p ∈ core) : ∀ s : Env (Tagged.model h), p.eval s :=
    (Tagged.statement_iff h ne _).mp (b _ e)
  have j := numeric l (induction_of (u inductionAx (.inl rfl)))
    (fun p e => u p (.inr ⟨p,e,rfl⟩))
  exact (Tagged.statement_iff h ne _).mpr (prevent_of ((level_WO r _).mp d _ j a).2)

#print axioms reduce
end GapStudy.Refutation
