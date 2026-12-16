import ZThree.Expressions

/-! Internal columns of a single real. Reading, changing and collecting
columns use low comprehension with arbitrary family parameters. -/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
open OneY.PairPTO.ACA Function
variable {M : Model} {X : Type} {Γ : Ctx M X}
    {x y z : X → M.R} {i j : X → M.N}

namespace Ground
variable (B : Ground M)

theorem column_exists (q : M.R) (a : M.N) :
    ∃ r, ∀ n, M.lower n r ↔ M.lower (B.pack a n) q :=
  (B.bits (Term.const q) (Term.const a) (numId M)).realizeN B.low

noncomputable def col (q : M.R) (a : M.N) := (B.column_exists q a).choose

theorem col_mem (q : M.R) (a n : M.N) :
    M.lower n (B.col q a) ↔ M.lower (B.pack a n) q := (B.column_exists _ _).choose_spec _

theorem c_col {q : M.R} (h : B.C q) (a : M.N) : B.C (B.col q a) :=
  B.c_row h a (B.col_mem _ _)

theorem col_def (s : Real Γ x) (t : Num Γ i) : Real Γ (fun w => B.col (x w) (i w)) := by
  constructor
  intro Y Δ π m r h
  refine (allN (R:=fun w n => M.lower (B.pack (i (π w)) n) (x (π w)) ↔ M.lower n (r w)) ?_).congr ?_
  · intro Z Θ ρ l u c
    exact (((t.comp (m.trans l)).pair B (num c)).mem (s.comp (m.trans l))).iff
      (Simple.mem c (l.real h))
  intro w
  exact ⟨fun a => M.real_ext fun n => (B.col_mem _ _ _).trans (a n),
    fun a n => by rw [← a];exact (B.col_mem _ _ _).symm⟩

theorem of_bits {P : M.N → M.N → Prop}
    (d : ∀ {X : Type} {Γ : Ctx M X} {i j},
      Term Γ.num i → Term Γ.num j → Simple Γ (fun w => P (i w) (j w))) :
    ∃ q, ∀ a b, M.lower b (B.col q a) ↔ P a b := by
  have s : Simple (numCtx M) (fun n => ∃ a b, B.pack a b=n ∧ P a b) := by
    refine exN ?_
    intro X Γ π l i h
    refine exN ?_
    intro Y Δ ρ m j t
    exact (B.pack_def (m.num h) t ((l.trans m).num (numId M))).and (d (m.num h) t)
  obtain ⟨q,f⟩ := s.realizeN B.low
  refine ⟨q,fun i j => (B.col_mem _ _ _).trans ((f _).trans ?_)⟩
  constructor
  · rintro ⟨a,b,e,m⟩
    obtain ⟨rfl,rfl⟩ := pair_inj B.ar e
    exact m
  exact fun m => ⟨_,_,rfl,m⟩

theorem change (q : M.R) (n : M.N) (a : M.R) :
    ∃ s, B.col s n = a ∧ ∀ m, m ≠ n → B.col s m = B.col q m := by
  let P := fun i j => (i=n ∧ M.lower j a) ∨ (i≠n ∧ M.lower j (B.col q i))
  have d : ∀ {X : Type} {Γ : Ctx M X} {i j}, Term Γ.num i → Term Γ.num j →
      Simple Γ (fun w => P (i w) (j w)) := by
    intro X Γ i j h t
    have e := Simple.eq h (Term.const n)
    exact (e.and (Simple.mem t (Term.const _))).or
      (e.neg.and ((num t).mem (B.col_def (Real.const _) (num h))))
  obtain ⟨s,v⟩ := B.of_bits (P:=P) d
  refine ⟨s,M.real_ext fun j => ?_,fun i h => M.real_ext fun j => ?_⟩
  · rw [v];simp [P]
  rw [v];simp [P,h]

theorem induction {P : M.N → Prop} (d : Simple (numCtx M) P) (z : P B.zero)
    (s : ∀ i, P i → P (B.succ i)) : ∀ i, P i := by
  refine (d.toDef true 0).strong B.ar.model (zero_iff.mpr B.low) ?_
  intro i h
  rcases B.ar.pred i with rfl | ⟨j,rfl⟩
  · exact z
  exact s j (h _ (B.ar.lt_succ j))

def le (i j : M.N) := i=j ∨ M.pred lessIndex i j

theorem le_def (a : Num Γ i) (b : Num Γ j) :
    Simple Γ (fun x => le (M:=M) (i x) (j x)) := (a.eq b).or (a.lt b)

theorem le_succ {i j : M.N} :
    le (M:=M) i (B.succ j) ↔ le (M:=M) i j ∨ i = B.succ j := by
  have v : le (M:=M) i j ↔ ¬ M.pred lessIndex j i := by
    constructor
    · rintro (rfl|h) m
      · exact B.ar.linear.irrefl _ m
      exact B.ar.linear.irrefl _ (B.ar.linear.trans _ _ _ h m)
    intro m
    by_cases h : M.pred lessIndex i j
    · exact .inr h
    exact .inl (B.ar.linear.trichotomous _ _ h m)
  rw [v,←B.ar.succ j i,not_not,le]
  exact or_comm

end Ground
#print axioms Ground.of_bits
#print axioms Ground.change
#print axioms Ground.le_succ
end GapStudy.ThreeSort.Local
