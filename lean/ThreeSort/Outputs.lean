import ThreeSort.Hierarchy

/-! Comparing the two output conventions without increasing the
family prefix, and taking complements at each fixed level. -/
namespace GapStudy.ThreeSort
variable {M : Model} {i : ℕ}

def Env.pullR (ρ : Env M) (u : ℕ → ℕ) : Env M := {ρ with r := ρ.r ∘ u}

def Low.renameR (u : ℕ → ℕ) : Low → Low
  | .eq i j => .eq i j
  | .rel p i j => .rel p i j
  | .mem i j => .mem i (u j)
  | .elem i j => .elem (u i) j
  | .neg p => .neg (p.renameR u)
  | .and p q => .and (p.renameR u) (q.renameR u)
  | .all .num p => .all .num (p.renameR u)
  | .all .real p => .all .real (p.renameR (Env.lift u))

theorem Low.renameR_eval (p : Low) (u : ℕ → ℕ) (ρ : Env M) :
    (p.renameR u).eval ρ ↔ p.eval (ρ.pullR u) := by
  induction p generalizing ρ u with
  | neg _ ih => exact not_congr (ih _ _)
  | and _ _ ih jh => exact and_congr (ih _ _) (jh _ _)
  | all k p ih =>
    cases k with
    | num =>
      rw [renameR,eval,eval]
      exact forall_congr' fun x => ih u (ρ.bind .num x)
    | real =>
      rw [renameR,eval,eval]
      refine forall_congr' fun x => (ih (Env.lift u) (ρ.bind .real x)).trans ?_
      have e : cons ρ.r x ∘ Env.lift u = cons (ρ.r ∘ u) x := by
        funext j
        cases j <;> rfl
      simp [Env.pullR,Env.bind,e]
  | _ => rfl

def singletonTest : Low := .all .num ((Low.mem 0 0).iff (.eq 0 1))

theorem singleton_eval (ρ : Env M) :
    singletonTest.eval ρ ↔ ∀ n, M.lower n (ρ.r 0) ↔ n = ρ.n 0 := by
  simp only [singletonTest,Low.eval,Low.iff_eval,Env.bind,cons,Model.Val]

/-- The input real in slot 0 replaces an input number. Its local
variable is inserted at the matrix, so the signs stay unchanged. -/
def Front.asReal : Front → Front
  | .leaf p => .leaf (.all .num (singletonTest.imp (p.renameR Nat.succ)))
  | .bind b p => .bind b p.asReal

theorem Front.asReal_signs (p : Front) : p.asReal.signs = p.signs := by
  induction p <;> simp [asReal,signs, *]

theorem Front.asReal_eval (p : Front) (ρ : Env M) {r : M.R} {n : M.N}
    (h : ∀ j, M.lower j r ↔ j = n) :
    p.asReal.eval (ρ.bind .real r) ↔ p.eval (ρ.bind .num n) := by
  induction p generalizing ρ with
  | leaf p =>
    rw [asReal,eval,Low.eval,eval]
    simp only [Low.imp_eval,singleton_eval,Low.renameR_eval,Env.bind,cons,Model.Val]
    constructor
    · intro t
      exact t n h
    intro t m l
    have e : n = m := (l n).mp ((h n).mpr rfl)
    subst m
    exact t
  | bind b p ih =>
    rw [asReal,eval,eval]
    exact qcongr b (fun a => ih (ρ.top a))

/-- The remaining pullback requires number-set comprehension only
for this fixed low formula with the new family as parameter. -/
def pullback : Low := .all .real (singletonTest.imp (.elem 0 0))

theorem pullback_eval (ρ : Env M) (c : M.F) (n : M.N) {r : M.R}
    (h : ∀ j, M.lower j r ↔ j = n) :
    pullback.eval ((ρ.top c).bind .num n) ↔ M.upper r c := by
  simp only [pullback,Low.eval,Low.imp_eval,singleton_eval,Env.bind,Env.top,cons,Model.Val]
  constructor
  · exact fun t => t r h
  intro t u l
  have e : r = u := M.real_ext (fun j => (h j).trans (l j).symm)
  exact e ▸ t

def LowRealCA (M : Model) :=
  ∀ p : Low, Comprehension M .num (.low p)

def FamilyCA (M : Model) (i : ℕ) :=
  ∀ p : Front, p.level ≤ i → Comprehension M .real p.full

theorem lower_output (h : LowRealCA M) {p : Front}
    (c : Comprehension M .real p.asReal.full) : Comprehension M .num p.full := by
  intro ρ
  obtain ⟨a,b⟩ := c ρ
  obtain ⟨u,d⟩ := h pullback (ρ.top a)
  refine ⟨u,fun n => ?_⟩
  obtain ⟨r,e⟩ := h (.eq 0 1) (ρ.bind .num n)
  have er : ∀ j, M.lower j r ↔ j = n := e
  exact (d n).trans ((pullback_eval ρ a n er).trans ((b r).trans
    ((p.asReal.full_eval _).trans ((p.asReal_eval ρ er).trans (p.full_eval _).symm))))

theorem both_outputs : LevelCA M i ↔ LowRealCA M ∧ FamilyCA M i := by
  constructor
  · intro h
    exact ⟨fun p => h.low .num p,h .real⟩
  rintro ⟨l,t⟩ k p a
  cases k with
  | real => exact t p a
  | num =>
    apply lower_output l
    exact t p.asReal (by rw [Front.level,Front.asReal_signs];exact a)

theorem complement (h : LowCA M) (k : Kind) (p : Front)
    (q : Comprehension M k p.negate.full) : Comprehension M k p.full := by
  intro ρ
  obtain ⟨c,b⟩ := q ρ
  have u (x : M.Val k) :
      M.belongs k x c ↔ ¬ p.full.eval (ρ.bind k x) := by
    exact (b x).trans ((p.negate.full_eval _).trans ((p.negate_eval _).trans (not_congr (p.full_eval _).symm)))
  cases k with
  | num =>
    obtain ⟨z,e⟩ := h .num (.neg (.mem 0 0)) (ρ.bind .real c)
    exact ⟨z,fun x => (e x).trans ((not_congr (u x)).trans not_not)⟩
  | real =>
    obtain ⟨z,e⟩ := h .real (.neg (.elem 0 0)) (ρ.top c)
    exact ⟨z,fun x => (e x).trans ((not_congr (u x)).trans not_not)⟩

theorem LevelCA.sigma (t : LevelCA M i) (k : Kind) (p : Front)
    (a : blocks false p.signs ≤ i) : Comprehension M k p.full :=
  complement t.low k p (t k p.negate (by rw [p.negate_level];exact a))

#print axioms Front.asReal_signs
#print axioms both_outputs
#print axioms LevelCA.sigma
end GapStudy.ThreeSort
