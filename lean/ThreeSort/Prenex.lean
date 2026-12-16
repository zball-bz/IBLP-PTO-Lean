import ThreeSort.Codes

/-! A structural normalizer. All compiler functions are computable Lean
definitions on raw syntax. Only correctness uses classical logic. -/
namespace GapStudy.ThreeSort
variable {M : Model}

theorem qcongr {X : Type} {p q : X → Prop} (b : Bool) (h : ∀ x, p x ↔ q x) :
    quantify b p ↔ quantify b q := by
  cases b
  · exact exists_congr h
  exact forall_congr' h

theorem qand {X : Type} (ne : Nonempty X) (b : Bool) (p : X → Prop) (r : Prop) :
    (quantify b fun x => p x ∧ r) ↔ quantify b p ∧ r := by
  cases b with
  | true =>
    obtain ⟨a⟩ := ne
    exact ⟨fun f => ⟨fun x => (f x).1,(f a).2⟩,fun h x => ⟨h.1 x,h.2⟩⟩
  | false =>
    constructor
    · rintro ⟨x,u,v⟩
      exact ⟨⟨x,u⟩,v⟩
    rintro ⟨⟨x,u⟩,v⟩
    exact ⟨x,u,v⟩

namespace Front
def negate : Front → Front
  | .leaf p => .leaf (.neg p)
  | .bind b p => .bind (!b) p.negate

def appendLow (p : Low) : Front → Front
  | .leaf q => .leaf (.and p q)
  | .bind b q => .bind b (appendLow (p.rename Nat.succ) q)

def merge : Front → Front → Front
  | .leaf p, q => appendLow p q
  | .bind b p, q => .bind b (merge p (q.rename Nat.succ))

/-- A free family in slot j may decode the lower variable in slot 0.
The slot of the family advances by one past each family quantifier. -/
def guardAt (k : Kind) (j : ℕ) : Front → Front
  | .leaf p => .leaf (.all k ((isCode k j).imp p))
  | .bind b p => .bind b (guardAt k (j+1) p)

def coded (k : Kind) (p : Front) : Front :=
  .bind true ((p.rename Nat.succ).guardAt k 0)

/-- Leave a purely lower quantifier inside the matrix whenever possible. -/
def lower (k : Kind) : Front → Front
  | .leaf p => .leaf (.all k p)
  | .bind b p => coded k (.bind b p)

theorem negate_eval (p : Front) (ρ : Env M) :
    p.negate.eval ρ ↔ ¬ p.eval ρ := by
  induction p generalizing ρ with
  | leaf => rfl
  | bind b p ih => cases b <;> simp [negate,eval,quantify,ih]

theorem appendLow_eval (p : Low) (q : Front) (ρ : Env M) :
    (appendLow p q).eval ρ ↔ p.eval ρ ∧ q.eval ρ := by
  induction q generalizing p ρ with
  | leaf => rfl
  | bind b q ih =>
    rw [appendLow,eval,eval]
    apply Iff.trans _ ((qand M.fam b (fun a => q.eval (ρ.top a)) (p.eval ρ)).trans and_comm)
    apply qcongr
    intro a
    rw [ih,Low.rename_eval,Env.pull_succ,and_comm]

theorem merge_eval (p q : Front) (ρ : Env M) :
    (merge p q).eval ρ ↔ p.eval ρ ∧ q.eval ρ := by
  induction p generalizing q ρ with
  | leaf p => exact appendLow_eval p q ρ
  | bind b p ih =>
    rw [merge,eval,eval]
    apply Iff.trans _ (qand M.fam b (fun a => p.eval (ρ.top a)) (q.eval ρ))
    apply qcongr
    intro a
    rw [ih,rename_eval,Env.pull_succ]

theorem guard_eval (s : Singles M) (k : Kind) (j : ℕ) (p : Front) (ρ : Env M) :
    (guardAt k j p).eval ρ ↔ ∀ x, Decodes M k (ρ.f j) x → p.eval (ρ.bind k x) := by
  induction p generalizing j ρ with
  | leaf p =>
    rw [guardAt,eval,Low.eval]
    exact forall_congr' fun x => by rw [Low.imp_eval,check_code,eval]
  | bind b p ih =>
    rw [guardAt,eval]
    apply Iff.trans _ (pass_guard s k (ρ.f j) b (fun x a => p.eval ((ρ.bind k x).top a)))
    apply qcongr
    intro a
    simp only [ih,Env.top_bind]
    rfl

theorem coded_eval (s : Singles M) (k : Kind) (p : Front) (ρ : Env M) :
    (coded k p).eval ρ ↔ ∀ x, p.eval (ρ.bind k x) := by
  change (∀ a, (guardAt k 0 (p.rename Nat.succ)).eval (ρ.top a)) ↔ _
  simp only [guard_eval s,rename_eval,Env.top_bind,Env.pull_succ]
  constructor
  · intro h x
    obtain ⟨a,c⟩ := s.exists_code k x
    exact h a x c
  exact fun h _ x _ => h x

theorem lower_eval (s : Singles M) (k : Kind) (p : Front) (ρ : Env M) :
    (lower k p).eval ρ ↔ ∀ x, p.eval (ρ.bind k x) := by
  cases p with
  | leaf => rfl
  | bind b q => exact coded_eval s k (.bind b q) ρ

@[simp] theorem negate_signs (p : Front) : p.negate.signs = p.signs.map Bool.not := by
  induction p <;> simp [negate,signs, *]

@[simp] theorem appendLow_signs (p : Low) (q : Front) :
    (appendLow p q).signs = q.signs := by
  induction q generalizing p <;> simp [appendLow,signs, *]

@[simp] theorem merge_signs (p q : Front) :
    (merge p q).signs = p.signs ++ q.signs := by
  induction p generalizing q <;> simp [merge,signs, *]

@[simp] theorem guard_signs (k : Kind) (j : ℕ) (p : Front) :
    (guardAt k j p).signs = p.signs := by
  induction p generalizing j <;> simp [guardAt,signs, *]

@[simp] theorem coded_signs (k : Kind) (p : Front) :
    (coded k p).signs = true :: p.signs := by
  simp [coded,signs]

theorem lower_signs (k : Kind) (p : Front) :
    (lower k p).signs = if p.signs = [] then [] else true :: p.signs := by
  cases p <;> simp [lower,signs]

end Front

namespace Full
def normalize : Full → Front
  | .low p => .leaf p
  | .neg p => p.normalize.negate
  | .and p q => p.normalize.merge q.normalize
  | .all k p => p.normalize.lower k
  | .allF p => .bind true p.normalize

theorem correct (h : Singles M) (p : Full) (ρ : Env M) :
    p.normalize.eval ρ ↔ p.eval ρ := by
  induction p generalizing ρ with
  | low => rfl
  | neg p ih => rw [normalize,Front.negate_eval,ih,eval]
  | and p q ih jh => rw [normalize,Front.merge_eval,ih,jh,eval]
  | all k p ih => rw [normalize,Front.lower_eval h,eval];exact forall_congr' fun _ => ih _
  | allF p ih => exact forall_congr' fun _ => ih _

/-- This number is computed from the original syntax. There is no
model parameter in the bound. -/
def cost : Full → ℕ
  | .low _ => 0
  | .neg p => p.cost
  | .and p q => p.cost + q.cost
  | .all _ p => if p.cost = 0 then 0 else p.cost + 1
  | .allF p => p.cost + 1

theorem length_exact (p : Full) : p.normalize.signs.length = p.cost := by
  induction p with
  | low => rfl
  | neg _ ih => simp [normalize,cost,ih]
  | and _ _ ih jh => simp [normalize,cost,ih,jh]
  | all k p ih =>
    rw [normalize,Front.lower_signs,cost,←ih]
    cases p.normalize.signs <;> simp
  | allF _ ih => simp [normalize,cost,Front.signs,ih]

end Full
#print axioms Front.guard_eval
#print axioms Full.correct
#print axioms Full.length_exact
end GapStudy.ThreeSort
