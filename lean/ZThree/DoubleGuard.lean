import ZThree.DoubleSubmodel

/-! Coding an extra unary guard on family objects. It will be
tested only at the family tag, so the ordinary number relations
need no extra symbols or index shifts. -/
namespace GapStudy.ThreeSort.Double
open Function Tagged OneY.PairPTO.ACA.Second Formula
variable {U : Type} {W : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {σ : ℕ → U} {ζ : ℕ → U → Prop} {h : Sorted W}
    {s : Slots} {ρ : Env (model h)} {j n d r : ℕ} {g t : Option ℕ}
    {k : Kind} {p q : Front}

def test : Option ℕ → ℕ → Formula
  | none, i => .eq i i
  | some a, i => tag (5+a) i

def keep (h : Sorted W) : Option ℕ → (model h).F → Prop
  | none, _ => True
  | some a, x => W (5+a) x.val x.val

theorem test_iff (g : Option ℕ) (i : ℕ) (x : (model h).F) (e : σ i=x.val) :
    (test g i).Real W D σ ζ ↔ keep h g x := by
  cases g <;> simp [test,keep,tag,Real,e]

def beforeAll (g : Option ℕ) (i : ℕ) (p : Formula) :=
  sortedAll 2 i (.imp (test g i) p)

theorem beforeAll_real (h : Sorted W) (g : Option ℕ) (i : ℕ) (p : Formula) :
    (beforeAll g i p).Real W D σ ζ ↔
      ∀ x : (model h).F, keep h g x → p.Real W D (update σ i x.val) ζ := by
  rw [beforeAll,sortedAll_real]
  refine forall_congr' fun x : (model h).F => ?_
  rw [real_imp,test_iff g i x (update_self _ _ _)]

def region (g : Option ℕ) : Front → Slots → Formula
  | .leaf p, s => lowCode p s
  | .bind false p, s =>
      .neg (beforeAll g (depth p.full+2) (.neg (region g p (s.top (depth p.full+2)))))
  | .bind true p, s =>
      beforeAll g (depth p.full+2) (region g p (s.top (depth p.full+2)))

theorem region_real (g : Option ℕ) (p : Front) (w : s.fresh (depth p.full))
    (e : s.agrees h σ ρ (span p)) :
    (region g p s).Real W D σ ζ ↔ read (keep h g) ρ p := by
  induction p generalizing s σ ρ with
  | leaf p => exact low_real _ w e
  | bind b p ih =>
    have a : s.fresh (depth p.full+1) := by cases b <;> exact w
    rw [span_bind] at e
    have step (x : (model h).F) :=
      ih a.top ((e.change a (Nat.lt_succ_self (depth p.full+2)) x.val).upF
        (x:=x) (update_self _ _ _))
    cases b with
    | true =>
      rw [region,beforeAll_real h,read]
      exact forall_congr' fun x => imp_congr_right fun _ => step x
    | false =>
      rw [region,Real,beforeAll_real h,read]
      simp only [Real,not_forall,exists_prop,not_not,step]

def guardedParams (g : Option ℕ) (s : Slots) : ℕ → Formula
  | 0 => .eq 0 0
  | n+1 => .and (guardedParams g s n) (test g (s.f n))

theorem params_real (g : Option ℕ) (e : s.agrees h σ ρ n) :
    (guardedParams g s n).Real W D σ ζ ↔ fixed (keep h g) ρ n := by
  induction n with
  | zero => simp [guardedParams,Real,fixed]
  | succ n ih =>
    rw [guardedParams,Real,ih (e.weaken (Nat.le_succ _)),
      test_iff g _ _ (e n (Nat.lt_succ_self _)).2.2]
    exact Nat.forall_lt_succ_right.symm

#print axioms region_real
#print axioms params_real
end GapStudy.ThreeSort.Double
