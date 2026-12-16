import ZThree.FiniteIteration

/-!
Canonical pairing in the old universe agrees with the actual pairing
used in the numerical language, even at nonstandard arguments.
-/
namespace GapStudy.ThreeSort.Inner.Count
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.SetTree SetTree.Build
open Function
variable {N X : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
    {A : SetTree.Arithmetic W D} {Γ : Set (X → Obj A)}

theorem run (A : SetTree.Arithmetic W D) (k : Nat.Partrec.Code) (x : N) (op : N → N)
    (g : ∀ i, A.raw.run k (A.raw.pair x i) (op i)) : Evaluates A op := by
  constructor
  intro X Γ i y a b
  have d : SetTree.Def A Γ (fun z => ∃ t, A.raw.pair x (i z) = t ∧ W (Raw.runIndex k) t (y z)) := by
    refine SetTree.exN ?_
    intro Y Δ π m t q
    exact (SetTree.Def.pair A (SetTree.Term.const x) (m.num a) q).and
      (SetTree.Def.rel A _ q (m.num b))
  apply d.congr
  intro z
  simp only [exists_eq_left',A.raw.graph]
  exact ⟨A.raw.functional _ _ _ _ (g _),fun h => h ▸ g _⟩

def next (_a x y : Obj A) := Adjoin x x y
theorem next_def : Ternary (@next _ W D A) := fun _ p q => Relative.Def.adjoin p p q

def plus (x y z : Obj A) := Iter next x x y z
theorem plus_def : Ternary (@plus _ W D A) := fun t p q => iter_def next_def t t p q

theorem plus_eq (A : SetTree.Arithmetic W D) (x y z : N) :
    plus (num A x) (num A y) (num A z) ↔ (PA.numbers A.raw).plus x y = z := by
  let P := PA.numbers A.raw
  refine exact_iteration next_def (num_L _ _) (run A PA.add x (P.plus x) (P.add_eval x))
    (by rw [P.add_zero]) ?_ y z
  intro i j
  rw [P.add_step]
  exact pred_num

def addValue (x y z : Obj A) := plus y x z
theorem add_def : Ternary (@addValue _ W D A) := fun t p q => plus_def p t q

def times (x y z : Obj A) := Iter addValue x (num A A.raw.zero) y z
theorem times_def : Ternary (@times _ W D A) :=
  fun t p q => iter_def add_def t (Relative.Term.const (num_L _ _)) p q

theorem times_eq (A : SetTree.Arithmetic W D) (x y z : N) :
    times (num A x) (num A y) (num A z) ↔ (PA.numbers A.raw).times x y = z := by
  let P := PA.numbers A.raw
  refine exact_iteration add_def (num_L _ _) (run A PA.mul x (P.times x) (P.mul_eval x))
    (by rw [P.mul_zero]) ?_ y z
  intro i j
  rw [P.mul_step]
  exact plus_eq _ _ _ _

def pair (x y z : Obj A) :=
  (mem x y ∧ ∃ q, Here A q ∧ times y y q ∧ plus q x z) ∨
  (¬mem x y ∧ ∃ q, Here A q ∧ ∃ u, Here A u ∧ times x x q ∧ plus q x u ∧ plus u y z)

theorem pair_def : Ternary (@pair _ W D A) := by
  intro X Γ x y z a b c
  refine Relative.Def.or ((Relative.Def.mem a b).and ?_) ((Relative.Def.mem a b).neg.and ?_)
  · refine Relative.exMem (Relative.Term.const (omega_L A)) ?_
    intro Y Δ π m q h
    exact (times_def (b.comp m) (b.comp m) h).and (plus_def h (a.comp m) (c.comp m))
  refine Relative.exMem (Relative.Term.const (omega_L A)) ?_
  intro Y Δ π m q h
  refine Relative.exMem (Relative.Term.const (omega_L A)) ?_
  intro Z Θ ρ n u k
  let d := m.trans n
  exact (times_def (a.comp d) (a.comp d) (h.comp n)).and
    ((plus_def (h.comp n) (a.comp d) k).and (plus_def k (b.comp d) (c.comp d)))

theorem pair_eq (A : SetTree.Arithmetic W D) (x y z : N) :
    pair (num A x) (num A y) (num A z) ↔ A.raw.pair x y = z := by
  let P := PA.numbers A.raw
  rw [pair,lt_num]
  constructor
  · rintro (⟨l,q,m,t,p⟩ | ⟨l,q,m,v,f,t,p,e⟩)
    · obtain ⟨i,rfl⟩ := (numbers _ _).mp m
      have s := (times_eq _ _ _ _).mp t
      rw [←(A.law x y).1 l,s]
      exact (plus_eq _ _ _ _).mp p
    obtain ⟨i,rfl⟩ := (numbers _ _).mp m
    obtain ⟨j,rfl⟩ := (numbers _ _).mp f
    rw [←(A.law x y).2 l,(times_eq _ _ _ _).mp t,(plus_eq _ _ _ _).mp p]
    exact (plus_eq _ _ _ _).mp e
  rintro rfl
  by_cases l : W lessIndex x y
  · exact .inl ⟨l,num A (P.times y y),is_num _ _,(times_eq _ _ _ _).mpr rfl,
      (plus_eq _ _ _ _).mpr ((A.law _ _).1 l)⟩
  exact .inr ⟨l,num A (P.times x x),is_num _ _,num A (P.plus (P.times x x) x),
    is_num _ _,(times_eq _ _ _ _).mpr rfl,(plus_eq _ _ _ _).mpr rfl,
    (plus_eq _ _ _ _).mpr ((A.law _ _).2 l)⟩

#print axioms plus_eq
#print axioms times_eq
#print axioms pair_def
#print axioms pair_eq
end GapStudy.ThreeSort.Inner.Count
