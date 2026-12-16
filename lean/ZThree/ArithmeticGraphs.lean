import ZThree.NatEval

/-! Correctness of addition, multiplication and the actual numerical
pairing relation used by the low language. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {M : Model} {D : Basis M} [Adequate D] {U : Scope D}

def increment (_a x y : Obj D) := y=adj x x
def plus (x y z : Obj D) := Iter increment x x y z
def addStep (x y z : Obj D) := plus y x z
def times (x y z : Obj D) := Iter addStep x (natObj D D.B.zero) y z

theorem plus_def (n : Numerical U) : Triple U plus :=
  fun a b c => iter_def n (fun _ x z => x.adjoins x z) a a b c

theorem times_def (n : Numerical U) : Triple U times :=
  fun a b c => iter_def n (fun x y z => plus_def n y x z) a (Mark.const n.zero) b c

theorem plus_eq (D : Basis M) [Adequate D] (x y z : M.N) :
    plus (natObj D x) (natObj D y) (natObj D z) ↔ (PA.numbers D.B.ar.raw).plus x y=z := by
  let P := PA.numbers D.B.ar.raw
  refine exact_eval (E:=increment) (fun _ l r => l.adjoins l r)
    (Inner.Count.run D.B.ar PA.add x (P.plus x) (P.add_eval x)) (by rw [P.add_zero]) ?_ y z
  intro i j
  rw [P.add_step]
  exact numeral_next _ _ _

theorem times_eq (D : Basis M) [Adequate D] (x y z : M.N) :
    times (natObj D x) (natObj D y) (natObj D z) ↔ (PA.numbers D.B.ar.raw).times x y=z := by
  let P := PA.numbers D.B.ar.raw
  refine exact_eval (E:=addStep) (fun x y z => plus_def (num_all _) y x z)
    (Inner.Count.run D.B.ar PA.mul x (P.times x) (P.mul_eval x)) (by rw [P.mul_zero]) ?_ y z
  intro i j
  rw [P.mul_step]
  exact plus_eq _ _ _ _

def pack (x y z : Obj D) :=
  (mem x y ∧ ∃ q, Here q ∧ times y y q ∧ plus q x z) ∨
  (¬mem x y ∧ ∃ q, Here q ∧ ∃ u, Here u ∧ times x x q ∧ plus q x u ∧ plus u y z)

theorem pack_def (n : Numerical U) : Triple U pack := by
  intro X τ x y z a b c
  refine Fast.or ((a.mem b).and (exMember (Mark.const n.omega) ?_))
    ((a.mem b).neg.and (exMember (Mark.const n.omega) ?_))
  · intro Y υ π m q h
    exact (times_def n (m.mark b) (m.mark b) h).and (plus_def n h (m.mark a) (m.mark c))
  intro Y υ π m q h
  refine exMember (Mark.const n.omega) ?_
  intro Z κ ρ l u k
  let d := m.trans l
  exact (times_def n (d.mark a) (d.mark a) (l.mark h)).and
    ((plus_def n (l.mark h) (d.mark a) k).and (plus_def n k (d.mark b) (d.mark c)))

theorem pack_eq (D : Basis M) [Adequate D] (x y z : M.N) :
    pack (natObj D x) (natObj D y) (natObj D z) ↔ D.B.pack x y=z := by
  let A := D.B.ar
  let P := PA.numbers A.raw
  rw [pack,nat_lt,Ground.pack]
  constructor
  · rintro (⟨l,q,m,t,p⟩ | ⟨l,q,m,v,f,t,p,e⟩)
    · obtain ⟨i,rfl⟩ := (numbers _).mp m
      have s := (times_eq _ _ _ _).mp t
      rw [←(D.B.ar.law x y).1 l,s]
      exact (plus_eq _ _ _ _).mp p
    obtain ⟨i,rfl⟩ := (numbers _).mp m
    obtain ⟨j,rfl⟩ := (numbers _).mp f
    rw [←(D.B.ar.law x y).2 l,(times_eq _ _ _ _).mp t,(plus_eq _ _ _ _).mp p]
    exact (plus_eq _ _ _ _).mp e
  rintro rfl
  by_cases l : M.pred lessIndex x y
  · exact .inl ⟨l,natObj D (P.times y y),nat_mem _ _,(times_eq _ _ _ _).mpr rfl,
      (plus_eq _ _ _ _).mpr ((A.law _ _).1 l)⟩
  exact .inr ⟨l,natObj D (P.times x x),nat_mem _ _,natObj D (P.plus (P.times x x) x),
    nat_mem _ _,(times_eq _ _ _ _).mpr rfl,(plus_eq _ _ _ _).mpr rfl,
    (plus_eq _ _ _ _).mpr ((A.law _ _).2 l)⟩

#print axioms pack_def
#print axioms pack_eq
end GapStudy.ThreeSort.Local.Obj
