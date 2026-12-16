import ZThree.LabArithmetic

/-! Fixed-arity arithmetic adapters. Arguments are the actual
numerical terms on the current set-valued assignment. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

abbrev column (n : ℕ) : Arith.Context where
  args A := Fin n → A.N
  keys := Fin n
  read _ := id

theorem coord {n : ℕ} (i : Fin n) : Arith.Term (column n) (fun _ z => z i) :=
  Arith.Term.key (Γ:=column n) i

theorem op1 [_root_.Countable M.R] [_root_.Countable M.F] 
    (f : ∀ A : Arith.World, A.N → A.N)
    (d : Arith.Term (column 1) (fun A z => f A (z 0)))
    {a0 : X → M.N} (k0 : Numeric H τ a0) :
    Numeric H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z)) := by
  refine numeric_term (t:=t) d (u:=fun z : X => ![a0 z]) ?_
  intro i
  change Fin 1 at i
  fin_cases i
  · exact k0

theorem test1 
    (f : ∀ A : Arith.World, A.N → Prop)
    (d : Arith.Def (column 1) (fun A z => f A (z 0)))
    {a0 : X → M.N} (k0 : Numeric H τ a0) :
    Ground H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z)) := by
  refine numeric_test (t:=t) d (u:=fun z : X => ![a0 z]) ?_
  intro i
  change Fin 1 at i
  fin_cases i
  · exact k0

theorem op2 [_root_.Countable M.R] [_root_.Countable M.F] 
    (f : ∀ A : Arith.World, A.N → A.N → A.N)
    (d : Arith.Term (column 2) (fun A z => f A (z 0) (z 1)))
    {a0 a1 : X → M.N} (k0 : Numeric H τ a0) (k1 : Numeric H τ a1) :
    Numeric H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z) (a1 z)) := by
  refine numeric_term (t:=t) d (u:=fun z : X => ![a0 z,a1 z]) ?_
  intro i
  change Fin 2 at i
  fin_cases i
  · exact k0
  · exact k1

theorem test2 
    (f : ∀ A : Arith.World, A.N → A.N → Prop)
    (d : Arith.Def (column 2) (fun A z => f A (z 0) (z 1)))
    {a0 a1 : X → M.N} (k0 : Numeric H τ a0) (k1 : Numeric H τ a1) :
    Ground H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z) (a1 z)) := by
  refine numeric_test (t:=t) d (u:=fun z : X => ![a0 z,a1 z]) ?_
  intro i
  change Fin 2 at i
  fin_cases i
  · exact k0
  · exact k1


#print axioms op2
#print axioms test2
theorem op3 [_root_.Countable M.R] [_root_.Countable M.F] 
    (f : ∀ A : Arith.World, A.N → A.N → A.N → A.N)
    (d : Arith.Term (column 3) (fun A z => f A (z 0) (z 1) (z 2)))
    {a0 a1 a2 : X → M.N} (k0 : Numeric H τ a0) (k1 : Numeric H τ a1) (k2 : Numeric H τ a2) :
    Numeric H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z) (a1 z) (a2 z)) := by
  refine numeric_term (t:=t) d (u:=fun z : X => ![a0 z,a1 z,a2 z]) ?_
  intro i
  change Fin 3 at i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2

theorem test3 
    (f : ∀ A : Arith.World, A.N → A.N → A.N → Prop)
    (d : Arith.Def (column 3) (fun A z => f A (z 0) (z 1) (z 2)))
    {a0 a1 a2 : X → M.N} (k0 : Numeric H τ a0) (k1 : Numeric H τ a1) (k2 : Numeric H τ a2) :
    Ground H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z) (a1 z) (a2 z)) := by
  refine numeric_test (t:=t) d (u:=fun z : X => ![a0 z,a1 z,a2 z]) ?_
  intro i
  change Fin 3 at i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2

theorem op4 [_root_.Countable M.R] [_root_.Countable M.F] 
    (f : ∀ A : Arith.World, A.N → A.N → A.N → A.N → A.N)
    (d : Arith.Term (column 4) (fun A z => f A (z 0) (z 1) (z 2) (z 3)))
    {a0 a1 a2 a3 : X → M.N} (k0 : Numeric H τ a0) (k1 : Numeric H τ a1) (k2 : Numeric H τ a2) (k3 : Numeric H τ a3) :
    Numeric H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z) (a1 z) (a2 z) (a3 z)) := by
  refine numeric_term (t:=t) d (u:=fun z : X => ![a0 z,a1 z,a2 z,a3 z]) ?_
  intro i
  change Fin 4 at i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3

theorem test4 
    (f : ∀ A : Arith.World, A.N → A.N → A.N → A.N → Prop)
    (d : Arith.Def (column 4) (fun A z => f A (z 0) (z 1) (z 2) (z 3)))
    {a0 a1 a2 a3 : X → M.N} (k0 : Numeric H τ a0) (k1 : Numeric H τ a1) (k2 : Numeric H τ a2) (k3 : Numeric H τ a3) :
    Ground H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z) (a1 z) (a2 z) (a3 z)) := by
  refine numeric_test (t:=t) d (u:=fun z : X => ![a0 z,a1 z,a2 z,a3 z]) ?_
  intro i
  change Fin 4 at i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3

theorem op5 [_root_.Countable M.R] [_root_.Countable M.F] 
    (f : ∀ A : Arith.World, A.N → A.N → A.N → A.N → A.N → A.N)
    (d : Arith.Term (column 5) (fun A z => f A (z 0) (z 1) (z 2) (z 3) (z 4)))
    {a0 a1 a2 a3 a4 : X → M.N} (k0 : Numeric H τ a0) (k1 : Numeric H τ a1) (k2 : Numeric H τ a2) (k3 : Numeric H τ a3) (k4 : Numeric H τ a4) :
    Numeric H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z) (a1 z) (a2 z) (a3 z) (a4 z)) := by
  refine numeric_term (t:=t) d (u:=fun z : X => ![a0 z,a1 z,a2 z,a3 z,a4 z]) ?_
  intro i
  change Fin 5 at i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4

theorem test5 
    (f : ∀ A : Arith.World, A.N → A.N → A.N → A.N → A.N → Prop)
    (d : Arith.Def (column 5) (fun A z => f A (z 0) (z 1) (z 2) (z 3) (z 4)))
    {a0 a1 a2 a3 a4 : X → M.N} (k0 : Numeric H τ a0) (k1 : Numeric H τ a1) (k2 : Numeric H τ a2) (k3 : Numeric H τ a3) (k4 : Numeric H τ a4) :
    Ground H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z) (a1 z) (a2 z) (a3 z) (a4 z)) := by
  refine numeric_test (t:=t) d (u:=fun z : X => ![a0 z,a1 z,a2 z,a3 z,a4 z]) ?_
  intro i
  change Fin 5 at i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4

theorem op6 [_root_.Countable M.R] [_root_.Countable M.F] 
    (f : ∀ A : Arith.World, A.N → A.N → A.N → A.N → A.N → A.N → A.N)
    (d : Arith.Term (column 6) (fun A z => f A (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)))
    {a0 a1 a2 a3 a4 a5 : X → M.N} (k0 : Numeric H τ a0) (k1 : Numeric H τ a1) (k2 : Numeric H τ a2) (k3 : Numeric H τ a3) (k4 : Numeric H τ a4) (k5 : Numeric H τ a5) :
    Numeric H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z) (a1 z) (a2 z) (a3 z) (a4 z) (a5 z)) := by
  refine numeric_term (t:=t) d (u:=fun z : X => ![a0 z,a1 z,a2 z,a3 z,a4 z,a5 z]) ?_
  intro i
  change Fin 6 at i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5

theorem test6 
    (f : ∀ A : Arith.World, A.N → A.N → A.N → A.N → A.N → A.N → Prop)
    (d : Arith.Def (column 6) (fun A z => f A (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)))
    {a0 a1 a2 a3 a4 a5 : X → M.N} (k0 : Numeric H τ a0) (k1 : Numeric H τ a1) (k2 : Numeric H τ a2) (k3 : Numeric H τ a3) (k4 : Numeric H τ a4) (k5 : Numeric H τ a5) :
    Ground H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z) (a1 z) (a2 z) (a3 z) (a4 z) (a5 z)) := by
  refine numeric_test (t:=t) d (u:=fun z : X => ![a0 z,a1 z,a2 z,a3 z,a4 z,a5 z]) ?_
  intro i
  change Fin 6 at i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5

theorem op7 [_root_.Countable M.R] [_root_.Countable M.F] 
    (f : ∀ A : Arith.World, A.N → A.N → A.N → A.N → A.N → A.N → A.N → A.N)
    (d : Arith.Term (column 7) (fun A z => f A (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6)))
    {a0 a1 a2 a3 a4 a5 a6 : X → M.N} (k0 : Numeric H τ a0) (k1 : Numeric H τ a1) (k2 : Numeric H τ a2) (k3 : Numeric H τ a3) (k4 : Numeric H τ a4) (k5 : Numeric H τ a5) (k6 : Numeric H τ a6) :
    Numeric H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z) (a1 z) (a2 z) (a3 z) (a4 z) (a5 z) (a6 z)) := by
  refine numeric_term (t:=t) d (u:=fun z : X => ![a0 z,a1 z,a2 z,a3 z,a4 z,a5 z,a6 z]) ?_
  intro i
  change Fin 7 at i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5
  · exact k6

theorem test7 
    (f : ∀ A : Arith.World, A.N → A.N → A.N → A.N → A.N → A.N → A.N → Prop)
    (d : Arith.Def (column 7) (fun A z => f A (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6)))
    {a0 a1 a2 a3 a4 a5 a6 : X → M.N} (k0 : Numeric H τ a0) (k1 : Numeric H τ a1) (k2 : Numeric H τ a2) (k3 : Numeric H τ a3) (k4 : Numeric H τ a4) (k5 : Numeric H τ a5) (k6 : Numeric H τ a6) :
    Ground H τ (fun z => f (Arith.model D.B.ar.raw t) (a0 z) (a1 z) (a2 z) (a3 z) (a4 z) (a5 z) (a6 z)) := by
  refine numeric_test (t:=t) d (u:=fun z : X => ![a0 z,a1 z,a2 z,a3 z,a4 z,a5 z,a6 z]) ?_
  intro i
  change Fin 7 at i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5
  · exact k6

#print axioms op7
#print axioms test7
end GapStudy.ThreeSort.Local.Obj.Lab
