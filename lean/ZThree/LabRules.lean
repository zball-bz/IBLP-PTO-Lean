import ZThree.LabOperators

/-! Specialized binder rules so the checker can read actual
membership and canonical order directly. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

variable {Q : X → Obj D → Prop}
    {R : Generic W K P → Query → Obj D → X → Obj D → Prop}

theorem Ground.someMem (p : Datum H τ x)
    (d : Ground H (extra τ) (fun z => Q z.1 z.2)) :
    Ground H τ (fun z => ∃ y, Obj.mem y (x z) ∧ Q z y) :=
  Statement.some (Q:=fun _ _ _ => Q) false p d

theorem Ground.someEarlier (p : Datum H τ x)
    (d : Ground H (extra τ) (fun z => Q z.1 z.2)) :
    Ground H τ (fun z => ∃ y, Obj.before y (x z) ∧ Q z y) :=
  Statement.some (Q:=fun _ _ _ => Q) true p d

theorem Ground.allMem (p : Datum H τ x)
    (d : Ground H (extra τ) (fun z => Q z.1 z.2)) :
    Ground H τ (fun z => ∀ y, Obj.mem y (x z) → Q z y) :=
  Statement.all (Q:=fun _ _ _ => Q) false p d

theorem Ground.allEarlier (p : Datum H τ x)
    (d : Ground H (extra τ) (fun z => Q z.1 z.2)) :
    Ground H τ (fun z => ∀ y, Obj.before y (x z) → Q z y) :=
  Statement.all (Q:=fun _ _ _ => Q) true p d

theorem Rigid.someMem (p : Datum H τ x)
    (d : Rigid H (extra τ) (fun z => Q z.1 z.2)) :
    Rigid H τ (fun z => ∃ y, Obj.mem y (x z) ∧ Q z y) :=
  Rigid.some (F:=Q) false p d

theorem Rigid.someEarlier (p : Datum H τ x)
    (d : Rigid H (extra τ) (fun z => Q z.1 z.2)) :
    Rigid H τ (fun z => ∃ y, Obj.before y (x z) ∧ Q z y) :=
  Rigid.some (F:=Q) true p d

theorem Rigid.allMem (p : Datum H τ x)
    (d : Rigid H (extra τ) (fun z => Q z.1 z.2)) :
    Rigid H τ (fun z => ∀ y, Obj.mem y (x z) → Q z y) :=
  Rigid.all (F:=Q) false p d

theorem Rigid.allEarlier (p : Datum H τ x)
    (d : Rigid H (extra τ) (fun z => Q z.1 z.2)) :
    Rigid H τ (fun z => ∀ y, Obj.before y (x z) → Q z y) :=
  Rigid.all (F:=Q) true p d

theorem Statement.someMem (p : Datum H τ x)
    (d : Statement H (extra τ) (fun v φ b z => R v φ b z.1 z.2)) :
    Statement H τ (fun v φ b z => ∃ y, Obj.mem y (x z) ∧ R v φ b z y) :=
  Statement.some (Q:=R) false p d

theorem Statement.someEarlier (p : Datum H τ x)
    (d : Statement H (extra τ) (fun v φ b z => R v φ b z.1 z.2)) :
    Statement H τ (fun v φ b z => ∃ y, Obj.before y (x z) ∧ R v φ b z y) :=
  Statement.some (Q:=R) true p d

theorem Statement.allMem (p : Datum H τ x)
    (d : Statement H (extra τ) (fun v φ b z => R v φ b z.1 z.2)) :
    Statement H τ (fun v φ b z => ∀ y, Obj.mem y (x z) → R v φ b z y) :=
  Statement.all (Q:=R) false p d

theorem Statement.allEarlier (p : Datum H τ x)
    (d : Statement H (extra τ) (fun v φ b z => R v φ b z.1 z.2)) :
    Statement H τ (fun v φ b z => ∀ y, Obj.before y (x z) → R v φ b z y) :=
  Statement.all (Q:=R) true p d

theorem Numeric.coordinate (m : Numeric H τ a) :
    Datum H τ (fun z => natObj D (a z)) := m

theorem Numeric.from_digit (p : Datum H τ x) : Numeric H τ (fun z => digit (x z)) := p.digit

theorem Datum.same (h : Datum H τ x) : Datum H τ x := h

theorem Statement.promote {Q : X → Prop} (k : Ground H τ Q) :
    Statement H τ (fun _ _ _ => Q) := k

theorem Rigid.neq (p : Datum H τ x) (q : Datum H τ y) :
    Rigid H τ (fun z => x z ≠ y z) := (Rigid.eq p q).neg

end GapStudy.ThreeSort.Local.Obj.Lab
