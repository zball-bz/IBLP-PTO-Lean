import ZThree.LabFields

/-! Numerical operations and weakenings used by the syntactic
checker for records. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}


open scoped Arith.Moves
variable {Q : X → Prop} {F : X → Obj D → Prop} {Q' : X → M.N → Prop}

theorem Numeric.le (t : History.TrueArithmetic M)
    {a b : X → (digits D t).N} (m : Numeric H τ a) (k : Numeric H τ b) :
    Ground H τ (fun z => a z ≤ b z) :=
  test2 (t:=t) (fun _ x y => x≤y)
    (Arith.Moves.le_def (coord (n:=2) 0) (coord (n:=2) 1)) m k

theorem Numeric.lt (t : History.TrueArithmetic M)
    {a b : X → (digits D t).N} (m : Numeric H τ a) (k : Numeric H τ b) :
    Ground H τ (fun z => a z < b z) :=
  test2 (t:=t) (fun _ x y => x<y)
    (Arith.Moves.lt_def (coord (n:=2) 0) (coord (n:=2) 1)) m k

theorem Numeric.add [_root_.Countable M.R] [_root_.Countable M.F] (t : History.TrueArithmetic M)
    {a b : X → (digits D t).N} (m : Numeric H τ a) (k : Numeric H τ b) :
    Numeric H τ (fun z => a z + b z) :=
  op2 (t:=t) (fun _ x y => x+y)
    (Arith.Moves.add_def (coord (n:=2) 0) (coord (n:=2) 1)) m k

theorem Numeric.sub [_root_.Countable M.R] [_root_.Countable M.F] (t : History.TrueArithmetic M)
    {a b : X → (digits D t).N} (m : Numeric H τ a) (k : Numeric H τ b) :
    Numeric H τ (fun z => a z - b z) :=
  op2 (t:=t) (fun _ x y => x-y)
    (Arith.Moves.sub_def (coord (n:=2) 0) (coord (n:=2) 1)) m k

theorem Numeric.succ [_root_.Countable M.R] [_root_.Countable M.F] (t : History.TrueArithmetic M)
    (m : Numeric H τ a) :
    Numeric H τ (fun z => D.B.succ (a z)) :=
  op1 (t:=t) (fun A x => A.raw.S x) (coord (n:=1) 0).succ m

theorem Numeric.neq (m : Numeric H τ a) (k : Numeric H τ b) :
    Ground H τ (fun z => a z ≠ b z) := (Numeric.eq m k).neg

theorem Numeric.zero : Numeric H τ (fun _ => D.B.zero) := Datum.top
theorem Numeric.one : Numeric H τ (fun _ => D.B.one) := Datum.tag 1

theorem Numeric.num (n : ℕ) : Numeric H τ (fun _ => OmegaY.PTO.Sentence.num D.B.ar.raw n) :=
  Datum.tag n

theorem Numeric.up {a : X × Obj D → M.N} (q : ∀ z, a z=a (z.1,top D))
    (p : Numeric H τ (fun z => a (z,top D))) : Numeric H (extra τ) a :=
  (funext q : a=fun z => a (z.1,top D)) ▸
    (show Numeric H (extra τ) (fun z => a (z.1,top D)) from p.fst)

theorem Datum.up {a : X × Obj D → Obj D} (q : ∀ z, a z=a (z.1,Lab.top D))
    (p : Datum H τ (fun z => a (z,Lab.top D))) : Datum H (extra τ) a :=
  (funext q : a=fun z => a (z.1,Lab.top D)) ▸
    (show Datum H (extra τ) (fun z => a (z.1,Lab.top D)) from p.fst)

theorem Ground.exNum (r : Ground H (extra τ) (fun z => Q' z.1 (digit z.2))) :
    Ground H τ (fun z => ∃ i, Q' z i) :=
  Statement.existsNum (Q:=fun _ _ _ => Q') r

theorem Ground.allNum (r : Ground H (extra τ) (fun z => Q' z.1 (digit z.2))) :
    Ground H τ (fun z => ∀ i, Q' z i) :=
  Statement.allNum (Q:=fun _ _ _ => Q') r

#print axioms Numeric.add
end GapStudy.ThreeSort.Local.Obj.Lab
