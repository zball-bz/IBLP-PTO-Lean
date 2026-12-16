import ZThree.ReflectedSupply

/-! The board after the preceding whole blocks. The arithmetic
payload is the actual block of the original diagram with one
more last row. All positions and open composite equalities of
that preceding transition are retained. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {R n : (digits D t).N}
noncomputable def nextBlock (d : Obj D) (R n : M.N) :=
  Arith.Moves.block A (sheet d) R n

def Prior (d : Obj D) (R n : (A).N) (w : Obj D) :=
  (n=0 ∧ w=d) ∨ ∃ m : (A).N, n=m+1 ∧ Carried t d (nextBlock t d R m) w

def AtBlock (v : Generic W K P) (G : Obj D) (θ : Query) (c r d : Obj D)
    (R n : (A).N) :=
  ∃ y, before y c ∧ v.marking (G:=G) θ c r y ∧ Prior t d R n (actualCode c y)

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem cert_nextBlock (p : Datum H τ x) (q : Numeric H τ a) (r : Numeric H τ b) :
    Numeric H τ (fun z => nextBlock t (x z) (a z) (b z)) :=
  op3 (t:=t) Arith.Moves.block (block_def (coord (n:=3) 0) (coord (n:=3) 1) (coord (n:=3) 2))
    (cert_sheet p) q r

theorem cert_Prior (p : Datum H τ x) (q : Numeric H τ a) (r : Numeric H τ b) (s : Datum H τ y) :
    Ground H τ (fun z => Prior t (x z) (a z) (b z) (y z)) := by
  unfold Prior
  lab_form

theorem cert_AtBlock (h : Datum H τ x) (j : Datum H τ y) (p : Datum H τ z)
    (q : Numeric H τ a) (r : Numeric H τ b) :
    Statement H τ (fun v θ _ i => AtBlock t v G θ (x i) (y i) (z i) (a i) (b i)) := by
  unfold AtBlock
  lab_form

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Prior.numeric {t} {R n : (digits D t).N} (h : Prior t d R n w) :
    Previous (digits D t) (sheet d) R n (sheet w) := by
  rcases h with ⟨rfl,rfl⟩|⟨m,e,s⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨m,e,s.numeric⟩

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem reached_iff {v : Generic W K P} {c r : Obj D} {θ : Query} :
    AtBlock t v G θ c r d R n ↔ ∃ w, Prior t d R n w ∧ Cert v G θ c r w :=
  ⟨fun ⟨y,b,m,p⟩ => ⟨_,p,y,b,m,rfl⟩,fun ⟨_,p,y,b,m,e⟩ =>
    ⟨y,b,m,e ▸ p⟩⟩

#print axioms cert_AtBlock
end GapStudy.ThreeSort.Local.Obj.Lab
