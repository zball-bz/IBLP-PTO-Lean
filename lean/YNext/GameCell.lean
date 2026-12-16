import YNext.GameAddLong
import PanelGrow.Reply

/-! The work rows and their model-internal families, in the bounded
language used by the 02 game. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}

variable {n₀ p₀ q₀ : B.N}


theorem arith_head {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.head B.A (u0 y)) :=
  unary (F:=Arith.Moves.head) @Arith.Moves.head_def h0

theorem arith_father {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.father B.A (u0 y)) :=
  unary (F:=Arith.Moves.father) @Arith.Moves.father_def h0

theorem arith_pile {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.pile B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.pile) @Arith.Moves.pile_def h0 h1

theorem arith_shortStep {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.shortStep B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.shortStep) @Arith.Moves.shortStep_def h0 h1

theorem arith_baseRow {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.baseRow B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.baseRow) @Arith.Moves.baseRow_def h0 h1

theorem arith_countNew {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.countNew B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.countNew) @Arith.Moves.countNew_def h0 h1

theorem arith_familyTable {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.familyTable B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.familyTable) @Arith.Moves.familyTable_def h0 h1

theorem arith_member {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.member B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.member) @Arith.Moves.member_def h0 h1 h2

theorem arith_rowAt {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.rowAt B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.rowAt) @Arith.Moves.rowAt_def h0 h1 h2

theorem arith_chain {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.chain B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.chain) @Arith.Moves.chain_def h0 h1 h2

theorem arith_laterRow {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.laterRow B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.laterRow) @Arith.Moves.laterRow_def h0 h1 h2

theorem arith_result {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.result B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.result) @Arith.Moves.result_def h0 h1 h2

theorem arith_boards {u0 u1 u2 u3 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) :
    Number B Γ (fun y => Arith.Moves.boards B.A (u0 y) (u1 y) (u2 y) (u3 y)) :=
  operation4 (F:=Arith.Moves.boards) @Arith.Moves.boards_def h0 h1 h2 h3

theorem arith_Work {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Work B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Work) @Arith.Moves.Work_def h0 h1

theorem arith_Liftable {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Liftable B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Liftable) @Arith.Moves.Liftable_def h0 h1

theorem arith_Exit {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Def B.H Γ (fun y => Arith.Moves.Exit B.A (u0 y) (u1 y) (u2 y)) :=
  predicate3 (F:=Arith.Moves.Exit) @Arith.Moves.Exit_def h0 h1 h2

theorem arith_NextRow {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Def B.H Γ (fun y => Arith.Moves.NextRow B.A (u0 y) (u1 y) (u2 y)) :=
  predicate3 (F:=Arith.Moves.NextRow) @Arith.Moves.NextRow_def h0 h1 h2

theorem arith_shut {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Def B.H Γ (fun y => Arith.Moves.shut B.A (u0 y) (u1 y) (u2 y)) :=
  predicate3 (F:=Arith.Moves.shut) @Arith.Moves.shut_def h0 h1 h2

theorem arith_Cell {u0 u1 u2 u3 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) :
    Def B.H Γ (fun y => Arith.Moves.Cell B.A (u0 y) (u1 y) (u2 y) (u3 y)) :=
  predicate4 (F:=Arith.Moves.Cell) @Arith.Moves.Cell_def h0 h1 h2 h3

theorem arith_Flight {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Def B.H Γ (fun y => Arith.Moves.Flight B.A (u0 y) (u1 y) (u2 y)) :=
  predicate3 (F:=Arith.Moves.Flight) @Arith.Moves.Flight_def h0 h1 h2

theorem arith_Scan {u0 u1 u2 u3 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) :
    Def B.H Γ (fun y => Arith.Moves.Scan B.A (u0 y) (u1 y) (u2 y) (u3 y)) :=
  predicate4 (F:=Arith.Moves.Scan) @Arith.Moves.Scan_def h0 h1 h2 h3

theorem arith_Growth {u0 u1 u2 u3 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) :
    Def B.H Γ (fun y => Arith.Moves.Growth B.A (u0 y) (u1 y) (u2 y) (u3 y)) :=
  predicate4 (F:=Arith.Moves.Growth) @Arith.Moves.Growth_def h0 h1 h2 h3

end
end YNext.Inside.Language
