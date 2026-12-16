import YNext.MultiSiblings
import PanelGrow.Reply

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}
open Hull (Core Low Rich)
variable {δ : Hull.Gate B}


omit [Dimension B] in
section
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

theorem Lawful.owner_on (a : Lawful m s) (u : listed s i) (v : listed s j) (l : i≤j)
    (q : shut B.A (sheet s) i j) : (stamp m s i).owner=(stamp m s j).owner := by
  have t : Def B.H {Case.Val B} (fun j => listed s j → i≤j → shut B.A (sheet s) i j →
      (stamp m s i).owner=(stamp m s j).owner) := by
    have h := selfN B
    vector_form
  refine Case.strong _ t.forget ?_ _ v l q
  intro k ih b h w
  rcases h.eq_or_lt with rfl|e
  · rfl
  have y := a.stem.parent k b ((zero_bound B.A _).trans_lt e)
  have m := a.stem.tight _ _ _ y u e
  exact (ih _ y.lt y.left m (w.sub le_rfl y.lt.le)).trans
    ((a.edge _ _ y).2 (w _ b e le_rfl)).1

structure Aligned (δ : Hull.Gate B) (m : ℕ) (s : B.O) (r : B.N) : Prop where
  work : Work B.A (sheet s) r
  origin : start B.A (sheet s) (minPt B.A r)
  owner : (stamp m s (minPt B.A r)).owner=δ.val
  cells : ∀ i j k, Cell B.A r i j k → stamp m s k=(rise δ).shiftTime (stamp m s i)

def placeAt (δ : Hull.Gate B) (m : ℕ) (s : B.O) (i : B.N) :=
  (rise δ).shiftTime (stamp m s i)

theorem view_Aligned (δ : Hull.Gate B) (m : ℕ) (h : Object B Γ u) (p : Number B Γ x) :
    Def B.H Γ (fun z => Aligned δ m (u z) (x z)) := by
  have t : Def B.H Γ (fun z => Work B.A (sheet (u z)) (x z) ∧
      start B.A (sheet (u z)) (minPt B.A (x z)) ∧
      (stamp m (u z) (minPt B.A (x z))).owner=δ.val ∧
      ∀ i j k, Cell B.A (x z) i j k → stamp m (u z) k=(rise δ).shiftTime (stamp m (u z) i)) := by
    vector_form
  exact t.congr fun _ => ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun a => ⟨a.work,a.origin,a.owner,a.cells⟩⟩

theorem view_placeAt (δ : Hull.Gate B) (m : ℕ) (h : Object B Γ u) (p : Number B Γ x) :
    Seen B Γ (fun z => placeAt δ m (u z) (x z)) := view_shiftTime _ (view_stamp h p _)

namespace Aligned
variable (x₀ : Aligned δ m s r) (a : Lawful m s)
include x₀

theorem head_start : start B.A (sheet s) (Arith.Moves.head B.A r) := x₀.work.lead.mpr x₀.origin

include a
theorem inherits (u : listed s i) (l : minPt B.A r≤ i) (h : i≤pivot B.A r) :
    (stamp m s i).owner=δ.val :=
  (a.owner_on x₀.work.first u l (x₀.work.shutL.sub le_rfl h)).symm.trans x₀.owner

theorem pivot_owner : (stamp m s (pivot B.A r)).owner=δ.val :=
  x₀.inherits a x₀.work.cut x₀.work.form.lt.le le_rfl

theorem center_owner (v : ¬start B.A (sheet s) (center B.A r)) :
    (stamp m s (center B.A r)).owner=δ.val :=
  ((a.edge _ _ x₀.work.central).2 v).1.symm.trans (x₀.pivot_owner a)

theorem pairing : Pairing δ m s r := by
  refine ⟨(x₀.pivot_owner a).le,fun _ u l =>
    (a.before_start x₀.work.first x₀.origin u l).trans_eq x₀.owner,?_⟩
  intro i n l p
  obtain ⟨j,k,t⟩ := x₀.work.cell a.stem n l p
  rw [(cell_data _ _ _ _ _ _ x₀.work.form t).2.2.2.2.2.2]
  exact x₀.cells _ _ _ t

omit a in
theorem good (z₀ : Game T R) (q : Locked T R δ) (h : Clear T R s) :
    T.good (pile B.A (sheet s) r) :=
  h.duet z₀ q (x₀.work.usable h.1.route) (x₀.pairing h.1)

end Aligned

#print axioms Aligned.good
end
end YNext.Inside.Language.Multi
