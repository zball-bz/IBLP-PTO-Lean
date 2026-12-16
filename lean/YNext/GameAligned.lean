import YNext.GameCell

/-! Agreement of an actual work row with the lifted source
segment. The old cut owner need only be specified at the first
point of that segment. -/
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


theorem Lawful.owner_on (a : Lawful m s) (u : listed s i) (v : listed s j) (l : i≤j)
    (q : shut B.A (sheet s) i j) : (stamp m s i).owner=(stamp m s j).owner := by
  have t : Def B.H {Case.Val B} (fun j => listed s j → i≤j → shut B.A (sheet s) i j →
      (stamp m s i).owner=(stamp m s j).owner) := by
    have h := selfN B
    inside_form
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
    inside_form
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
end YNext.Inside.Language
