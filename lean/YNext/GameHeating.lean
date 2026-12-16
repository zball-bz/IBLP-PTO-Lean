import YNext.GameNative

/-! The marks obtained by reading the new family give exactly
the marked answer required by the old test. The inserted digits
agree even though the two endpoints use different owners. -/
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



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

namespace Native
variable (n₀ : Native T R δ s r k g f)
local notation "N" => countNew B.A k (sheet s)
local notation "Y₀" => familyTable B.A k (sheet s)
local notation "L" => laterRow B.A (sheet f) Y₀
local notation "V₀" => result B.A k (sheet s) (sheet f)
local notation "W₀" => placeAt δ m s (center B.A r)
include n₀


theorem tag (w : ChainMarks δ m f Y₀ (N+1) l) (q : i≤N) :
    stamp m l (φ B.A k (nxt B.A (sheet s))+i)=
      placeAt δ m f (part B.A k (sheet s) (sheet f) (center B.A r) i) := by
  have e := (w.fresh i (lt_succ.mpr q)).2
  rw [n₀.got.receipt.endLine,n₀.grown.scan.actual,Arith.Moves.member,
    (n₀.grown.scan.steps q).1] at e
  exact e

theorem resumes (w : ChainMarks δ m f Y₀ (N+1) l) :
    Resumes f l (placeAt δ m s (pivot B.A r)) := by
  have b : sheet l=V₀ := w.sheet_eq
  refine ⟨by rw [b];exact n₀.grown.base,w.carry,?_⟩
  have e := (w.fresh 0 (lt_succ.mpr (zero_bound B.A _))).2
  rw [add_zero,n₀.grown.scan.actual] at e
  exact e.trans (Aligned.fixed_pay n₀.got n₀.grown.scan)

theorem fresh (p : Joins δ m s r d) (w : ChainMarks δ m f Y₀ (N+1) l) :
    FreshFill m s d k l := by
  intro _ j a e
  have t := n₀.grown
  have c := t.scan
  have b : sheet l=V₀ := w.sheet_eq
  rw [p.1,b,t.amount] at e
  have g := n₀.got
  have v := c.work.central
  have u := (zero_bound B.A _).trans_lt v.lt
  have u₀ := n₀.lawful.stem.below v.right
  have q := t.old.writes
  have h := g.receipt.change q.tack.early t.base t.live.1.stem v.right u
  have z : part B.A k (sheet d) (sheet l) (rho B.A (sheet d) (nxt B.A (sheet s))) j=
      part B.A k (sheet s) (sheet f) (center B.A r) j := by
    rw [p.1,b,t.before.2,Arith.Moves.part,Arith.Moves.part,h,q.tack.early.q u u₀]
  have l₀ := e.trans_eq c.size
  have j₀ : listed f (part B.A k (sheet s) (sheet f) (center B.A r) j) :=
    ((g.receipt.arc v.right u).step l₀).left
  have d₀ := n₀.cap.1.center_owner n₀.lawful n₀.cap.2
  have r₀ := g.interior n₀.lawful v.right u n₀.cap.2 t.red a l₀
  rw [p.2.placed,z,w.carry _ j₀,n₀.tag w e]
  refine ⟨(lift_owner (r₀.1.trans d₀)).trans
      (lift_owner (n₀.cap.1.pivot_owner n₀.lawful)).symm,rfl,?_,rfl⟩
  exact lift_below (r₀.1.trans d₀) ((r₀.2.2.1.trans_le (Moment.below _)).trans_eq d₀)

theorem answer (p : Joins δ m s r d) (w : ChainMarks δ m f Y₀ (N+1) l)
    (a : Lawful m l) (q : Offer m d k g) : Use m d k g l := by
  refine n₀.got.answer p.2 (n₀.resumes w) a (n₀.fresh p w) ?_
  have v : sheet l=V₀ := w.sheet_eq
  rw [v,p.1]
  rw [Offer,p.1] at q
  exact n₀.grown.step q.1 q.2.1 n₀.got.low

#print axioms answer
end Native
end
end YNext.Inside.Language
