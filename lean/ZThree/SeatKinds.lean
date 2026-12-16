import ZThree.SeatEntry
import PanelRoot.Build

/-! Two numerical classes of sealed rows. In the A class the
renewed height may change. In the B class the height is an
external numeral and it is preserved under every receipt. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}

open Terms

theorem cert_ASeat {a0 a1 a2 a3 a4 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) (h4 : Numeric H τ a4) :
    Ground H τ (fun u => Arith.Moves.ASeat (digits D t) (a0 u) (a1 u) (a2 u) (a3 u) (a4 u)) :=
  test5 (t:=t) Arith.Moves.ASeat
    (Arith.Moves.ASeat_def (coord (n:=5) 0) (coord (n:=5) 1) (coord (n:=5) 2) (coord (n:=5) 3) (coord (n:=5) 4)) h0 h1 h2 h3 h4

theorem cert_BSeat {a0 a1 a2 a3 a4 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2) (h3 : Numeric H τ a3) (h4 : Numeric H τ a4) :
    Ground H τ (fun u => Arith.Moves.BSeat (digits D t) (a0 u) (a1 u) (a2 u) (a3 u) (a4 u)) :=
  test5 (t:=t) Arith.Moves.BSeat
    (Arith.Moves.BSeat_def (coord (n:=5) 0) (coord (n:=5) 1) (coord (n:=5) 2) (coord (n:=5) 3) (coord (n:=5) 4)) h0 h1 h2 h3 h4


variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem cert_sealedAt {a0 a1 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) :
    Numeric H τ (fun u => Arith.Moves.sealedAt (digits D t) (a0 u) (a1 u)) :=
  op2 (t:=t) Arith.Moves.sealedAt
    (Arith.Moves.sealedAt_def (coord (n:=2) 0) (coord (n:=2) 1)) h0 h1


inductive SeatKind where
  | tower
  | flat (j : ℕ)

namespace SeatKind
def price : SeatKind → ℕ
  | .tower => 1
  | .flat j => j+3

def accepts (κ : SeatKind) (U : Arith.World) (s a u m x : U.N) : Prop :=
  match κ with
  | .tower => ASeat U s a u m x
  | .flat j => BSeat U s a u m x ∧ m=Arith.number U j

variable {κ : SeatKind}

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem data (h : κ.accepts A n i₀ j₀ m x₀) :
    Stair A n i₀ j₀ m x₀ ∧ Live A n ∧ ¬hot A n (tip A n) ∧ Arith.Moves.slot A n j₀=1 ∧
      natObj D (Arith.Moves.slot A n (tip A n)+1)=tag D κ.price := by
  cases κ with
  | tower =>
    change ASeat A n i₀ j₀ m x₀ at h
    exact ⟨h.stair,h.live,h.cold,h.one,by erw [h.last,zero_add];rfl⟩
  | flat j =>
    change BSeat A n i₀ j₀ m x₀ ∧ m=Arith.number A j at h
    refine ⟨h.1.stair,h.1.live,h.1.cold,h.1.one,?_⟩
    erw [h.1.tip_cost,h.2,Arith.Moves.add_one,Arith.Moves.add_one,Arith.Moves.add_one]
    rfl

omit [OrderedBasis D] [_root_.Countable M.R] [_root_.Countable M.F] in
theorem renew (h : κ.accepts A n i₀ j₀ m x₀) (q : Survey A k n l i₀ j₀ m x₀) :
    κ.accepts A l (Arith.Moves.φ A k i₀) (Arith.Moves.φ A k j₀)
      (seatSize A k n l m) (seatTable A k n m) := by
  cases κ with
  | tower => exact ASeat.receive h q
  | flat j =>
    change BSeat A n i₀ j₀ m x₀ ∧ m=Arith.number A j at h
    exact ⟨h.1.receive q,(h.1.same_length q).trans h.2⟩
end SeatKind

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem cert_accepts (κ : SeatKind) {a0 a1 a2 a3 a4 : X → M.N}
    (h0 : Numeric H τ a0) (h1 : Numeric H τ a1) (h2 : Numeric H τ a2)
    (h3 : Numeric H τ a3) (h4 : Numeric H τ a4) :
    Ground H τ (fun u => κ.accepts A (a0 u) (a1 u) (a2 u) (a3 u) (a4 u)) := by
  cases κ with
  | tower => exact cert_ASeat h0 h1 h2 h3 h4
  | flat j =>
    exact (cert_BSeat (t:=t) h0 h1 h2 h3 h4).and (h3.eq (Numeric.num j))

#print axioms SeatKind.renew

def Seated (t : History.TrueArithmetic M) (κ : SeatKind) (δ c d s : Obj D) :=
  Quiet t c (tag D κ.price) d s ∧ pos d (tip (digits D t) (sheet d))=c ∧
    ∃ a u m x, κ.accepts (digits D t) (sheet d) a u m x ∧ pos d a=δ ∧
      sheet s=sealedAt (digits D t) (sheet d) x

theorem support_seated (κ : SeatKind) (H : Gauge W K P G) (v : Generic W K P)
    {δ : Obj D} (x : W.has δ) (y : W.has c) :
    v.Supported (TwoArg D) (fun z => Seated t κ δ c z.1 z.2) := by
  refine support_pair_two H v (B:=Seated t κ) x y ?_
  unfold Seated
  lab_form

#print axioms support_seated
end GapStudy.ThreeSort.Local.Obj.Lab
