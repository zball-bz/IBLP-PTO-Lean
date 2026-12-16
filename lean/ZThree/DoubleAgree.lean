import ZThree.DoubleWritten

/-! The evaluation on arbitrary object parameters reads only
finitely many columns. This permits one finite tuple as input to
the existential-capture operation, independent of the cut. -/
namespace GapStudy.ThreeSort.Double
open Function Local Local.Obj Local.Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {r n j : ℕ} {P Q : Obj D → Prop} {a b t x y : Obj D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
open Tagged
namespace Fields
variable {s v : Fields D}

def Agree (s v : Fields D) (n : ℕ) :=
  ∀ i, i<n → s.n i=v.n i ∧ s.r i=v.r i ∧ s.f i=v.f i

namespace Agree
variable (e : Agree s v n)
include e
omit [OrderedBasis D]

theorem mono (l : j≤n) : Agree s v j := fun _ h => e _ (h.trans_le l)

theorem bind (k : Kind) (x : Obj D) : Agree (s.bind k x) (v.bind k x) n := by
  intro i b
  cases k with
  | num =>
    refine ⟨?_,(e _ b).2⟩
    cases i with
    | zero => rfl
    | succ i => exact (e _ (Nat.lt_of_succ_lt b)).1
  | real =>
    refine ⟨(e _ b).1,?_,(e _ b).2.2⟩
    cases i with
    | zero => rfl
    | succ i => exact (e _ (Nat.lt_of_succ_lt b)).2.1

theorem top (x : Obj D) : Agree (s.top x) (v.top x) n := by
  intro i b
  refine ⟨(e _ b).1,(e _ b).2.1,?_⟩
  cases i with
  | zero => rfl
  | succ i => exact (e _ (Nat.lt_of_succ_lt b)).2.2
end Agree
end Fields

namespace Frame
variable (A : Frame W) {s v : Fields D}

theorem low_transport (p : Low) (e : Fields.Agree s v (lowWidth p)) :
    A.value s p ↔ A.value v p := by
  induction p generalizing s v with
  | eq i j =>
    rw [value,value,(e i (by rw [lowWidth];omega)).1,(e j (by rw [lowWidth];omega)).1]
  | rel k i j =>
    rw [value,value,(e i (by rw [lowWidth];omega)).1,(e j (by rw [lowWidth];omega)).1]
  | mem i j =>
    rw [value,value,(e i (by rw [lowWidth];omega)).1,(e j (by rw [lowWidth];omega)).2.1]
  | elem i j =>
    rw [value,value,(e i (by rw [lowWidth];omega)).2.1,(e j (by rw [lowWidth];omega)).2.2]
  | neg _ ih => exact not_congr (ih e)
  | and _ _ ih jh => exact and_congr (ih (e.mono (Nat.le_max_left ..))) (jh (e.mono (Nat.le_max_right ..)))
  | all k _ ih => exact forall_congr' fun x => imp_congr_right fun _ => ih (e.bind k x)

theorem transport (P : Obj D → Prop) (p : Front) (e : Fields.Agree s v (span p)) :
    A.answer P s p ↔ A.answer P v p := by
  induction p generalizing s v with
  | leaf p => exact A.low_transport _ e
  | bind b p ih =>
    rw [span_bind] at e
    cases b with
    | false => exact exists_congr fun x => and_congr_right fun _ =>
        and_congr_right fun _ => ih (e.top x)
    | true => exact forall_congr' fun x => imp_congr_right fun _ =>
        imp_congr_right fun _ => ih (e.top x)

theorem written_transport (k : Kind) (p : Front) (e : Fields.Agree s v (span p))
    (u : A.written t s k p y) : A.written t v k p y :=
  ⟨u.1,fun x l => (u.2 x l).trans (A.transport _ _ (e.bind k x))⟩

end Frame
#print axioms Frame.written_transport
end GapStudy.ThreeSort.Double
