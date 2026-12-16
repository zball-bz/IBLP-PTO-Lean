/-
Adapted from OneYTruth/BareGap/Minimal.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WWordTruth

/-! Minimal representatives for definable predicates in the truncated quotient. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Limit H} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open NameEval BoundedDef Parse
namespace Model
variable {S : Names.System (Index H k) (Symbol H k)}
    {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P} (M : Model H b S P)
    {Q : S.Obj → Prop} {R : S.Obj → S.Obj → Prop}

theorem apply_unary (d : C.Unary Q) {Y : Type} {Δ : Set (Y → U)} {u : Y → S.Obj}
    (a : C.Computed Δ u) : Def V Δ (fun y => Q (u y)) := by
  have r := Coding.Computed.ex (C := C) (P := fun y z => u y = z ∧ Q z)
    (((a.fst _).eq (Coding.Computed.new C Δ)).and
      (d.comp (a := Prod.snd) (Term.snd _ _)))
  exact r.congr fun _ => by simp

include M
theorem path {x y : S.Obj} {n : ℕ} {i : Index H k} (h : Parse.Descent.Path P n x y)
    (m : x ∈ S.level i) : y ∈ S.level i := by
  induction n generalizing x with
  | zero => exact (show x = y from h) ▸ m
  | succ _ ih =>
    obtain ⟨z,l,t⟩ := h
    rw [M.rows.member] at l
    exact ih t (S.transitive l m)

theorem least (q : NameRead S C) (st : S.stage = Prod.fst)
    (d : C.Unary Q) (non : ∃ x, Q x) :
    ∃ x, Q x ∧ ∀ n y, Parse.Descent.Path P (n+1) x y → ¬Q y := by
  obtain ⟨x,p⟩ := non
  obtain ⟨u,rfl⟩ := S.onto x
  obtain ⟨v,h,_,l⟩ := q.least st (Q := Q) (fun a => apply_unary d a) u p
  refine ⟨_,h,?_⟩
  rintro n y ⟨z,m,r⟩ e
  rw [M.rows.member] at m
  obtain ⟨w,t,rfl⟩ := M.path r (S.earlier m)
  exact l w t e

theorem induction (q : NameRead S C) (st : S.stage = Prod.fst) (d : C.Unary Q)
    (step : ∀ x, (∀ y, Mem P y x → Q y) → Q x) : ∀ x, Q x := by
  intro x
  by_contra no
  have neg : C.Unary (fun x => ¬Q x) := Def.neg d
  obtain ⟨u,h,n⟩ := M.least q st neg ⟨x,no⟩
  exact h (step _ fun y t => not_not.mp (n 0 _ ⟨y,t,rfl⟩))

theorem differences (q : NameRead S C) (st : S.stage = Prod.fst) (r : C.Binary R) (a t : S.Obj) :
    Differences P a R (Graph.Entry P t) := by
  intro b _ h
  have d : C.Unary (fun f => Mem P f b ∧ ¬Agree P a R (Graph.Entry P t) f) := by
    refine Coding.Unary.old ?_
    intro Y Δ u e
    exact (e.mem (Coding.Computed.const C b)).and (e.agreement r a t).neg
  obtain ⟨f,⟨m,l⟩,earlier⟩ := M.least q st d h
  exact ⟨f,m,l,
    fun u j path => Classical.byContradiction fun n => earlier 3 _ path ⟨j,n⟩,
    fun u j path => Classical.byContradiction fun n => earlier 5 _ path ⟨j,n⟩⟩


#print axioms induction
#print axioms differences
end Model

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

