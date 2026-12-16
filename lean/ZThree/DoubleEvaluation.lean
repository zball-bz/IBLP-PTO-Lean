import ZThree.DoubleArithmetic

/-! One evaluation function on loose parameters covers the full
family sort and any bounded family region. -/
namespace GapStudy.ThreeSort.Double
open Function Local Local.Obj Local.Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {r n j : ℕ} {P Q : Obj D → Prop} {a b t x y : Obj D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
open Tagged

namespace Frame
variable (A : Frame W)

def answer (P : Obj D → Prop) (s : Fields D) : Front → Prop
  | .leaf p => A.value s p
  | .bind true p => ∀ x, P x → Sub x A.set → answer P (s.top x) p
  | .bind false p => ∃ x, P x ∧ Sub x A.set ∧ answer P (s.top x) p

def localRead (t : Obj D) := A.answer (fun x => mem x t)
def fullRead := A.answer W.has

theorem answer_iff {B : A.view.F → Prop} (d : ∀ x, P x → W.has x)
    (z : ∀ x : A.view.F, B x ↔ P x.val) (p : Front) (ρ : Env A.view) :
    A.answer P (A.code ρ) p ↔ read B ρ p := by
  induction p generalizing ρ with
  | leaf p => exact A.value_iff p ρ
  | bind c p ih =>
    have k (x : A.view.F) : A.answer P ((A.code ρ).top x.val) p ↔ read B (ρ.top x) p := by
      rw [←A.code_top,ih]
    cases c with
    | true =>
      exact ⟨fun h x a => (k x).mp (h _ ((z _).mp a) x.property.2),
        fun h x a l => (k ⟨x,d _ a,l⟩).mpr (h _ ((z _).mpr a))⟩
    | false =>
      exact ⟨fun ⟨x,a,l,q⟩ => ⟨⟨x,d _ a,l⟩,(z _).mpr a,(k _).mp q⟩,
        fun ⟨x,a,h⟩ => ⟨_,(z x).mp a,x.property.2,(k x).mpr h⟩⟩

theorem local_iff (w : W.has t) (p : Front) (ρ : Env A.view) :
    A.localRead t (A.code ρ) p ↔ read (A.region t) ρ p :=
  A.answer_iff (P:=fun x => mem x t) (fun _ => Scope.down w) (fun _ => Iff.rfl) p ρ

theorem full_iff (p : Front) (ρ : Env A.view) :
    A.fullRead (A.code ρ) p ↔ read (whole _) ρ p :=
  A.answer_iff (P:=W.has) (fun _ => id) (fun x => iff_of_true trivial x.property.1) p ρ

theorem local_plain {z : X → Obj D} (u : Mark W τ z) (p : Front)
    {s : X → Fields D} (h : Fields.Given W τ s) :
    Plain W τ (fun x => A.localRead (z x) (s x) p) := by
  induction p generalizing X with
  | leaf p => exact A.value_plain p h
  | bind b p ih =>
    have f := (h.pull (Subst.fst W τ)).top (Mark.snd W τ)
    have e := ih u.fst f
    have a := sub_plain (Mark.snd W τ) (Mark.const A.power.1)
    cases b with
    | true =>
      exact Plain.each (R:=fun w y => Sub y A.set → A.localRead (z w) ((s w).top y) p)
        false u (a.imp e)
    | false =>
      exact Plain.some (R:=fun w y => Sub y A.set ∧ A.localRead (z w) ((s w).top y) p)
        false u (a.and e)

end Frame
#print axioms Frame.local_iff
#print axioms Frame.local_plain
end GapStudy.ThreeSort.Double
