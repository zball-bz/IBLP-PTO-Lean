import GapNext.OffsetRise

/-! Adapted from Carry/BareClosure and WO-PTO-Lean b4dc246, Apache-2.0. Here the carrier is an internal set at a bounded limit offset. -/
namespace GapStudy.GapNext.Offset
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling Iterate
variable {d₀ : ℕ} {S : Chain V d₀}

namespace Region
variable (C : Region V d₀)
open Parse Truth
theorem together (x y : C.Obj) : ∃ a, C.Early a ∧ Mem V x.val a ∧ Mem V y.val a := by
  obtain ⟨d,l,b⟩ := C.member x
  obtain ⟨a,h,c⟩ := C.member y
  obtain ⟨s,t,u,v⟩ := l.both h
  exact ⟨s,t,u _ b,v _ c⟩

theorem finite (σ : ℕ → C.Obj) (r : ℕ) :
    ∃ d, C.Early d ∧ ∀ i<r, Mem V (σ i).val d := by
  induction r with
  | zero =>
    obtain ⟨d,h,_⟩ := C.member (σ 0)
    exact ⟨d,h,fun i k => (Nat.not_lt_zero i k).elim⟩
  | succ r ih =>
    obtain ⟨d,h,m⟩ := ih
    obtain ⟨a,l,b⟩ := C.member (σ r)
    obtain ⟨s,t,u,v⟩ := h.both l
    refine ⟨_,t,fun i q => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp q with p|rfl
    · exact u _ (m _ p)
    exact v _ b

variable {C}
def Early.incl (h : C.Early d) : Inside V d ↪ C.Obj :=
  ⟨fun x => ⟨x.val,C.trans _ h.at_top _ x.property⟩,fun _ _ l => Subtype.ext (congrArg (fun a : C.Obj => a.val) l)⟩

theorem Early.child (h : C.Early d) (x : Inside V d) (y : C.Obj)
    (m : Mem C.rel y (h.incl x)) : ∃ z, h.incl z=y :=
  ⟨⟨_,h.trans _ x.property _ m⟩,rfl⟩

theorem Early.read (h : C.Early d) {φ : Formula} (m : Matrix true φ)
    (τ : ℕ → Inside V d) (σ : ℕ → C.Obj)
    (a : ∀ i, φ.free false i → (τ i).val=(σ i).val)
    (ζ : ℕ → C.Obj → Prop) :
    EdgeCode.Sat (inner V d) φ τ ↔ φ.Real C.rel (fun _ => True) σ ζ := by
  have e : EdgeCode.Sat (inner V d) φ τ ↔
      φ.Real C.rel (fun _ => True) (h.incl ∘ τ) ζ :=
    m.absolute h.incl (fun _ _ => Iff.rfl) h.child (fun _ => rfl)
  exact e.trans ((Ren.identity φ).transfer (fun i b => Subtype.ext (a i b)) (fun _ _ => rfl))

#print axioms Early.read
end Region
end GapStudy.GapNext.Offset
