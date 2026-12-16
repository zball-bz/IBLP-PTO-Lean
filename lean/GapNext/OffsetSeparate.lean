import GapNext.OffsetAnchor

/-! A finite list of axioms that persists at sufficiently late internal limit offsets is strictly weaker in order type than the open block. -/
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


namespace Fragment
variable {L : List Formula}

theorem validate (pur : ∀ p∈L, p.firstOrder) (f : Local d₀ L)
    (S : Chain V d₀) (u : Exhaust S.head S.R)
    (A : Transfer standard (Eliminate.relation S.head) (fun _ => False)) :
    Bare.Holds S.head (Declared.ofFull ((spec L pur).witness (accepts pur f))) := by
  obtain ⟨C,m,h⟩ := carried f S u
  have t : Transfer standard C.outside (fun _ => False) := by
    unfold Port.outside
    rwa [m,Clean.reads]
  have z := Port.universal (C:=C) (spec L pur) (accepts pur f) h t
  rw [m,Bare.Holds,Clean.reads] at z
  exact z

noncomputable def extended (n : ℕ) := segment n ∪ ax '' numberTruth

theorem pure_extended {p : Formula} {k : ℕ} (h : p∈extended k) : p.firstOrder := by
  rcases h with h|⟨q,_,rfl⟩
  · exact segment_pure h
  exact ax_pure q

theorem auxiliary (pur : ∀ p∈L, p.firstOrder) (f : Local d₀ L) :
    proves (extended d₀) (Declared.ofFull ((spec L pur).witness (accepts pur f))) := by
  apply (Bare.proof_iff (fun _ h => pure_extended h) _).mpr
  intro U inst V h
  obtain ⟨M,a⟩ := (loose_models d₀).mp (fun _ p => h _ (.inl (.inr p)))
  obtain ⟨R,r,_⟩ := Check.in_omega M.toHeadData (d₀+1)
  let S : Chain V d₀ := ⟨M,R,r,(one_instance M r).2.1.mp a⟩
  have e := (Syntax.cover_valid S.head S.num).mp (h _ (.inl (.inl rfl)))
  have m := Bare.Reglue.arithmetic S.head
  have t : ModelOf numberTruth (Eliminate.relation S.head) (Reals V) := by
    refine ⟨m.existsSet,?_⟩
    intro p v
    cases v with
    | number v => exact (Bare.valid_translation S.head p).mp (h _ (.inr ⟨p,v,rfl⟩))
    | induction => exact m.base _ .induction
    | comp q f => exact m.base _ (.comp q f)
  exact (Bare.valid_wo S.head _).mpr (validate pur f S e (t.transfer _))

theorem separates (pur : ∀ p∈L, p.firstOrder) (f : Local d₀ L) :
    ∃ P : Presentation, NoSearch P.index ∧ proves (loose d₀) (Declared.ofFull P) ∧
      ¬proves (theory L) (Declared.ofFull P) ∧ pto (theory L)<(Declared.ofFull P).otp := by
  let T := spec L pur
  obtain ⟨P,h,p,l⟩ := larger_in (A:=T.witness (accepts pur f)) (Γ:=segment d₀)
    (fun _ e => .inr (.inl e)) (fun _ g => segment_pure g) T.program_pr (auxiliary pur f)
  have w : pto (theory L)<(Declared.ofFull P).otp :=
    ((T.bound (accepts pur f)).trans_lt l).trans_le (Declared.full_le P)
  exact ⟨P,h,(exact_segment _ _).mp p,fun d => w.not_ge (otp_le d),w⟩

theorem strict (pur : ∀ p∈L, p.firstOrder) (f : Local d₀ L) :
    pto (theory L)<pto (loose d₀) := by
  obtain ⟨_,_,p,_,l⟩ := separates pur f
  exact l.trans_le (otp_le p)

#print axioms separates
#print axioms strict
end Fragment
end GapStudy.GapNext.Offset
