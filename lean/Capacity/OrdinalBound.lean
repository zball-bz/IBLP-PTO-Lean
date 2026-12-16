import Capacity.Opponent

/-! Rank trading for a presentation with arbitrary primitive domain.
All ordinal comparisons are external. The name E is an ordinary
object of the real sort, with no new constant in the source syntax. -/
namespace GapStudy.Refutation
open ThreeSort ThreeSort.Arithmetic ThreeSort.Arithmetic.Primitive
open Scale Fragments
variable {C : Scale}

structure Clock (C : Scale) where
  height : C.G.W → Ordinal.{0}
  keep {w v} (f : C.G.Hom w v) : height v ≤ height w
  tick (m : ℕ) : ∃ d, ∀ w, d ≤ C.pay w → ∃ v,
    Nonempty (C.G.Hom w v) ∧ m ≤ C.pay v ∧ height v < height w

def Clock.below (H : Clock C) (β : Ordinal.{0}) :=
  ∀ d, ∃ w, d ≤ C.pay w ∧ H.height w < β

namespace Answer
variable (q : Presented)

abbrev dom := {n // q.domain n}
abbrev r (x y : dom q) := q.relation x.val y.val
noncomputable def index (x : dom q) := @Ordinal.typein _ (r q) q.well x

def old (β : Ordinal.{0}) (n : ℕ) := ∃ h : q.domain n, β < index q ⟨n,h⟩

theorem choose {β : Ordinal.{0}} (l : β < q.otp) :
    ∃ x : dom q, index q x = β := by
  letI : IsWellOrder (dom q) (r q) := q.well
  exact ⟨Ordinal.enum (r q) ⟨β,l⟩,Ordinal.typein_enum _ _⟩

theorem less {β γ : Ordinal.{0}} (p : γ < β) {n : ℕ} (t : old q β n) :
    ∃ j, old q γ j ∧ q.relation j n := by
  obtain ⟨h,l⟩ := t
  letI : IsWellOrder (dom q) (r q) := q.well
  obtain ⟨x,e⟩ := choose q (l.trans (Ordinal.typein_lt_type (r q) _))
  exact ⟨x.val,⟨x.property,p.trans_eq e.symm⟩,
    (Ordinal.typein_lt_typein (r q) (a:=x) (b:=⟨n,h⟩)).mp (e.trans_lt l)⟩

end Answer

structure Special (L : Ledger C) (H : Clock C) (q : Presented) where
  E (w) : L.R.D w
  pass {w u} (g : C.G.Hom w u) : L.R.map g (E w) = E u
  correct (w n) : L.lower.has (w:=w) n (E w) ↔ Answer.old q (H.height w) n

namespace Special
variable {L : Ledger C} {H : Clock C} {q : Presented} (e : Special L H q)

def opponent (b : H.below q.otp) : Opponent L q where
  E := e.E
  pass := e.pass
  start m := by
    obtain ⟨d,t⟩ := H.tick m
    obtain ⟨w,p,l⟩ := b d
    obtain ⟨v,_,a,u⟩ := t w p
    obtain ⟨x,c⟩ := Answer.choose q l
    exact ⟨v,a,x.val,(e.correct _ _).mpr ⟨x.property,u.trans_eq c.symm⟩⟩
  domain {w n} a := ((e.correct w n).mp a).choose
  back m := by
    obtain ⟨d,t⟩ := H.tick m
    refine ⟨d,?_⟩
    intro w p n a
    obtain ⟨v,g,l,b⟩ := t w p
    obtain ⟨j,u,r⟩ := Answer.less q b ((e.correct w n).mp a)
    exact ⟨v,g,l,j,(e.correct _ _).mpr u,r⟩

include e in
theorem bound {β : Ordinal.{0}} (b : H.below β) {d : ℕ} (s : L.Batch)
    (a : L.view.Adequate d) (h : derives (Tagged.T d) q.declared) : q.otp < β := by
  by_contra! k
  have l : H.below q.otp := by
    intro i
    obtain ⟨w,u,t⟩ := b i
    exact ⟨w,u,t.trans_le k⟩
  exact (e.opponent l).reject s a h

#print axioms bound
end Special
end GapStudy.Refutation
