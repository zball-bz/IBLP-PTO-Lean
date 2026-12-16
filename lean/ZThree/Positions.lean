import ZThree.AlignedHull

/-! The only variable predicate in the constant-domain forcing.
Above and at the first uncountable ordinal positions are fixed;
below it, only limits above omega may be selected by a bit.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S : Space D} {P p q x y a : Obj D}

def Admits (x : Obj D) := LimitOrdinal x ∧ mem (omegaObj D) x

def FixedPos (W : Scope D) (K : Space D) (x : Obj D) := x=ordinal K ∨ High W K x

def Position (W : Scope D) (K : Space D) (x p : Obj D) :=
  FixedPos W K x ∨ mem x (ordinal K) ∧ Admits x ∧ At p x (bit D true)

theorem FixedPos.not_lower (h : FixedPos W K x) : ¬mem x (ordinal K) := by
  rcases h with rfl|k
  · exact no_self _
  exact fun p => irrefl _ (trans (earlier k.2.1) (earlier p))

theorem FixedPos.allowed {r' : ℕ} (h : Working W (r'+1) (ordinal K))
    (p : FixedPos W K x) : Admits x := by
  rcases p with rfl|e
  · exact ⟨(limit_iff K).mpr h.is_limit,h.omega_lt⟩
  exact ⟨e.1,e.1.1.1 _ e.2.1 _ h.omega_lt⟩

theorem position_low (h : mem x (ordinal K)) :
    Position W K x p ↔ Admits x ∧ At p x (bit D true) :=
  (or_iff_right (fun e => e.not_lower h)).trans (and_iff_right h)

theorem position_high (h : ¬mem x (ordinal K)) :
    Position W K x p ↔ FixedPos W K x :=
  or_iff_left (fun e => h e.1)

theorem position_keep (W : Scope D) (K : Space D) (x P : Obj D) :
    Persistent P (Position W K x) := by
  rintro p _ (m|⟨h,u,t⟩) q l
  · exact .inl m
  exact .inr ⟨h,u,l.2 _ t⟩

namespace Forcing
variable (d : Forcing W K P)
include d

theorem consistency (m : mem q P) (h : Sub p q) (t : mem x (domain p)) :
    At q x y ↔ At p x y := by
  refine ⟨fun k => ?_,fun e => h _ e⟩
  obtain ⟨z,g⟩ := (mem_domain _ _).mp t
  have e := (d.mapped m).unique k (h _ g)
  exact e.symm ▸ g

theorem position_stable (x : Obj D) : Regular P (Position W K x) := by
  refine ⟨position_keep _ _ _ _,?_⟩
  intro p m h
  obtain ⟨q,k,t⟩ := h.hit m
  rcases t with f|⟨u,v,l⟩
  · exact .inl f
  by_cases b : mem x (domain p)
  · exact .inr ⟨u,v,(d.consistency k.1 k.2 b).mp l⟩
  obtain ⟨r,w,e,g⟩ := d.fill m u b false
  obtain ⟨s,h,t,q⟩ := h _ w e
  have z := ((position_low u).mp q).2
  exact (bit_ne D ((d.mapped h).unique z (t _ g))).elim

theorem position_decided (e : mem q P) (u : Sub p q) (h : mem x (domain p)) :
    Position W K x q ↔ Position W K x p :=
  or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (d.consistency e u h)))

theorem fixed_set (h : W.has a) :
    ∃ b, W.has b ∧ ∀ x, mem x b ↔ mem x a ∧ FixedPos W K x := by
  have t := d.data.schemas.rules 1 (by omega)
  exact t.sep (t.either ((Plain.eq (Mark.id W) (Mark.const d.data.first.1)).grade false 1)
    (high_positive d.data (Mark.id W))) h

end Forcing
#print axioms Forcing.position_stable
#print axioms Forcing.fixed_set
end GapStudy.ThreeSort.Local.Obj
