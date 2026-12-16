import ZThree.Regions

/-! A single meeting condition works for the earlier-endpoint
equations and the distinguished top equation, with all numerical
slots read as varied arguments. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A S : Space D} {P G g z t b i x p : Obj D} {φ ψ : Query}

def Selected (W : Scope D) (K A : Space D) (P G g : Obj D)
    (ψ : Query) (t p b i x : Obj D) :=
  Settles P
    (fun r => ψ.Below P (level A) b (BoundedSymbols W K A G g b i) (Clock.inputs i x) r)
    (fun q => ψ.Restricted t b (BoundedSymbols W K A G g b i) (Clock.inputs i x) q) p

def Decisions (W : Scope D) (K A : Space D) (P G g : Obj D)
    (ψ : Query) (t p : Obj D) :=
  ∀ b i x, (mem b t ∨ b=ordinal A) → mem i t → mem x t →
    Selected W K A P G g ψ t p b i x

namespace Panel
variable (H : Panel W K A P G φ g z)
include H

theorem decisions (ψ : Query) :
    Achievable W (level A) (omegaObj D) P (Decisions W K A P G g ψ) := by
  let τ := TwoArgs D
  let u := Mark.left (D:=D) W
  let v := Mark.right (D:=D) W
  have k := Track.two H.setup
  have a := H.assertion_below (Mark.const H.upper) u k (Clock.marked_inputs u v) ψ
  have b := H.assertion_below (Mark.snd W τ) u.fst (k.up H.setup)
    (Clock.marked_inputs u.fst v.fst) ψ
  refine (a.ready.and H.setup b.ready).weaken ?_
  rintro t _ _ p _ ⟨d,q⟩ x i j (m|rfl) r s
  · exact q _ ((in_two r s).bind m)
  exact d _ (in_two r s)

theorem below_eq (k : S ≤ A) (h : InRank A (ordinal S) i)
    (v : Here i) (d : Inside A x) (ψ : Query) (p : Obj D) :
    ψ.Below P (level A) (ordinal S) (BoundedSymbols W K A G g (ordinal S) i) (Clock.inputs i x) p ↔
      ψ.Force P (level S) (Clock.Signals W K G g (ordinal S) i) (Clock.inputs i x) p := by
  have j : Inside A i := (((mem_ordinal _ _).mp H.force.data.toWorking.omega_lt).1.down v).up
    H.small.1
  refine ψ.restrict_force ?_ ?_ _ ?_ _
  · intro z
    exact (level_order _ _).trans (and_iff_right_of_imp fun p =>
      (mem_level _ _).mpr (((before_ordinal _ _).mp p).up k)).symm
  · intro n i y p a b
    exact ⟨fun t => t.2.2.2,fun t => ⟨h,a,b,t⟩⟩
  intro t
  rw [mem_level]
  unfold Clock.inputs
  split <;> assumption

theorem decided {q : Obj D} (u : Decisions W K A P G g ψ t q)
    (l : S ≤ A) (j : mem (ordinal S) t ∨ ordinal S=ordinal A)
    (hi : mem i t) (ri : Here i) (d : mem x t) (k : Inside A x)
    (v : Stronger P q p) :
    ψ.Force P (level S) (Clock.Signals W K G g (ordinal S) i) (Clock.inputs i x) p ↔
      ψ.Restricted t (ordinal S) (BoundedSymbols W K A G g (ordinal S) i) (Clock.inputs i x) p := by
  have a : InRank A (ordinal S) i := by
    refine ⟨?_,ri⟩
    by_cases w : A ≤ S
    · exact .inr (ordinal_eq.mpr ⟨l,w⟩)
    exact .inl (ordinal_lt.mpr (lt_iff.mpr w))
  exact (H.below_eq l a ri k ψ p).symm.trans ((u _ _ _ j hi d).read v)

end Panel
#print axioms Panel.decisions
#print axioms Panel.decided
end GapStudy.ThreeSort.Local.Obj
