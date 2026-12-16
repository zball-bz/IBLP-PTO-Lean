import ZThree.CutSpectrum
import ZThree.Readout

/-! Exact order types as opposed to a statement only about their
supremum. Every point of the indicated strict standard iBLP cut
is realized by some provable search-free presentation. -/
namespace GapStudy.Joint
open ThreeSort ThreeSort.Arithmetic Fragments History
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap
open IBLP IBLP.Shift IBLP.WF030
variable {Γ : Set Formula} {X : Diagram} {α : Ordinal.{0}}

theorem below_exact (p : Path D X) :
    (∃! y : Beneath X, R y.val=α) ↔ α<R X := by
  constructor
  · rintro ⟨y,rfl,_⟩
    exact des_lt (sound030.ofPath p) ((sound030.order (below_path p y) p).mpr y.property.2)
  intro h
  obtain ⟨Y,q,e,rfl⟩ := strict_path p h
  refine ⟨⟨Y,(fromD q).1,e⟩,rfl,?_⟩
  intro z l
  rcases sound030.tri (below_path p z) q with d|a|d
  · exact ((des_lt (sound030.ofPath q) d).ne l).elim
  · exact Subtype.ext a
  exact ((des_lt (sound030.ofPath (below_path p z)) d).ne l.symm).elim

def RealizedAt (Γ : Set Formula) (X : Diagram) :=
  ∀ α : Ordinal.{0},
    ((∃ p : Primitive.Presented, proven Primitive.reading Γ p ∧ p.otp=α) ↔
      ∃! y : Beneath X, R y.val=α) ∧
    ((∃ q : Declared.Order, derives Γ q ∧ q.otp=α) ↔ ∃! y : Beneath X, R y.val=α)

theorem exact_spectrum (z : Tagged.T 0 ⊆ Γ) (p : Path D X)
    (h : size convention Γ=R X) : RealizedAt Γ X := by
  intro α
  rw [Primitive.full_spectrum z,Primitive.recursive_spectrum z,Recode.equivalent z,
    h,below_exact p]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem rowFamily.fragment_spectrum (f : rowFamily) (j : ℕ) :
    RealizedAt (Tagged.T (j+1)) (point j) :=
  exact_spectrum (Tagged.mono (Nat.zero_le _)) (IBLP.Shift.TR.seed_path j) (f.level j).2

theorem rowFamily.whole_spectrum (f : rowFamily) :
    RealizedAt Tagged.Z D :=
  exact_spectrum (Tagged.included _) (.here _) f.total.2

theorem rowFamily.next_point (f : rowFamily) {j k : ℕ} (v : j<k) :
    ∃ q : Primitive.Presented, proven Primitive.reading (Tagged.T (k+1)) q ∧
      ¬proven Primitive.reading (Tagged.T (j+1)) q ∧ q.otp=R (point j) := by
  obtain ⟨p,h,e⟩ := (Primitive.full_spectrum (Tagged.mono (Nat.zero_le (k+1)))).mpr
    ((ordered_points v).trans_eq (f.level k).1.symm)
  exact ⟨p,h,fun a => (show p.otp<R (point j) from finite_bound j _ a).ne e,e⟩

theorem root_step (j : ℕ) : R (point j)<R D :=
  step_lt sound030 ⟨by decide,j+2,rfl⟩

theorem rowFamily.above_all (f : rowFamily) (j : ℕ) :
    ∃ q : Primitive.Presented, proven Primitive.reading Tagged.Z q ∧
      ¬proven Primitive.reading (Tagged.T (j+1)) q ∧ q.otp=R (point j) := by
  obtain ⟨q,h,t,e⟩ := f.next_point (Nat.lt_succ_self j)
  exact ⟨q,h.mono (Tagged.included _),t,e⟩

#print axioms below_exact
#print axioms exact_spectrum
#print axioms rowFamily.fragment_spectrum
#print axioms rowFamily.whole_spectrum
#print axioms rowFamily.next_point
#print axioms rowFamily.above_all
end GapStudy.Joint
