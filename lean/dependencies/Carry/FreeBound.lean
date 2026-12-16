import Carry.Ruler

/-! A width certificate with all witnesses, before taking any
supremum over widths. This derivation does not call integer_points. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Free
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OneY.PairPTO.Window.Relax
open Comp.Plane
variable {r m k : ℕ}

def Certificate (r m : ℕ) (Q : Declared.Order) (S : Aux.Signature 0 (r+1) 3) (k : ℕ) :=
  cost (r+1) m<Q.otp ∧ proves (minus (r+2)) Q ∧
  Aux.Refute (Aux.Joint.Sparse.stepTheory S) (Aux.target Q.full) ∧ FitsTable S Q.full k

theorem certificate (r m : ℕ) : ∃ Q S k, Certificate r m Q S k := by
  obtain ⟨P,ns,e,l⟩ := fast (Nat.succ_pos (r+1)) m
  obtain ⟨T,_,pr,q⟩ := Bare.guarded ns (lift_padded _ _ e (local_tree _ m))
  obtain ⟨S,d⟩ := Partial.guarded (lift_proof pr)
  obtain ⟨k,b⟩ := Comp.Meter.tableau d
  exact ⟨_,S,k,(strict (r+1) m).trans_le (l.trans (q.trans (Declared.full_le T))),pr,d,b⟩

theorem Certificate.limits {Q : Declared.Order} {S : Aux.Signature 0 (r+1) 3}
    (a : Certificate r m Q S k) :
    cost (r+1) m<fixed (r+1) (4*allowance S k+15) := by
  rw [finite]
  exact a.1.trans_le (Q.bound.trans (at_budget (Nat.succ_pos _) S Q.full k a.2.2.2))

theorem Certificate.stable {Q : Declared.Order} {S : Aux.Signature 0 (r+1) 3}
    (a : Certificate r m Q S k) :
    ∀ j, 4*allowance S k+15≤j →
      Meter.entry (r+1) m j=cost (r+1) m ∧ cost (r+1) m<fixed (r+1) j := by
  intro j hj
  have l := a.limits
  have v := (Meter.cross r m (4*allowance S k+13)).mpr l
  refine ⟨Meter.finish v j hj,l.trans_le ?_⟩
  rw [finite,finite];exact (roundRank_strict _).monotone hj

theorem Certificate.word {Q : Declared.Order} {S : Aux.Signature 0 (r+1) 3}
    (a : Certificate r m Q S k) :
    let L := 4*allowance S k+14
    let v := powerWord (r+2) L
    v.val.values = (List.range (L+1)).map (fun x => (r+3)^x) ∧
      cost (r+1) m < OneY.PairPTO.rho v ∧ OneY.PairPTO.rho v < seedRank (r+3) := by
  have j := Cap.fixed_power (Nat.succ_pos r) (4*allowance S k+13)
  have z := a.limits
  refine ⟨Native.Mixed.values ..,z.trans_eq j,?_⟩
  exact j.symm.trans_lt ((finite _ _).trans_lt (roundRank_lt _ _))

theorem paper (r m : ℕ) : ∃ Q S k, Certificate r m Q S k ∧
    cost (r+1) m < OneY.PairPTO.rho (powerWord (r+2) (4*allowance S k+14)) := by
  obtain ⟨Q,S,k,c⟩ := certificate r m
  exact ⟨Q,S,k,c,c.word.2.1⟩

#print axioms certificate
#print axioms Certificate.stable
#print axioms paper
end OmegaY.PTO.Gap.Thin.Bare.Free
