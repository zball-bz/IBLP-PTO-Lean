/-
Adapted from OneYTruth/BareGap/{FairBound,Compile}.lean in
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. The output here retains an
explicit round width, before the final comparison with the seed.
-/
import Carry.IntegerPoints

namespace OneY.PairPTO.Ribbon
open Ordinal
theorem at_width {r m : ℕ} [WellFoundedLT (Dot r m)] (hr : 0<r) (hm : 0<m) :
    type (α:=Dot r m) (· < ·) ≤ roundRank hr (m+2) := by
  apply le_of_forall_lt
  intro z u
  obtain ⟨y,rfl⟩ := typein_surj (α:=Dot r m) (· < ·) u
  have e : typein (α:=Dot r m) (· < ·) (original r (show m-1 < m by omega)) ≤ roundRank hr (m+1) :=
    matchAt.rank hr (b:=start (m+1)) (round_accessible hr _) (first_match _ hm)
  apply lt_of_le_of_lt _ (roundRank_strict hr (Nat.lt_succ_self (m+1)))
  rcases (top_dot y hm).eq_or_lt with h|h
  · rw [h];exact e
  exact ((typein_lt_typein (α:=Dot r m) (· < ·)).mpr h).le.trans e
end OneY.PairPTO.Ribbon

namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon Aux
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Aux.Joint
variable {r : ℕ}

def allowance (S : Signature 0 r 3) (k : ℕ) :=
  max (max k 50) (Finset.univ.sup fun i => (S.body i).shape.depth)

def FitsTable (S : Signature 0 r 3) (Q : Presentation) (k : ℕ) :=
  ∀ {R O W : Type} {D : Data 0 r 3 R O W} (h : Meter D), k≤h.cap →
    (∀ p ∈ Sparse.stepTheory S, p.shape.depth≤h.cap → D.supplies p) →
      D.contradiction (Aux.target Q)

theorem at_budget (pos : 0<r) (S : Signature 0 r 3) (Q : Presentation) (k : ℕ)
    (b : FitsTable S Q k) :
    Q.otp ≤ roundRank (Nat.succ_pos r) (4*allowance S k+15) := by
  let D := allowance S k
  have depth (i) : (S.body i).shape.depth ≤ D :=
    le_trans (Finset.le_sup (f:=fun i => (S.body i).shape.depth) (Finset.mem_univ i))
      (le_max_right _ _)
  let N := cap D+4
  have hm : 0 < N+4 := Nat.succ_pos _
  letI := Ribbon.wf (Nat.succ_pos r) hm
  let B := origin r N (by unfold N; omega)
  let T : Kit D r (N+4) := ⟨B,S,depth,(le_max_right _ _).trans (le_max_left _ _),pos,Q.lt⟩
  have c := b T.rules ((le_max_left _ _).trans (le_max_left _ _)) T.supplies
  letI := Q.wo
  have a := machine Q.lt B.W.E (T.start Q rfl c)
  exact a.bound.trans (Ribbon.at_width (Nat.succ_pos r) hm)

#print axioms at_budget
end OmegaY.PTO.Gap.Comp.Plane
