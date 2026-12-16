import Capacity.Declaration
import Capacity.OrdinalBound

/-! End of the logical argument. The remaining obligations are
concrete transport, allocation and rank estimates for the diagrams. -/
namespace GapStudy.Refutation
open ThreeSort ThreeSort.Arithmetic ThreeSort.Arithmetic.Primitive
open Scale Fragments
variable {C : Scale} {L : Ledger C} {U : System L} {m : ℕ}

namespace Declares
variable (D : Declares U m)
include D

theorem adequate (h : U.Works m) : L.view.Adequate (m+1) := by
  constructor
  · intro p x a
    let l : (group true (.leaf p)).2.depth ≤ m := Nat.zero_le _
    obtain ⟨y,f,X,e⟩ := D.newN (group true (.leaf p)).1 l a
    refine ⟨y,f,X,?_⟩
    intro z g n
    exact (D.member h l e g n).trans (L.view.group_correct true (.leaf p) _)
  intro p b x a
  have l : (group true p).2.depth ≤ m := Nat.le_of_succ_le_succ (pack_depth p b)
  obtain ⟨y,f,X,e⟩ := D.newR (group true p).1 l a
  refine ⟨y,f,X,?_⟩
  intro z g r
  exact (D.element h l e g r).trans (L.view.group_correct true p _)

end Declares

structure Realization (m : ℕ) (β : Ordinal.{0}) (q : Presented) where
  scale : Scale
  ledger : Ledger scale
  system : System ledger
  clock : Clock scale
  small : clock.below β
  batch : ledger.Batch
  special : Special ledger clock q
  works : system.Works m
  declares : Declares system m

theorem strict {β : Ordinal.{0}} {q : Presented}
    (e : Realization m β q) (h : proven reading (Tagged.T (m+1)) q) : q.otp < β :=
  e.special.bound e.small e.batch (e.declares.adequate e.works) h

theorem upper (e : ∀ q : Presented, IBLP.Shift.R (point m) ≤ q.otp →
    Nonempty (Realization m (IBLP.Shift.R (point m)) q)) :
    Fragments.B reading (Tagged.T (m+1)) (point m) := by
  intro q h
  by_contra! l
  obtain ⟨a⟩ := e q l
  exact (strict a h).not_ge l

#print axioms Declares.adequate
#print axioms strict
#print axioms upper
end GapStudy.Refutation
