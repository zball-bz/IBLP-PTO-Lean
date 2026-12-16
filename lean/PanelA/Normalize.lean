import PanelA.Clean

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable
variable {A : World} {s t u i : A.N}

theorem clean_raw (s : ℕ) : raw genuine (clean s)=raw genuine s := by
  simp only [clean,↓left_std,Nat.unpair_pair]

theorem clean_tip (s : ℕ) : tip genuine (clean s)=tip genuine s := by
  simp only [clean,↓left_std,↓right_std,Nat.unpair_pair]

theorem clean_item (s i : ℕ) : item genuine (clean s) i =
    if i≤(History.diagram (raw genuine s)).length then cleanAt s i else 0 := by
  simp only [item,clean,↓right_std,Nat.unpair_pair,nth_std,read_nums,List.getElem?_map]
  split
  · next h => rw [List.getElem?_range (Nat.lt_succ_of_le h)];rfl
  next h =>
    rw [List.getElem?_eq_none (by rw [List.length_range];omega)];rfl

theorem clean_entries (s i : ℕ) (h : on genuine s i →
    i≤(History.diagram (raw genuine s)).length) : Identical genuine s (clean s) i := by
  rw [Identical_iff]
  unfold on slot start hot rho flags node
  rw [clean_item]
  by_cases l : i≤(History.diagram (raw genuine s)).length
  · rw [if_pos l]
    simp only [↓left_std,↓right_std,cleanAt]
    generalize item genuine s i=x
    have a := Basic.correct x
    exact ⟨a.1,fun p => (a.2 p).1,fun p => (a.2 p).2.1,fun p => (a.2 p).2.2.1,
      fun p => (a.2 p).2.2.2⟩
  rw [if_neg l]
  have b : ¬on genuine s i := mt h l
  have d : ¬genuine.raw.left 0≠0 := fun t => t rfl
  exact ⟨iff_of_false b d,fun a => (b a).elim,fun a => (b a).elim,
    fun a => (b a).elim,fun a => (b a).elim⟩

theorem same_normal (A : World) : ∀ s, (∀ i, on A s i → i≤size A (raw A s)) →
    Same A s (normalizeBoard A s) := by
  apply Arith.transfer (P:=fun A => ∀ s, (∀ i, on A s i → i≤size A (raw A s)) →
    Same A s (normalizeBoard A s))
  · route_form
  intro s h
  rw [clean_std]
  refine ⟨(clean_raw _).symm,(clean_tip _).symm,fun i => clean_entries _ _ ?_⟩
  intro p
  have k := h i p
  rwa [le_std,size_std] at k

theorem Stem.normalize (h : Stem A s) :
    Same A s (normalizeBoard A s) ∧ Normalize A (normalizeBoard A s) :=
  let d := same_normal _ _ h.bounded
  ⟨d,d.clean_eq.symm⟩

theorem Same.edge_iff (h : Same A s t) (i j : A.N) : edge A s i j ↔ edge A t i j := by
  rw [edge,edge,(h.item i).on,(h.item j).on,q,q,h.raw]

theorem Same.ray_iff (h : Same A s t) (r y b : A.N) : Ray A s r y b ↔ Ray A t r y b := by
  have d (i : A.N) : Active A s r i ↔ Active A t r i := by
    have a := h.item i
    rw [Active,Active]
    constructor
    · rintro ⟨l,p,k⟩
      exact ⟨a.on.mp l,(a.hot l).mp p,k.trans_eq (a.rho l p)⟩
    rintro ⟨l,p,k⟩
    exact ⟨a.on.mpr l,(a.symm.hot l).mp p,k.trans_eq (a.symm.rho l p)⟩
  simp only [Ray,Runs,p,e,d,h.raw]

#print axioms Stem.normalize
#print axioms Same.ray_iff

end
end GapStudy.ThreeSort.Local.Arith.Moves
