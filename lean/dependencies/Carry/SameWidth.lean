import Carry.NextRank

/-!
The extra initial columns used by the simulation need not be charged.
The top cap is unchanged. Work below the first strict suffix cut, where
arbitrarily many columns are already available with this same cap.
-/
namespace OneY.PairPTO.Window.Relax.Neighbour
open Ordinal
variable {r n m H : ℕ} {D E : Scores}

theorem cap_good (r H n : ℕ) : Good r n (Cap.seed r H) := by
  refine ⟨Cap.seed_small ..,?_,?_⟩
  · intro i l
    have e : Cap.seed r H i=Prices.full i := by funext x y;simp [Cap.seed,l,Prices.full]
    rw [e];exact (Prices.full_valid r n).layer l
  intro i j x y ij jr _ _ _
  simp [Cap.seed,ij.trans_le jr]

theorem Good.more (h : Good r n D) (a : Extend r n D m E) : Good r m E := by
  induction a with
  | refl => exact h
  | more _ e l k p _ ih => exact ih.next e l k p

theorem any {x} (a : move r x (start (H+2))) :
    Track r x.1 x.2 (Cap.seed r H) := by
  have h := within a
  rw [←Priority.all_free] at h
  obtain ⟨s,b⟩ := Cap.after h
  obtain ⟨_,t,l⟩ := a
  have g := ((good r (H+2)).more t).trim (Nat.le_of_lt l)
  refine ⟨g,cap_good ..,?_,?_⟩
  · intro i hi
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [Cap.seed,if_pos hi,S]
    · intros;omega
    · intros;omega
    · intros;omega
    intro a b c t ab bc cn _ t1 p
    have u := s hi.le bc cn
    omega
  intro t v tv vn
  have e := b le_rfl tv vn
  simp only [Cap.seed,if_neg (Nat.lt_irrefl r)] at e ⊢
  have z : S t=S v ↔ t=v := by unfold S;omega
  rw [if_congr z rfl rfl]
  unfold S;omega

theorem main (r H : ℕ) : rank r (H+2) ≤ fixed r (H+2) := by
  unfold rank
  rw [Acc.rank_eq,Ordinal.iSup_le_iff]
  rintro ⟨x,a⟩
  have s := any a
  have b := Cap.frame true r H (S x.1)
  have c : Acc (test r) (S x.1, Cap.seed r H) := by rw [←Priority.all_test];exact b
  have small : c.rank < fixed r (H+2) :=
    (Priority.shiftRank (Priority.all_test r).symm c b).trans_lt
      ((Cap.less true _ _ _).trans_eq (Priority.original r _))
  exact Order.succ_le_iff.mpr
    ((second ((access (acc r (H+2))).inv a) c s).trans_lt small)

theorem tiny (u : n≤1) (t : Extend r n D m E) : n=m ∧ E=D := by
  induction t with
  | refl => exact ⟨rfl,rfl⟩
  | more _ _ _ _ _ _ ih => omega

theorem low {x} (a : Acc (move r) x) (b : Acc (test r) x) (h : x.1≤1) :
    a.rank ≤ b.rank := by
  induction a with
  | intro y f ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨z,t⟩
    have s : test r z y ∧ z.1≤1 := by
      obtain ⟨m,e,l⟩ := t
      obtain ⟨p,q⟩ := tiny h e
      refine ⟨⟨y.1,?_,by omega⟩,by omega⟩
      rw [q];exact .refl
    exact Order.succ_le_iff.mpr
      ((ih z t (b.inv s.1) s.2).trans_lt (b.rank_lt_of_rel s.1))

theorem same (r n : ℕ) : rank r n=fixed r n := by
  apply le_antisymm _ (lower r n)
  by_cases h : n≤1
  · exact low (access (acc r n)) (accTest (acc r n)) h
  obtain ⟨H,rfl⟩ : ∃ H, n=H+2 := ⟨n-2,by omega⟩
  exact main r H

theorem exactY (r n : ℕ) : rank r n=roundRank (Nat.zero_lt_succ r) n :=
  (same r n).trans (finite r n)

theorem strict_two (r : ℕ) : rank (r+1) 2<cost (r+1) 2 := by
  rw [same]
  exact Jump.strict_two r

#print axioms any
#print axioms exactY
#print axioms strict_two
end OneY.PairPTO.Window.Relax.Neighbour
