import Carry.Allowance

/-!
A path may use any fixed number of arbitrary exceptions in total,
without changing even the fixed-width root rank. This does not follow
from the equality of the two suprema over initial widths.
-/
namespace OneY.PairPTO.Window.Relax.Budget
open Ordinal
open Neighbour (good cap_good)
variable {r n m H B b d : ℕ} {D E : Scores}

theorem access {a} (z : Acc (step r) a) (b : ℕ) : Acc (move r) (b,a) := by
  induction z generalizing b with
  | intro x _ ih =>
    constructor
    intro y q
    exact ih _ (proj q) _

theorem lower_bound {x : State} (a : Acc (move r) x) (w : Acc (test r) x.2) :
    w.rank ≤ a.rank := by
  induction a with
  | intro y h ih =>
    rw [Acc.rank_eq w,Ordinal.iSup_le_iff]
    rintro ⟨z,q⟩
    exact Order.succ_le_iff.mpr ((ih _ (preserved y.1 q) (w.inv q)).trans_lt
      ((Acc.intro y h).rank_lt_of_rel (preserved y.1 q)))

theorem upper_bound {a : State} (p : Acc (move r) a)
    (s : Acc (test r) (S B a.2.1,E))
    (h : Track B a.1 r a.2.1 a.2.2 E) : p.rank≤s.rank := by
  induction p generalizing E with
  | intro x _ ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨y,q⟩
    obtain ⟨_,k,e⟩ := lift_move h q
    exact Order.succ_le_iff.mpr ((ih y q (s.inv k) e).trans_lt (s.rank_lt_of_rel k))

noncomputable def rank (r n b : ℕ) : Ordinal.{0} := (access (acc r n) b).rank

theorem after {x : State} (a : move r x (B,start (H+2))) :
    Track B x.1 r x.2.1 x.2.2 (Cap.seed r H) := by
  have h := proj a
  rw [←Priority.all_free] at h
  obtain ⟨s,v⟩ := Cap.after h
  obtain ⟨_,t,l⟩ := a
  have b : x.1≤B := t.less
  refine ⟨b,(t.up (good ..)).trim (Nat.le_of_lt l),cap_good ..,?_,?_⟩
  · intro i hi
    exact full b (fun _ _ p q => s hi.le p q)
      (fun _ _ => by simp [Cap.seed,hi])
  intro u z uz zn
  have e := v le_rfl uz zn
  simp only [Cap.seed,if_neg (Nat.lt_irrefl r)] at e ⊢
  have same : S B u=S B z ↔ u=z := (mono B).injective.eq_iff
  have bound : u≤S B u := (mono B).id_le u
  rw [if_congr same rfl rfl];omega

theorem large (r H B : ℕ) : rank r (H+2) B ≤ fixed r (H+2) := by
  unfold rank
  rw [Acc.rank_eq,Ordinal.iSup_le_iff]
  rintro ⟨x,a⟩
  have s := after a
  have b := Cap.frame true r H (S B x.2.1)
  have c : Acc (test r) (S B x.2.1, Cap.seed r H) := by rw [←Priority.all_test];exact b
  have small : c.rank < fixed r (H+2) :=
    (Priority.shiftRank (Priority.all_test r).symm c b).trans_lt
      ((Cap.less true _ _ _).trans_eq (Priority.original r _))
  exact Order.succ_le_iff.mpr
    ((upper_bound ((access (acc r (H+2)) B).inv a) c s).trans_lt small)

theorem tiny (u : n≤1) (t : Script r b n D d m E) : n=m ∧ E=D := by
  induction t with
  | refl => exact ⟨rfl,rfl⟩
  | more _ _ _ _ _ _ _ ih => omega

theorem low {x : State} (a : Acc (move r) x) (z : Acc (test r) x.2) (h : x.2.1≤1) :
    a.rank ≤ z.rank := by
  induction a with
  | intro y f ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨w,t⟩
    have s : test r w.2 y.2 ∧ w.2.1≤1 := by
      obtain ⟨m,e,l⟩ := t
      obtain ⟨p,q⟩ := tiny h e
      refine ⟨⟨y.2.1,?_,by omega⟩,by omega⟩
      rw [q];exact .refl
    exact Order.succ_le_iff.mpr
      ((ih w t (z.inv s.1) s.2).trans_lt (z.rank_lt_of_rel s.1))

theorem exact (r n B : ℕ) : rank r n B=fixed r n := by
  refine le_antisymm ?_ (lower_bound (access (acc r n) B) (accTest (acc r n)))
  by_cases h : n≤1
  · exact low (access (acc r n) B) (accTest (acc r n)) h
  obtain ⟨H,rfl⟩ : ∃ H, n=H+2 := ⟨n-2,by omega⟩
  exact large r H B

theorem normal (r n B : ℕ) : rank r n B=roundRank (Nat.zero_lt_succ r) n :=
  (exact r n B).trans (finite r n)

theorem all_finite (r n : ℕ) : (⨆ B, rank r n B)=fixed r n := by
  simp_rw [exact];simp

theorem jump (r : ℕ) : (⨆ B, rank (r+1) 2 B) < cost (r+1) 2 := by
  rw [all_finite];exact Jump.strict_two r

#print axioms normal
#print axioms all_finite
#print axioms jump
end OneY.PairPTO.Window.Relax.Budget
