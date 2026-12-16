import Carry.Pause
namespace OneY.PairPTO.Window.Relax.Pause
open Ordinal Neighbour
open scoped Ordinal
variable {r n m H k : ℕ} {D E F T : Scores} {a b : ℕ × Scores}

theorem delay (h : Map (r+1) a.1 a.2 E) (t : test (r+1) b a) (k : ℕ) :
    ∃ F, test (r+1) (S b.1+k,F) (S a.1,E) ∧ Map (r+1) b.1 b.2 F := by
  obtain ⟨m,e,l⟩ := Neighbour.forward t
  obtain ⟨F,w,z⟩ := h.more e
  have v : S b.1+1<S m := by unfold S;omega
  have p0 := (z.bands (Nat.zero_lt_succ _)).pin l
  have e0 := z.tgt.1 (Nat.zero_le _) (Nat.zero_le (S b.1)) (S_lt.mpr l)
  obtain ⟨G,j,t,f,_⟩ := stretch z.tgt le_rfl v (z.pad l) (le_antisymm e0 p0)
    (by unfold S;omega) k
  exact ⟨_,⟨_,Clock.trans w j,Nat.add_lt_add_right (S_lt.mpr l) k⟩,
    (z.trim l.le).frame (t.trim (by have := S_lt.mpr l;omega)) f⟩

theorem padding (r n k : ℕ) (F : Scores)
    (a : Acc (test r) (n+k,F)) : ∃ b : Acc (test r) (n,F), b.rank+k≤a.rank := by
  induction k with
  | zero => exact ⟨a,by simp⟩
  | succ k ih =>
    have q : test r (n+k,F) (n+(k+1),F) := ⟨_,.refl,by dsimp;omega⟩
    obtain ⟨b,l⟩ := ih (a.inv q)
    refine ⟨b,?_⟩
    have h := l.trans_lt (a.rank_lt_of_rel q)
    rw [Nat.cast_succ,←add_assoc]
    exact Order.succ_le_iff.mpr h

theorem natTop : (⨆ k : ℕ, (k : Ordinal.{0}))=ω := by
  refine le_antisymm (ciSup_le fun k => (natCast_lt_omega0 k).le) ?_
  apply le_of_forall_lt
  intro α l
  obtain ⟨k,rfl⟩ := lt_omega0.mp l
  exact Ordinal.lt_iSup_iff.mpr ⟨k+1,Nat.cast_lt.mpr (by omega)⟩

theorem weight (w : Acc (test (r+1)) a) (z : Acc (test (r+1)) (S a.1,E))
    (h : Map (r+1) a.1 a.2 E) : ω*w.rank≤z.rank := by
  induction w generalizing E with
  | intro x g ih =>
    rw [Acc.rank_eq]
    cases isEmpty_or_nonempty {y // test (r+1) y x} with
    | inl l => simp
    | inr l =>
      rw [(isNormal_mul_right omega0_pos).map_iSup bddAbove_of_small,Ordinal.iSup_le_iff]
      rintro ⟨y,p⟩
      rw [Ordinal.mul_succ]
      conv => lhs; rhs; rw [←natTop]
      rw [(isNormal_add_right _).map_iSup bddAbove_of_small,Ordinal.iSup_le_iff]
      intro k
      obtain ⟨F,v,b⟩ := delay h p k
      obtain ⟨u,m⟩ := padding _ _ k _ (z.inv v)
      exact ((add_le_add_left (ih y p u b) _).trans m).trans (z.rank_lt_of_rel v).le

theorem frame (r H n : ℕ) : Acc (test r) (n,Cap.seed r H) := by
  rw [←Priority.all_test]
  exact Cap.frame true r H n

theorem ref (r H n : ℕ) : (frame r H n).rank=Cap.rank true r H n :=
  Priority.shiftRank (Priority.all_test r).symm _ _

theorem fixed_point (r H : ℕ) : ω*fixed (r+1) (H+2)=fixed (r+1) (H+2) := by
  have e : fixed (r+1) (H+2) = ⨆ n, (frame (r+1) H n).rank := by
    rw [finite,Cap.normal_lub];simp_rw [ref]
  rw [e]
  apply le_antisymm
  · rw [(isNormal_mul_right omega0_pos).map_iSup bddAbove_of_small]
    exact ciSup_le fun n => (weight (frame _ _ _) (frame _ _ (S n)) (beginAt r H n)).trans
      (le_ciSup bddAbove_of_small _)
  exact (isNormal_mul_right omega0_pos).strictMono.le_apply

#print axioms delay
#print axioms weight
#print axioms fixed_point
end OneY.PairPTO.Window.Relax.Pause
