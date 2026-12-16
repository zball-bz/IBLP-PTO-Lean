import Carry.Spectrum

/-!
An exact stabilization criterion. Neither side of each equality in
the criterion contains the unrestricted order. In the negative case
all sufficiently late rows are cofinal in the original seed.
-/
namespace OneY.PairPTO.Window.Relax.Meter
open Ordinal
open scoped Ordinal
variable {I : Type} {L : I → I → Prop} {x y : I}
  {r n m H k : ℕ} {D E : Scores} {a b z : ℕ × Scores}

theorem change (p : Script L r x n D y m E) {x' : I}
    (h : Acc L x) (g : Acc L x') (l : h.rank≤g.rank) :
    ∃ y', ∃ h' : Acc L y, ∃ g' : Acc L y', Script L r x' n D y' m E ∧ h'.rank≤g'.rank := by
  induction p with
  | refl => exact ⟨_,h,g,.refl,l⟩
  | more _ cu un hi q t ih =>
    obtain ⟨_,u,v,s,w⟩ := ih
    rcases t with p|⟨rfl,e⟩
    · obtain ⟨_,f,j⟩ := debit v ((u.rank_lt_of_rel p).trans_le w)
      exact ⟨_,u.inv p,v.inv f,.more s cu un hi q (Or.inl f),j⟩
    exact ⟨_,u,v,.more s cu un hi q (Or.inr ⟨rfl,e⟩),w⟩

theorem compare {a : State I} (g : Acc (move L r) a)
    (t : Acc (move L r) (x,a.2)) (u : Acc L a.1) (v : Acc L x)
    (h : u.rank≤v.rank) : g.rank≤t.rank := by
  induction g generalizing x with
  | intro b z ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨w,m,q,l⟩
    obtain ⟨y,k,i,f,e⟩ := change q u v h
    have r' : move L r (y,w.2) (x,b.2) := ⟨m,f,l⟩
    exact Order.succ_le_iff.mpr
      ((ih w ⟨m,q,l⟩ (t.inv r') k i e).trans_lt (t.rank_lt_of_rel r'))

theorem monotone (r n : ℕ) : Monotone (entry r n) := by
  intro x y xy
  have l : fixed r x ≤ fixed r y := by
    rw [finite,finite]
    exact (roundRank_strict _).monotone xy
  exact compare (access (L:=test r) (acc r n) (start x))
    (access (L:=test r) (acc r n) (start y)) (accTest (acc r x)) (accTest (acc r y)) l

theorem small (r n m : ℕ) : entry r n m<seedRank (r+2) := by
  apply below _ _ (accTest (acc r m))
  change fixed r m<_
  rw [finite];exact roundRank_lt _ _

theorem threshold (h : cost r n < seedRank (r+2)) :
    ∃ m, ∀ k, m≤k → entry r n k=cost r n := by
  obtain ⟨m,f⟩ := fuel r h
  refine ⟨m,?_⟩
  intro k mk
  have e : fixed r m ≤ fixed r k := by
    rw [finite,finite];exact (roundRank_strict _).monotone mk
  exact le_antisymm (bounded (access (L:=test r) (acc r n) (start k)) (acc r n))
    (horizon (acc r n) (accTest (acc r k))
      (access (L:=test r) (acc r n) (start k)) le_rfl (f.trans e))

def Stable (r n : ℕ) := ∃ m, ∀ k, m≤k → entry r n k=entry r n m

theorem settle (r n : ℕ) : Stable r n ↔ cost r n<seedRank (r+2) := by
  constructor
  · rintro ⟨m,z⟩
    by_contra! big
    have f := rows r n
    rw [min_eq_right big] at f
    apply (small r n m).not_ge
    rw [←f]
    refine ciSup_le fun k => ?_
    rcases le_total k m with l|l
    · exact monotone r n l
    exact (z k l).le
  intro b
  obtain ⟨m,h⟩ := threshold b
  exact ⟨m,fun k l => (h k l).trans (h m le_rfl).symm⟩

theorem criterion (r : ℕ) : ceiling r=seedRank (r+2) ↔ ∀ n, Stable r n := by
  simp_rw [settle]
  constructor
  · intro h n
    rw [←h,←exact_sup]
    exact (inc r (Nat.lt_succ_self n)).trans_le (le_ciSup bddAbove_of_small _)
  intro h
  apply le_antisymm _ (Stamp.lower _)
  rw [←exact_sup];exact ciSup_le fun n => (h n).le

theorem alternative (h : ceiling r ≠ seedRank (r+2)) :
    ∃ n, ∀ k, n≤k → ¬Stable r k ∧ (⨆ m, entry r k m) = seedRank (r+2) := by
  obtain ⟨n,u⟩ := not_forall.mp (mt (criterion r).mpr h)
  rw [settle] at u
  refine ⟨n,?_⟩
  intro k l
  have z := (le_of_not_gt u).trans ((inc r).monotone l)
  rw [settle,rows,min_eq_right z]
  exact ⟨z.not_gt,rfl⟩

#print axioms monotone
#print axioms criterion
#print axioms alternative
end OneY.PairPTO.Window.Relax.Meter
