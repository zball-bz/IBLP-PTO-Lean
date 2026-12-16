import Carry.Omega
import Mathlib.SetTheory.Ordinal.Principal

/-! A second argument, independent of the private clocks. Every free
descendant of a fixed initial width has a near-only rank strictly
below the initial geometric rank. The lexicographic product applies
even to meters of higher order type. -/
namespace OneY.PairPTO.Window.Relax.Meter
open Ordinal
open scoped Ordinal
variable {I : Type} {L : I → I → Prop} {x y : I}
  {r n m H k : ℕ} {D E : Scores} {a b z : ℕ × Scores} {f : ℕ → ℕ}

theorem wide (h : Prep r n D m E f) (l : n≤k) :
    ∃ w e, m≤w ∧ Prep r k D w E e := by
  induction h with
  | refl => exact ⟨_,_,l,.refl⟩
  | step _ cu un ki p ih =>
    obtain ⟨w,e,v,q⟩ := ih
    exact ⟨_,_,Nat.add_le_add_right v _,.step q cu (un.trans_le v) ki p⟩

theorem chain (q : step r a b) (p : step r b z) : step r a z := by
  obtain ⟨m,E,f,t,l,w⟩ := p
  subst E
  obtain ⟨j,U,g,v,d,e⟩ := q
  obtain ⟨_,_,h,k⟩ := wide v l.le
  exact ⟨_,_,_,t.trans k,d.trans_le h,e⟩

theorem good (a : Neighbour.Good r n D) (p : Prep r n D m E f) :
    Neighbour.Good r m E := by
  induction p with
  | refl => exact a
  | step _ cu un hk pay ih => exact ih.next cu un (Nat.le_of_lt_succ hk) pay

theorem reachable {z : ℕ × Scores} (p : step r z (start n)) : 0<n := by
  obtain ⟨m,E,f,t,l,_⟩ := p
  by_contra! b
  have zero : start n=(0,Scores.initial) := by unfold start;rw [show n=0 by omega]
  rw [zero] at t
  change Prep r 0 Scores.initial m E f at t
  suffices e : ∀ {m E f}, Prep r 0 Scores.initial m E f → m=0 by have := e t;omega
  intro m E f k
  induction k with
  | refl => rfl
  | step _ _ _ _ _ ih => omega

theorem controlled {z : ℕ × Scores} (p : step r z (start (H+2)))
    (t : Acc (Neighbour.move r) z) : t.rank < fixed r (H+2) := by
  have h := p
  rw [←Priority.all_free] at h
  obtain ⟨s,v⟩ := Cap.after h
  have d : Neighbour.Good r z.1 z.2 := by
    obtain ⟨l,D,e,b,a,c⟩ := p
    subst D
    exact (good (Neighbour.good ..) b).trim a.le
  have u : Neighbour.Track r z.1 z.2 (Cap.seed r H) := by
    refine ⟨d,Neighbour.cap_good ..,?_,?_⟩
    · intro i hi
      refine ⟨?_,?_,?_,?_⟩ <;> simp only [Cap.seed,if_pos hi,Neighbour.S]
      · intros;omega
      · intros;omega
      · intros;omega
      intro a b c t ab bc cn _ t1 w
      have j := s hi.le bc cn
      omega
    intro a b ab bn
    have w := v le_rfl ab bn
    simp only [Cap.seed,if_neg (Nat.lt_irrefl r)] at w ⊢
    have w' : Neighbour.S a=Neighbour.S b ↔ a=b := by unfold Neighbour.S;omega
    rw [if_congr w' rfl rfl]
    unfold Neighbour.S;omega
  let y := Neighbour.S z.1
  have w := Cap.frame true r H y
  have c : Acc (test r) (y, Cap.seed r H) := by rw [←Priority.all_test];exact w
  have small : c.rank < fixed r (H+2) :=
    (Priority.shiftRank (Priority.all_test r).symm c w).trans_lt
      ((Cap.less true _ _ _).trans_eq (Priority.original r _))
  exact (Neighbour.second t c u).trans_lt small

theorem charge (h : Script L r x n D y m E) (p : Acc L x) :
    ∃ q : Acc L y, q.rank<p.rank ∨ q.rank=p.rank ∧ Neighbour.Extend r n D m E := by
  induction h with
  | refl => exact ⟨p,.inr ⟨rfl,.refl⟩⟩
  | more _ cu un ki py what ih =>
    obtain ⟨t,l⟩ := ih
    rcases what with h|⟨rfl,h⟩
    · exact ⟨t.inv h,.inl ((t.rank_lt_of_rel h).trans_le
        (l.elim (fun e => e.le) fun e => e.1.le))⟩
    exact ⟨t,l.imp_right (fun e => ⟨e.1,.more e.2 cu un ki py h⟩)⟩

theorem value (r H : ℕ) {a : State I} (w : Acc (move L r) a)
    (h : Acc L a.1) (z : Acc (Neighbour.move r) a.2)
    (path : step r a.2 (start (H+2)) ∨ a.2=start (H+2)) :
    w.rank ≤ fixed r (H+2)*h.rank + z.rank := by
  induction w with
  | intro u g ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨v,q⟩
    have a := proj q
    have m : step r v.2 (start (H+2)) := path.elim (chain a) (fun e => e ▸ a)
    let t := Neighbour.access ((acc r (H+2)).inv m)
    obtain ⟨b,p,l⟩ := q
    obtain ⟨s,e⟩ := charge p h
    have v' := ih v ⟨_,p,l⟩ s t (Or.inl m)
    apply Order.succ_le_iff.mpr
    apply lt_of_le_of_lt v'
    rcases e with down|⟨eq,no⟩
    · have a' := add_lt_add_right (controlled m t) (fixed r (H+2) * s.rank)
      rw [←Ordinal.mul_succ] at a'
      exact a'.trans_le ((mul_le_mul_right (Order.succ_le_iff.mpr down) _).trans le_self_add)
    rw [eq]
    exact add_lt_add_right (z.rank_lt_of_rel (show Neighbour.move r v.2 u.2 from
      ⟨_,no,l⟩)) _

theorem bound (r H : ℕ) (h : Acc L x) :
    rank L r (H+2) x ≤ fixed r (H+2)*h.rank + fixed r (H+2) := by
  rw [←Neighbour.same r (H+2)] -- both occurrences
  have m := value r H (access (L:=L) (acc r (H+2)) x) h
    (Neighbour.access (acc r (H+2))) (.inr rfl)
  change rank L r (H+2) x ≤ fixed r (H+2)*h.rank+Neighbour.rank r (H+2) at m
  rwa [←Neighbour.same] at m

#print axioms controlled
#print axioms bound
end OneY.PairPTO.Window.Relax.Meter
