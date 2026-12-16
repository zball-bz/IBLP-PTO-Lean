import Carry.CappedRank

/-! At top cap zero the guarded game is exactly the original
round relation with one fewer band, even before taking its limit. -/
namespace OneY.PairPTO.Window.Relax.Cap
open Ordinal Priority
variable {r H n m c u k i x y p l : ℕ} {D E F G : Scores} {M : Prices} {e : ℕ → ℕ}

def Empty (r n : ℕ) (D : Scores) := ∀ ⦃x y⦄, x<y → y<n → D r x y=0

theorem initialPair (r n : ℕ) :
    Match r n (seed r 0) (seed r 0) (fun _ _ t => t) ∧ Empty r n (seed r 0) ∧
        ∀ i, i<r → seed r 0 i=Scores.initial i := by
  have layer (i) (h : i<r) : seed r 0 i=Scores.initial i := by
    funext x y;simp [seed,h,Scores.initial]
  have emp : Empty r n (seed r 0) := by
    intro x y l _;simp [seed,l.ne]
  refine ⟨⟨⟨?_,?_⟩,rfl,?_⟩,emp,layer⟩
  · intro i l
    rcases (Nat.le_of_lt_succ l).eq_or_lt with e|e
    · subst i
      constructor
      · intro x _;simp [seed]
      · intro x y q d;rw [emp q d];omega
      · intro x y q d;rw [emp q d];simp [seed]
      intro x y z h k j;rw [emp h (k.trans j),emp k j,emp (h.trans k) j]
    rw [layer _ e]
    exact (Scores.initial_valid (r+1) n).layer l
  · intro i j x y ij l _ _ _
    rw [layer i (by omega)];rfl
  intro i l;rw [layer i l]
  exact (firstMatch r n).part l

structure Rel (r n : ℕ) (D E F : Scores) (M : Prices) : Prop where
  mat : Match r n D E M
  top : Empty r n D
  layer : ∀ i, i<r → D i=F i

theorem Empty.stays (q : Empty r n D) (cu : c<u) (un : u<n) (kr : k<r) :
    Empty r (n+(u-c)) (Scores.copy D c u k p) := by
  intro x y a b
  rw [Scores.copy,Score.copy]
  split
  · next f => exact q a (f.trans un)
  split
  · exact q (by omega) (by omega)
  split
  · simp [Score.seam,Score.cap,kr.ne.symm,not_lt_of_ge kr.le]
  rw [Score.updated_above kr.le]
  exact q (by omega) (by omega)

theorem Rel.next (h : Rel r n D E F M) (cu : c<u) (un : u<n) (kr : k<r) {T : Prices}
    (pair : Match r (n+(u-c)) (Scores.copy D c u k p) G T) :
    Rel r (n+(u-c)) (Scores.copy D c u k p) G (Scores.copy F c u k p) T := by
  refine ⟨pair,h.top.stays cu un kr,?_⟩
  intro i l;rw [Scores.copy,Scores.copy,h.layer i l]

theorem Rel.toOld (h : Rel r n D E F M)
    (s : Kept r n E m G) :
    ∃ A B T f, Scores.Prepare r n F m B f ∧ Rel r m A G B T := by
  induction s with
  | refl => exact ⟨_,_,_,_,.refl,h⟩
  | @step m G c u k p _ cu un hk pay ok ih =>
    obtain ⟨A,B,T,f,z,w⟩ := ih
    obtain ⟨j,U,e,t⟩ := w.mat.backward cu un hk pay ok
    have kr : k<r := by
      by_contra! l
      obtain rfl : k=r := by omega
      rw [w.top cu un] at e;omega
    rw [w.layer k kr] at e
    exact ⟨_,_,_,_,.step z cu un kr e,w.next cu un kr t⟩

theorem Rel.fromOld (h : Rel r n D E F M)
    (s : Scores.Prepare r n F m G e) :
    ∃ A B T, Kept r n E m B ∧ Rel r m A B G T := by
  induction s with
  | refl => exact ⟨_,_,_,.refl,h⟩
  | @step m B f c u k p _ cu un hk pay ih =>
    obtain ⟨A,X,T,z,w⟩ := ih
    rw [←w.layer _ hk] at pay
    have l := Nat.lt_succ_of_lt hk
    obtain ⟨j,U,e,g,t⟩ := w.mat.forward cu un l pay
    exact ⟨_,_,_,.step z cu un l e g,w.next cu un hk t⟩

theorem Rel.trim (h : Rel r n D E F M) (l : m≤n) : Rel r m D E F M :=
  ⟨h.mat.trim l,fun _ _ p q => h.top p (q.trans_le l),h.layer⟩

theorem same {a : ℕ × Scores} (u : Acc (R r) a) (v : Acc (test r) (a.1,E))
    (h : Rel r a.1 D E a.2 M) : u.rank=v.rank := by
  induction u generalizing D E M with
  | intro b z ih =>
    apply le_antisymm
    · rw [Acc.rank_eq (Acc.intro b z),Ordinal.iSup_le_iff]
      rintro ⟨⟨m,G⟩,l,B,f,k,t,j⟩
      change G=B at j
      subst G
      obtain ⟨A,Q,T,e,o⟩ := h.fromOld k
      have p : test r (m,Q) (b.1,E) := ⟨_,e,t⟩
      exact Order.succ_le_iff.mpr
        ((ih (m,B) ⟨_,_,_,k,t,rfl⟩ (v.inv p) (o.trim (Nat.le_of_lt t))).trans_lt
          (v.rank_lt_of_rel p))
    rw [Acc.rank_eq v,Ordinal.iSup_le_iff]
    rintro ⟨⟨m,G⟩,l,e,t⟩
    obtain ⟨A,B,T,f,k,o⟩ := h.toOld e
    have p : R r (m,B) b := ⟨_,_,_,k,t,rfl⟩
    exact Order.succ_le_iff.mpr
      ((ih (m,B) p (v.inv ⟨_,e,t⟩) (o.trim (Nat.le_of_lt t))).symm.trans_lt
        ((Acc.intro b z).rank_lt_of_rel p))

theorem dropped (h : 0<r) (m : ℕ) :
    rank true r 0 m=roundRank h m := by
  have a := frame true r 0 m
  have b : Acc (test r) (m,seed r 0) := by rw [←all_test];exact a
  have c := initialPair r m
  have w : Rel r m (seed r 0) (seed r 0) Scores.initial (fun _ _ t => t) :=
    ⟨c.1,c.2.1,c.2.2⟩
  exact (shiftRank (all_test r) a b).trans
    (same (a:=start m) (round_accessible h m) b w).symm

theorem two_cols (h : 0<r) : fixed r 2=seedRank (r+1) := by
  rw [finite,normal_lub r 0]
  simp_rw [dropped h]
  exact le_antisymm (ciSup_le fun n => (roundRank_lt _ n).le)
    ((rounds_lub h).2 (by rintro _ ⟨n,rfl⟩;exact le_ciSup bddAbove_of_small n))

#print axioms dropped
#print axioms two_cols
end OneY.PairPTO.Window.Relax.Cap
