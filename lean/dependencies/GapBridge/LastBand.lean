import OneY.PairPTO.Score

/-!
# What actually grows in a score table

For any positive number s+1 of bands, during any number of rounds every
top-band height is inherited from an original column. At every lower
band the heights can be arbitrarily large already within the first round
on a two-column input. A finite word of payments has an exact vector
of increments at the two marked columns.
-/
namespace IBLP02.Cap
open OneY.PairPTO
open Price (old old_of_ge old_of_lt)

variable {s n m w x y i c u k j t : Nat} {D E : Scores} {L : List Nat} {f : Nat → Nat}

theorem diag_copy (cu : c<u) (ks : k≤s) (z : Nat) :
    Scores.copy D c u k j s z z = D s (if z<u then z else z-(u-c))
      (if z<u then z else z-(u-c)) := by
  by_cases h : z<u
  · rw [if_pos h,Scores.copy,Score.copy_internal h]
  rw [if_neg h,Scores.copy,Score.copy,if_neg h,if_neg (show ¬z<c by omega),if_neg h,
    Score.updated_above ks]

theorem inherit_top (p : Scores.Prepare (s+1) n D m E f) (hz : x<m) :
    ∃ z, z<n ∧ E s x x=D s z z := by
  induction p generalizing x with
  | refl => exact ⟨x,hz,rfl⟩
  | @step m E e c u k j _ h l a _ ih =>
    rw [diag_copy h (Nat.le_of_lt_succ a)]
    exact ih (by split <;> omega)

inductive Play (s n : Nat) (D : Scores) : Nat → Scores → Prop where
  | nil : Play s n D n D
  | cons {m w : Nat} {A E : Scores} :
      Play s n D m A → Scores.Round s m A w E → Play s n D w E

theorem inherited (p : Play (s+1) n D m E) (hz : x<m) :
    ∃ z, z<n ∧ E s x x=D s z z := by
  induction p generalizing x with
  | nil => exact ⟨x,hz,rfl⟩
  | cons _ turn ih =>
    obtain ⟨l,F,g,p,h,rfl⟩ := turn
    obtain ⟨y,a,b⟩ := inherit_top p (Nat.lt_trans hz h)
    obtain ⟨z,d,e⟩ := ih a
    exact ⟨z,d,b.trans e⟩

theorem top_bound (p : Play (s+1) n Scores.initial m E) (hz : x<m) :
    E s x x ≤ n := by
  obtain ⟨z,h,e⟩ := inherited p hz
  rw [e]
  exact h

def amount (L : List Nat) (i : Nat) := (L.filter (fun k => decide (i<k))).length

def PairAt (s : Nat) (D : Scores) (x y : Nat) (L : List Nat) : Prop :=
  ∀ i, i≤s → D i x x=1+amount L i ∧ D i x y=1+amount L i ∧ D i y y=2+amount L i

theorem amount_cons (k i : Nat) (L : List Nat) :
    amount (k::L) i = if i<k then amount L i+1 else amount L i := by
  by_cases hi : i<k <;> simp [amount,hi]

theorem growth (cu : c<u) (r : PairAt s D c u L) (k : Nat) :
    PairAt s (Scores.copy D c u k 0) (old c u c) (old c u u) (k::L) := by
  intro i hi
  obtain ⟨a,b,z⟩ := r i hi
  rw [amount_cons]
  simp only [Scores.copy,Score.copy_old cu (Nat.le_refl _),Score.copy_old cu (Nat.le_of_lt cu)]
  by_cases l : i<k
  · have pc : Score.branch (D i) c k i c := ⟨l,Nat.le_refl _,Nat.le_refl _⟩
    have pu : Score.branch (D i) c k i u := ⟨l,Nat.le_of_lt cu,by omega⟩
    simp only [Score.updated,if_pos l,if_pos (show Score.branch (D i) c k i c ∧ D i c c≤D i c c from
      ⟨pc,Nat.le_refl _⟩),if_pos (show Score.branch (D i) c k i c ∧ D i c c≤D i c u from
      ⟨pc,by omega⟩),if_pos (show Score.branch (D i) c k i u ∧ D i c c≤D i u u from ⟨pu,by omega⟩)]
    omega
  simp only [if_neg l,Score.updated_above (by omega : k≤i)]
  exact ⟨a,b,z⟩

theorem vector (L : List Nat) (legal : ∀ k∈L, k≤s) :
    ∃ E, Scores.Round (s+1) 2 Scores.initial (L.length+1) E ∧
      ∀ i, i≤s → E i L.length L.length=1+amount L i := by
  suffices r : ∃ E f, Scores.Prepare (s+1) 2 Scores.initial (L.length+2) E f ∧
      PairAt s E L.length (L.length+1) L by
    obtain ⟨E,f,p,h⟩ := r
    exact ⟨E,⟨_,E,f,p,by omega,rfl⟩,fun i li => (h i li).1⟩
  induction L with
  | nil => exact ⟨_,_,.refl,by intro _ _;exact ⟨rfl,rfl,rfl⟩⟩
  | cons k L ih =>
    have l := legal k List.mem_cons_self
    obtain ⟨E,f,p,d⟩ := ih (fun m h => legal m (List.mem_cons_of_mem _ h))
    have h := Scores.Prepare.step (c:=L.length) (u:=L.length+1) (k:=k) (j:=0)
      p (by omega) (by omega) (by omega) (by rw [(d k l).2.1];omega)
    rw [List.length_cons,show L.length+1+2=(L.length+2)+(L.length+1-L.length) by omega]
    refine ⟨_,_,h,?_⟩
    have r := growth (Nat.lt_succ_self _) d k
    rw [old_of_ge (Nat.le_refl _),old_of_ge (Nat.le_succ _),show L.length.succ - L.length=1 by omega] at r
    exact r

theorem all_lower (s n : Nat) :
    ∃ E, Scores.Round (s+1) 2 Scores.initial (n+1) E ∧
      (∀ i, i<s → E i n n=n+1) ∧ E s n n=1 := by
  obtain ⟨E,p,h⟩ := vector (List.replicate n s) (s:=s) (by simp)
  rw [List.length_replicate] at p h
  refine ⟨E,p,fun i l => ?_,?_⟩
  · rw [h i (Nat.le_of_lt l)]
    simp [amount,l,Nat.add_comm]
  rw [h s (Nat.le_refl _)]
  simp [amount]

#print axioms top_bound
#print axioms all_lower
end IBLP02.Cap
