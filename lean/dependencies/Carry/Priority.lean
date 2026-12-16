import Carry.Hole

/-! Larger payments dominate smaller ones, including payments at a
different band. This works after the change of coordinates. -/
namespace OneY.PairPTO.Window.Relax.Priority
open Ordinal
variable {r n m c u k j i x y t p q l : ℕ} {D E F G : Scores} {g : Bool}

def Small (r n : ℕ) (D : Scores) :=
  ∀ ⦃i x y⦄, i≤r → x≤y → y<n → D i x y≤x+1

def Below (r n : ℕ) (D E : Scores) :=
  ∀ ⦃i x y⦄, i≤r → x≤y → y<n → D i x y≤E i x y

theorem formula (hi : i≤r) (hk : k≤r) :
    update r D c u k p i x y =
      if y<u then D i x y else if x<c then D i x (y-(u-c))
      else if x<u then min (min (Prices.cap k p u i) (D i x u)) (row r c u i D c (y-(u-c)))
      else row r c u i D (x-(u-c)) (y-(u-c)) := by
  unfold update row
  by_cases ir : i<r
  · rw [if_pos ir,if_pos ir]
    rfl
  have k0 : k ≤ i := by omega
  rw [if_neg ir,if_neg ir]
  unfold Scores.copy Score.copy Score.seam
  simp only [Score.updated_above k0,Score.cap,Prices.cap,if_neg (not_lt_of_ge k0)]

theorem Small.next (a : Small r n D) (cu : c<u) (un : u<n) (hk : k≤r) :
    Small r (n+(u-c)) (update r D c u k p) := by
  intro i x y hi xy yn
  rw [formula hi hk]
  split
  · next e => exact a hi xy (e.trans un)
  split
  · exact a hi (by omega) (by omega)
  split
  · next f => exact min_le_of_left_le (min_le_of_right_le (a hi f.le un))
  have h := a (x:=x-(u-c)) (y:=y-(u-c)) hi (by omega) (by omega)
  unfold row;split
  · change Price.liftPrice _ _ _ ≤ _
    unfold Price.liftPrice;split <;> omega
  exact h.trans (by omega)

theorem Below.row_le (a : Below r n D E) (hi : i≤r) (xy : x≤y) (yn : y<n) :
    row r c u i D x y ≤ row r c u i E x y := by
  unfold row; split
  · exact Price.liftPrice_mono (a hi xy yn)
  exact a hi xy yn

def Before (k p l q : ℕ) := k<l ∨ k=l ∧ p≤q

theorem Before.cap (b : Before k p l q) (h : p≤u) (i : ℕ) :
    Prices.cap k p u i ≤ Prices.cap l q u i := by
  unfold Before at b
  unfold Prices.cap
  split_ifs <;> omega

theorem Below.next (a : Below r n D E) (cu : c<u) (un : u<n) (hk : k≤r) (hl : l≤r)
    (b : Before k p l q) (h : p≤u) :
    Below r (n+(u-c)) (update r D c u k p) (update r E c u l q) := by
  intro i x y hi xy yn
  rw [formula hi hk, formula hi hl]
  split
  · next e => exact a hi xy (e.trans un)
  split
  · exact a hi (by omega) (by omega)
  split
  · next f =>
      exact min_le_min (min_le_min (b.cap h i) (a hi f.le un))
        (a.row_le hi (by omega) (by omega))
  exact a.row_le hi (by omega) (by omega)

def Ok (g : Bool) (r : ℕ) (D : Scores) (c u k p : ℕ) :=
  k≤r ∧ p+1≤D k c u ∧ (g=true → Legal r D k p c)

def Max (g : Bool) (r : ℕ) (D : Scores) (c u k p : ℕ) :=
  Ok g r D c u k p ∧ ∀ l q, Ok g r D c u l q → Before l q k p

theorem Ok.lift (a : Below r n D E) (s : Small r n E) (cu : c<u) (un : u<n)
    (b : Ok g r D c u k p) : Ok g r E c u k p := by
  refine ⟨b.1,b.2.1.trans (a b.1 cu.le un),fun h => ?_⟩
  rcases b.2.2 h with e|⟨pc,t⟩
  · exact .inl e
  exact Or.inr ⟨pc,le_antisymm (s b.1 pc (cu.trans un))
    (t.ge.trans (a b.1 pc (cu.trans un)))⟩

theorem greatest {P : ℕ → Prop} (h : ∃ a, P a)
    (b : ∃ N, ∀ a, P a → a≤N) : ∃ a, P a ∧ ∀ t, P t → t≤a := by
  classical
  obtain ⟨N,e⟩ := b
  obtain ⟨x,hx⟩ := h
  let F := (Finset.range (N+1)).filter P
  have m (t) (ht : P t) : t ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (e _ ht)),ht⟩
  have ne : F.Nonempty := ⟨_,m _ hx⟩
  exact ⟨F.max' ne,(Finset.mem_filter.mp (F.max'_mem ne)).2,fun t ht => F.le_max' _ (m _ ht)⟩

theorem Ok.high (b : Ok g r D c u k p) : ∃ l q, Max g r D c u l q := by
  obtain ⟨l,h,z⟩ := greatest (P:=fun i => ∃ v, Ok g r D c u i v)
    ⟨k,p,b⟩ ⟨r,by rintro _ ⟨_,o⟩;exact o.1⟩
  obtain ⟨q,t,w⟩ := greatest h ⟨D l c u,fun _ a => Nat.le_of_succ_le a.2.1⟩
  refine ⟨l,q,t,?_⟩
  intro j v o
  rcases (z j ⟨v,o⟩).eq_or_lt with e|e
  · subst j;exact Or.inr ⟨rfl,w v o⟩
  exact Or.inl e

theorem single (a : Max g r D c u k p) (b : Max g r D c u l q) : k=l ∧ p=q := by
  have x := a.2 l q b.1
  have y := b.2 k p a.1
  unfold Before at *
  omega

#print axioms Below.next
#print axioms Ok.high
end OneY.PairPTO.Window.Relax.Priority
