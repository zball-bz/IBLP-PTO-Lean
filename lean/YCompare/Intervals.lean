import YCompare.Meter

/-! Positive connections in the first layer occupy intervals.
In preparations from three initial columns, an entry ≥2 off the
diagonal can only end at the final column, which trimming removes. -/
namespace YCompare.Meter
open OneY.PairPTO
variable {D E : Scores} {m n c u x y z j k : ℕ} {f : ℕ → ℕ}

structure Interval (D : Scores) (n : ℕ) : Prop where
  valid : D.Valid 1 n
  full : ∀ {x y z}, x<y → y<z → z<n → 0<D 0 x z → 0<D 0 x y

def Last (D : Scores) (n : ℕ) : Prop :=
  ∀ x y, x<y → y<n → D 0 x y ≤ 2 ∧ (1<D 0 x y → y+1=n)

def Unit (D : Scores) (n : ℕ) : Prop :=
  ∀ x y, x<y → y<n → D 0 x y ≤ 1

theorem score_copy (D : Scores) (c u j x y : ℕ) :
    D.copy c u 0 j 0 x y =
    if y<u then D 0 x y else if x < c then D 0 x (y-(u-c))
    else if x<u then min (min j (D 0 x u)) (D 0 c (y-(u-c)))
    else D 0 (x-(u-c)) (y-(u-c)) := by
  simp only [Scores.copy,Score.copy,Score.seam,Score.updated_above le_rfl]
  rfl

theorem initial_intervals (n : ℕ) : Interval Scores.initial n :=
  ⟨Scores.initial_valid _ _,fun {_ _ _} _ _ _ _ => Nat.zero_lt_succ _⟩

theorem Interval.through (a : Interval D n) (cu : c < u) (un : u<n)
    (e : 0<D 0 c u) (l : c ≤ x) (b : x ≤ u) : 0<D 0 c x := by
  rcases l.eq_or_lt with rfl|lo
  · exact (a.valid.layer (by decide)).diag (cu.trans un)
  rcases b.eq_or_lt with rfl|hi
  · exact e
  exact a.full lo hi un e

theorem Interval.past (a : Interval D n) (cu : c < u) (un : u<n)
    (e : 0<D 0 c u) (l : x < c) (cy : c ≤ y) (yn : y<n)
    (p : 0<D 0 x y) : 0<D 0 x u := by
  have h : 0<D 0 x c := by
    rcases cy.eq_or_lt with rfl|h
    · exact p
    exact a.full l h yn p
  have k := (a.valid.layer (by decide : 0<1)).same l cu un
  omega

theorem Interval.copy (a : Interval D n) (cu : c < u) (un : u<n) (p : j+1 ≤ D 0 c u) :
    Interval (D.copy c u 0 j) (n+(u-c)) := by
  refine ⟨a.valid.copy cu un (by decide) p,?_⟩
  intro x y z xy yz zn e
  rw [score_copy] at e ⊢
  by_cases zu : z<u
  · rw [if_pos zu] at e
    rw [if_pos (by omega)]
    exact a.full xy yz (by omega) e
  rw [if_neg zu] at e
  by_cases xc : x < c
  · rw [if_pos xc] at e
    split
    · next yu =>
      have f := a.past cu un (by omega) xc (by omega) (by omega) e
      exact a.full xy yu un f
    exact a.full (by omega) (by omega) (by omega) e
  rw [if_neg xc] at e
  by_cases xu : x < u
  · rw [if_pos xu] at e
    split
    · next yu => exact a.full xy yu un (by omega)
    · have t := a.through (c:=c) (u:=z-(u-c)) (x:=y-(u-c)) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      omega
  rw [if_neg xu] at e
  rw [if_neg (by omega),if_neg xc,if_neg xu]
  exact a.full (by omega) (by omega) (by omega) e

theorem Last.copy (a : Last D n) (cu : c < u) (un : u<n) (p : j+1 ≤ D 0 c u) :
    Last (D.copy c u 0 j) (n+(u-c)) := by
  intro x y xy yn
  have paid := (a c u cu un).1
  rw [score_copy]
  split
  · have v := a x y xy (by omega)
    omega
  split
  · have v := a x (y-(u-c)) (by omega) (by omega)
    omega
  split
  · omega
  have v := a (x-(u-c)) (y-(u-c)) (by omega) (by omega)
  omega

theorem first_cut (q : Scores.Round 1 3 Scores.initial m E) : Interval E m ∧ Unit E m := by
  obtain ⟨b,H,e,l,s,rfl⟩ := q
  have aux : Interval E b ∧ Last E b := by
    clear s
    induction l with
    | refl =>
      refine ⟨initial_intervals _,?_⟩
      intro x y l k
      simp only [Scores.initial]
      omega
    | @step n F g c u k j _ cu un kh pay ih =>
      obtain rfl : k=0 := by omega
      exact ⟨ih.1.copy cu un pay,ih.2.copy cu un pay⟩
  refine ⟨⟨aux.1.valid.trim s.le,?_⟩,?_⟩
  · exact fun {_ _ _} x y z p => aux.1.full x y (z.trans s) p
  intro x y xy ym
  have a := aux.2 x y xy (ym.trans s)
  omega

theorem Unit.copy (a : Unit D n) (cu : c < u) (un : u<n) :
    Unit (D.copy c u 0 0) (n+(u-c)) := by
  intro x y xy yn
  rw [score_copy]
  split
  · exact a _ _ xy (by omega)
  split
  · exact a _ _ (by omega) (by omega)
  split
  · omega
  exact a _ _ (by omega) (by omega)

#print axioms Interval.copy
#print axioms first_cut
#print axioms Unit.copy
end YCompare.Meter
