import Carry.Necessary

/-!
Isolate one update law. At the highest level keep the original
geometric score update. At each moving level use the uniform
column shift of Price.copy. The initial arrays, permissions,
arbitrary preparation scripts and strict truncations are unchanged.
All arguments here concern externally defined relations on finite data.
-/
namespace OneY.PairPTO.Window.Relax
open Ordinal
open Price (old old_of_ge old_of_lt old_lt old_strict)
variable {r H n m c u k j i x y t p : ℕ} {D E : Scores} {M : Prices}

def update (r : ℕ) (D : Scores) (c u k j : ℕ) : Scores := fun i =>
  if i<r then Prices.copy D c u k j i else Scores.copy D c u k j i

inductive Prep (r n : ℕ) (D : Scores) : ℕ → Scores → (ℕ → ℕ) → Prop
  | refl : Prep r n D n D id
  | step {m E e c u k j} :
    Prep r n D m E e → c<u → u<m → k<r+1 → j+1 ≤ E k c u →
    Prep r n D (m+(u-c)) (update r E c u k j) (old c u ∘ e)

def round (r : ℕ) (n : ℕ) (D : Scores) (m : ℕ) (E : Scores) :=
  ∃ l F e, Prep r n D l F e ∧ m<l ∧ E=F

def step (r : ℕ) (a b : ℕ × Scores) := round r b.1 b.2 a.1 a.2

theorem Prep.one (cu : c<u) (un : u<n) (h : k<r+1) (l : j+1≤D k c u) :
    Prep r n D (n+(u-c)) (update r D c u k j) (old c u) :=
  .step .refl cu un h l

theorem Prep.last {e} (h : Prep r n D m E e) (l : 0<n) : e (n-1)=m-1 ∧ 0<m := by
  induction h with
  | refl => exact ⟨rfl,l⟩
  | @step m E e c u k j _ cu un _ _ ih =>
    simp only [Function.comp_apply,ih.1,old_of_ge (by omega : c≤m-1)]
    omega

theorem Prep.trans {l F e f} (p : Prep r n D m E e) (g : Prep r m E l F f) :
    Prep r n D l F (f ∘ e) := by
  induction g with
  | refl => exact p
  | step _ a b c d ih => exact .step ih a b c d

theorem before {e l F} (a : Prep r n D m E e) (q : round r m E l F) : round r n D l F := by
  obtain ⟨v,T,f,p,j,rfl⟩ := q
  exact ⟨_,_,_,a.trans p,j,rfl⟩

theorem top_bound (h : ∀ {x y}, x<y → y<n → D r x y≤H)
    (diag : ∀ x, x<n → D r x x≤H+1) (cu : c<u) (un : u<n)
    (ki : k<r+1) (p : j+1≤D k c u) :
    let F := update r D c u k j
    (∀ {x y}, x<y → y<n+(u-c) → F r x y≤H) ∧
    ∀ x, x<n+(u-c) → F r x x≤H+1 := by
  dsimp only [update,if_neg (Nat.lt_irrefl r),Scores.copy]
  have ok : Score.cap (D r) u k j r ≤ H := by
    unfold Score.cap
    rw [if_neg (by omega : ¬r<k)]
    split
    · next e =>
      subst k
      exact (Nat.le_of_succ_le (p.trans (h cu un)))
    exact Nat.zero_le _
  constructor
  · intro x y a b
    rw [if_neg (Nat.lt_irrefl _), Score.copy]
    split_ifs with e f g
    · exact h a (e.trans un)
    · exact h (by omega) (by omega)
    · exact (min_le_of_left_le (min_le_of_left_le ok))
    rw [Score.updated_above (by omega : k ≤ r)]
    exact h (by omega) (by omega)
  intro x b
  rw [if_neg (Nat.lt_irrefl _), Score.copy]
  split_ifs
  · exact diag _ (by omega)
  · omega
  rw [Score.updated_above (by omega : k ≤ r)]
  exact diag _ (by omega)


structure Above (r H n : ℕ) (D : Scores) (M : Prices) : Prop where
  localTable : M.Valid (r+1) (H+n)
  top : ∀ {x y}, x<y → y<n → D r x y < H
  dia : ∀ x, x<n → D r x x ≤ H
  reads : ∀ {i x y t}, i<r+1 → x<y → y<n → t<D i x y →
    (if i<r then H+t else t) < M i (H+x) (H+y)
  diag : ∀ {i x t}, i<r → x<n → t<D i x x → H+t < M i (H+x) (H+x)

theorem Above.whole (w : Above r H n D M) (a : i<r) (xy : x≤y) (yn : y<n) (l : 0<D i x y) :
    H+D i x y≤M i (H+x) (H+y) := by
  have p : D i x y-1<D i x y := by omega
  rcases xy.eq_or_lt with e|e
  · subst y;have := w.diag a yn p;omega
  have b := w.reads (Nat.lt_succ_of_lt a) e yn p
  rw [if_pos a] at b;omega

theorem Above.payment (w : Above r H n D M) (ki : k<r+1) (cu : c<u)
    (un : u<n) (pay : j+1≤D k c u) :
    let p := if k<r then H+j else j
    Admits r H k p ∧ p+1≤M k (H+c) (H+u) := by
  refine ⟨⟨ki,?_⟩,w.reads ki cu un pay⟩
  rcases (Nat.le_of_lt_succ ki).eq_or_lt with e|e
  · subst k
    exact .inr (by simp only [Nat.lt_irrefl,↓reduceIte]; have := w.top cu un;omega)
  exact .inl e

theorem full (r : ℕ) (l : n ≤ H) (_h : 0<H) :
    Above r H n Scores.initial Prices.full := by
  refine ⟨Prices.full_valid _ _,?_,?_,?_,?_⟩ <;>
    simp only [Scores.initial,Prices.full] <;> intros <;> (first | omega | split_ifs <;> omega)

end OneY.PairPTO.Window.Relax
