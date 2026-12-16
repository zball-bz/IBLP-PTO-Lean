import OneYTruth.Gap.GOne

/-!
# Finite coefficients in order of their greatest difference

Every natural number codes a function of finite support. The left
projection deletes the current coefficient and is strictly smaller
on a positive code. A cap bounds the leading difference of any two
terms in the relevant initial part.
-/
namespace OmegaY.PTO.Gap.Power
open OneY.PairPTO OneY.PairPTO.ACA

def tail (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => (tail x i).unpair.1
def digit (x i : ℕ) := (tail x i).unpair.2

theorem tail_s (x i : ℕ) : tail x (i+1) = tail x.unpair.1 i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun z : ℕ => z.unpair.1) ih

theorem digit_s (x i : ℕ) : digit x (i+1) = digit x.unpair.1 i := by
  rw [digit,tail_s];rfl

theorem small {x i : ℕ} (h : x ≤ i) : digit x i = 0 := by
  induction i generalizing x with
  | zero => have : x = 0 := by omega
            subst x; rfl
  | succ i ih =>
    rw [digit_s]
    apply ih
    by_cases a : 1 ≤ x
    · have := Nat.unpair_lt a
      omega
    have : x = 0 := by omega
    subst x
    exact Nat.zero_le _

theorem inj {x y : ℕ} (p : ∀ i, digit x i = digit y i) : x = y := by
  suffices ∀ n a b, a+b ≤ n → (∀ i, digit a i = digit b i) → a=b from
    this (x+y) _ _ le_rfl p
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b l h
    by_cases e : a+b = 0
    · omega
    have t : a.unpair.1 + b.unpair.1 ≤ n := by
      have := Nat.unpair_left_le a
      have := Nat.unpair_left_le b
      by_cases z : 1 ≤ a
      · have := Nat.unpair_lt z
        omega
      have := Nat.unpair_lt (show 1 ≤ b by omega)
      omega
    have d := ih _ _ t fun i => by simpa only [digit_s] using h (i+1)
    have u : a.unpair.2 = b.unpair.2 := h 0
    exact (Nat.pair_unpair a).symm.trans ((congrArg₂ Nat.pair d u).trans (Nat.pair_unpair b))

def changeDigit (x v : ℕ) : ℕ → ℕ
  | 0 => Nat.pair x.unpair.1 v
  | i+1 => Nat.pair (changeDigit x.unpair.1 v i) x.unpair.2

theorem digit_change (x v i j : ℕ) :
    digit (changeDigit x v i) j = if j = i then v else digit x j := by
  induction i generalizing x j with
  | zero =>
    cases j with
    | zero => simp [changeDigit,digit,tail]
    | succ j => simp [changeDigit,digit_s]
  | succ i ih =>
    cases j with
    | zero => simp [changeDigit,digit,tail]
    | succ j => simp [changeDigit,digit_s,ih]

theorem digit_pr : Primrec₂ digit := by
  have u : Primrec₂ (fun _ : ℕ => fun p : ℕ × ℕ => p.2.unpair.1) :=
    Primrec₂.mk (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))
  have t : Primrec₂ tail := by
    refine (Primrec.nat_rec Primrec.id u).of_eq ?_
    intro a n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun z : ℕ => z.unpair.1) ih
  exact Primrec₂.mk (Primrec.snd.comp (Primrec.unpair.comp t))

def At (B : ℕ → ℕ → Prop) (x y j : ℕ) :=
  digit x j < digit y j ∧ ∀ i, B j i → digit x i = digit y i

def cmp (B : ℕ → ℕ → Prop) (x y : ℕ) := ∃ j, At B x y j

def high (B : ℕ → ℕ → Prop) (i x y : ℕ) := ∃ j, At B x y j ∧ ¬ B j i

variable {B : ℕ → ℕ → Prop} {x y z i j : ℕ}

theorem cut_at (B : ℕ → ℕ → Prop) (x y j : ℕ) :
    At B x y j ↔ digit x j < digit y j ∧
      ∀ i < max x y, B j i → digit x i = digit y i := by
  constructor
  · exact fun h => ⟨h.1,fun i _ => h.2 i⟩
  rintro ⟨a,b⟩
  refine ⟨a,fun i l => ?_⟩
  by_cases e : i < max x y
  · exact b i e l
  rw [small (x:=x) (i:=i) (by omega),small (x:=y) (i:=i) (by omega)]

theorem at_bound (h : At B x y j) : j < y := by
  by_contra! t
  have l := h.1
  rw [small t] at l
  omega

section PR
variable {T : Type} [Primcodable T] {f g q : T → ℕ}

theorem at_pr (hb : PrimrecRel B) (a : Primrec f) (b : Primrec g) (c : Primrec q) :
    PrimrecPred fun t => At B (f t) (g t) (q t) := by
  have r : PrimrecRel fun i (t : T) => B (q t) i → digit (f t) i = digit (g t) i :=
    ((hb.comp (c.comp Primrec.snd) Primrec.fst).not.or
      (Primrec.eq.comp (digit_pr.comp (a.comp Primrec.snd) Primrec.fst)
        (digit_pr.comp (b.comp Primrec.snd) Primrec.fst))).of_eq (fun _ => or_iff_not_imp_left.trans (by simp))
  exact ((Primrec.nat_lt.comp (digit_pr.comp a c) (digit_pr.comp b c)).and
    (r.forall_mem_list.comp (Primrec.list_range.comp (Primrec.nat_max.comp a b)) Primrec.id)).of_eq
      fun _ => by simp only [List.mem_range,id_eq,← cut_at]

theorem cmp_pr (hb : PrimrecRel B) : PrimrecRel (cmp B) := by
  have r : PrimrecRel fun i (p : ℕ × ℕ) => At B p.1 p.2 i :=
    at_pr hb (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd) Primrec.fst
  apply (r.exists_mem_list.comp (Primrec.list_range.comp Primrec.snd) Primrec.id).of_eq
  simp only [List.mem_range]
  exact fun _ => ⟨fun ⟨i,_,v⟩ => ⟨i,v⟩,fun ⟨i,v⟩ => ⟨i,at_bound v,v⟩⟩

theorem high_pr (hb : PrimrecRel B) : PrimrecRel fun (u y : ℕ) => high B u.unpair.1 u.unpair.2 y := by
  have a := Primrec.fst.comp (Primrec.snd : Primrec (fun z : ℕ × ℕ × ℕ => z.2))
  have r : PrimrecRel fun i (p : ℕ × ℕ) =>
      At B p.1.unpair.2 p.2 i ∧ ¬ B i p.1.unpair.1 :=
    (at_pr hb (Primrec.snd.comp (Primrec.unpair.comp a)) (Primrec.snd.comp Primrec.snd)
      Primrec.fst).and (hb.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp a))).not
  apply (r.exists_mem_list.comp (Primrec.list_range.comp Primrec.snd) Primrec.id).of_eq
  simp only [List.mem_range]
  exact fun _ => ⟨fun ⟨i,_,v⟩ => ⟨i,v⟩,fun ⟨i,v⟩ => ⟨i,at_bound v.1,v⟩⟩
end PR
end OmegaY.PTO.Gap.Power
