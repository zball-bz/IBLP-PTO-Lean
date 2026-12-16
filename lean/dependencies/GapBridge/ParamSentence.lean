import OneYTruth.Gap.GOne

/-!
# A single quantified sentence for internally many layers at a fixed key arity

We use only the five laws needed by the fair plan, so the order can
be restricted above the padded prefix. The guard tests the last band.
Adapted from OneYTruth/Gap/GOneCalcSentence.lean and
OneYTruth/OmegaPTO/FormulaReading.lean of Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Param
open OneY.PairPTO.ACA Second Formula Raw Transfer Function
open OmegaY.PTO.Sentence
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
  {ρ : ℕ → N} {η : ℕ → N → Prop}

def vocab (W : ℕ → N → N → Prop) (K : ℕ) (r : N) (L E : N → Prop) :
    ℕ → N → N → Prop :=
  fun i => if i = 6 then fun _ y => W succIndex r y else Sentence.language W K 0 L E i

def reading (A : Raw W) (K : ℕ) (r : N) (L E : N → Prop) :
    Data (vocab W K r L E) where
  G := ⟨A.pair,A.left,A.right,A.left_pair,A.right_pair,A.pair_unpair,
    funext fun x => funext fun y => propext ((A.fst_graph x y).trans eq_comm),
    funext fun x => funext fun y => propext ((A.snd_graph x y).trans eq_comm)⟩
  lookup := A.lookup
  get := (data A K 0 L E).get
  layers := A.S r
  arity := num A K
  z := A.zero
  S := A.S
  r_eq := funext fun _ => funext fun y => propext ((A.succ_graph r y).trans eq_comm)
  k_eq := graph_const A K
  z_eq := (data A K 0 L E).z_eq
  s_eq := (data A K 0 L E).s_eq

structure Laws {V : ℕ → N → N → Prop} (B : Data V) : Prop where
  irrefl : ∀ x, ¬V 0 x x
  trans : ∀ x y z, V 0 x y → V 0 y z → V 0 x z
  seed : ∃ p E, V 0 p E ∧ ∃ t, B.High t ∧ ∀ k, V 2 k B.layers → B.R k t p E
  weaken : ∀ k p q x y, B.Fits p x → (B.Earlier p q ∨ B.Equal p q) →
    B.R k q x y → B.R k p x y
  reflect : B.Reflect

def Witness (A : Raw W) (D : (N → Prop) → Prop) (K : ℕ) (r : N) :=
  ∃ L, D L ∧ ∃ E, D E ∧ Laws (reading A K r L E) ∧ Induct D (Sentence.decode W L)

def clauses : Fml :=
  ((all' 0 (.neg (.rel 0 0 0))).and
    (all' 0 (all' 1 (all' 2 (arr (.rel 0 0 1) (arr (.rel 0 1 2) (.rel 0 0 2))))))).and
    (Sentence.seed.and (Sentence.weaken.and Sentence.reflect))

set_option maxHeartbeats 1200000 in
theorem read_clauses {V : ℕ → N → N → Prop} (B : Data V) (σ : ℕ → N) :
    clauses.Real V (fun _ => False) σ ↔ Laws B := by
  simp (disch := decide) only [clauses,Sentence.seed,Sentence.weaken,Transfer.real_all,real_alt,
    real_arr,Fml.Real,B.toReading.real_edge,B.real_high,B.real_fits,B.real_earlier,B.real_equal,
    Data.real_bound,B.r_eq,B.real_reflect]
  simp
  constructor
  · rintro ⟨⟨a,b⟩,c,d,e⟩
    exact ⟨a,b,c,d,e⟩
  · exact fun h => ⟨⟨h.irrefl,h.trans⟩,h.seed,h.weaken,h.reflect⟩

def boundedSlots : Fml → Bool
  | .eq _ _ => true
  | .rel _ x y => decide (x < 30 ∧ y < 30)
  | .pred _ => false
  | .neg p => boundedSlots p
  | .and p q => boundedSlots p && boundedSlots q
  | .ex x p => decide (x ≠ 31) && boundedSlots p

set_option maxRecDepth 4096 in
theorem ok_clauses : boundedSlots clauses = true := by decide +kernel

def translate (K : ℕ) : Fml → Formula
  | .eq x y => .eq x y
  | .rel i x y => if i < 2 then Sentence.coded i x y else if i = 6 then
      .rel succIndex 31 y else .rel (Sentence.symbols K 0 0 0 i) x y
  | .pred x => .eq x x
  | .neg p => .neg (translate K p)
  | .and p q => .and (translate K p) (translate K q)
  | .ex x p => .ex x (translate K p)

theorem translated (K : ℕ) (p : Fml) (ok : boundedSlots p = true) :
    (translate K p).Real W D ρ η ↔
    p.Real (vocab W K (ρ 31) (η 0) (η 1)) (fun _ => False) ρ := by
  induction p generalizing ρ with
  | eq => rfl
  | rel i x y =>
    simp [boundedSlots] at ok
    rw [translate]
    by_cases a : i < 2
    · rw [if_pos a,Sentence.real_coded ok.1 ok.2]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
    rw [if_neg a]
    by_cases b : i = 6
    · subst i
      rfl
    rw [if_neg b,Real,Fml.Real,vocab,if_neg b,language,
      if_neg (show i ≠ 0 by omega),if_neg (show i ≠ 1 by omega)]
  | pred => contradiction
  | neg _ ih => exact not_congr (ih ok)
  | and p q ih jh =>
    rw [boundedSlots,Bool.and_eq_true] at ok
    exact and_congr (ih ok.1) (jh ok.2)
  | ex i p ih =>
    simp only [boundedSlots,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine exists_congr fun x => ?_
    rw [ih ok.2,update_of_ne ok.1.symm]

def statement (K : ℕ) : Formula :=
  .all 31 (.exSet 0 (.exSet 1 (.and (translate K clauses) Sentence.wellFounded)))

theorem real_statement (A : Raw W) (K : ℕ) :
    (statement K).Real W D ρ η ↔ ∀ r, Witness A D K r := by
  simp only [statement,Formula.real_all,Real,translated _ _ ok_clauses,Sentence.real_wellFounded]
  simp only [update_self,update_of_ne (show (0:ℕ) ≠ 1 by decide)]
  exact forall_congr' fun r => exists_congr fun L => and_congr Iff.rfl
    (exists_congr fun E => and_congr Iff.rfl
      (and_congr (read_clauses (reading A K r L E) _) Iff.rfl))

#print axioms real_statement
end OmegaY.PTO.Gap.Param
