import ZThree.SlotMatch

/-! The external induction on the number of slots. Only the first
two slots require independent endpoint stabilization. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space Clock Terms
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G b d p : Obj D} {φ : Query} {H : Gauge W K P G} {C : Spec H}
    {n r : ℕ} {F : Matrix D} {R : Cell D}

def InitialStable (_H : Gauge W K P G) (φ : Query) :=
  ∀ v : Generic W K P, ∀ n : ℕ, n≤1 → ∀ a b, W.has a → W.has b →
    High W K a → High W K b → ∀ d, before d a → before d b →
    (v.marking (G:=G) φ a (tag D n) d ↔ v.marking (G:=G) φ b (tag D n) d)

def BaseCell (_H : Gauge W K P G) (φ : Query) (n : ℕ) : Cell D :=
  fun d p => ∃ b, W.has b ∧ High W K b ∧ before d b ∧ Gamma W K P G φ b (tag D n) d p

theorem base_price (H : Gauge W K P G) (φ : Query) (n : ℕ) :
    Price W 1 (BaseCell H φ n) := by
  refine oneEx ?_
  intro Y υ π m b k
  have e := m.pull (Mark.id W).fst
  exact H.rules.both (high_positive H.force.data k)
    (H.rules.both ((Plain.before e k).grade _ _) (gamma_delta H φ k
      (Mark.const (Scope.down H.numbers.omega (tag_mem D n))) e (m.pull (Mark.snd _ _)) false))

theorem base_match [_root_.Countable M.R] [_root_.Countable M.F]
    (t : InitialStable H φ) (l : n≤1) (a : Obj D) :
    MatchesAt H φ n (BaseCell H φ n) a := by
  intro A _ u h d m p k
  refine ⟨?_,fun e => ⟨_,u,h,m,e⟩⟩
  rintro ⟨b,w,g,s,e⟩
  exact (H.force.identify k (gamma_regular H φ w (tag D n) d)
    (gamma_regular H φ u _ _) (fun v => t v _ l _ _ w u g h d s m)).mp e

def Tower (H : Gauge W K P G) (φ : Query) (r n : ℕ) :=
  ∃ F, Budget W F n ∧ Require W K r (Synchronized H φ n F)

theorem insert_cell (s : Budget W F n)
    (k : Price W (max 1 n) R)
    (t : Require W K (r+1) (fun a => Synchronized H φ n F a ∧ MatchesAt H φ n R a)) :
    Tower H φ (r+1) (n+1) := by
  refine ⟨update F n R,?_,t.weaken ?_⟩
  · intro j h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|l
    · rwa [update_self]
    rw [update_of_ne l.ne]
    exact s _ l
  intro a _ q j h
  rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|l
  · rw [update_self];exact q.2
  rw [update_of_ne l.ne]
  exact q.1 _ l

theorem build_tower [_root_.Countable M.R] [_root_.Countable M.F]
    (w : Prepared W (r+1) K) (e : Engine.Implements G φ C.row) (c : InitialStable H φ)
    (l : n≤r+2) : Tower H φ (r+1) n := by
  induction n with
  | zero =>
    exact ⟨fun _ _ _ => False,fun _ h => (Nat.not_lt_zero _ h).elim,
      (Require.trivial W K _).weaken fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨F,s,t⟩ := ih (by omega)
    by_cases a : n≤1
    · refine insert_cell s (R:=BaseCell H φ n) ?_ ?_
      · rw [max_eq_left a];exact base_price _ _ _
      exact t.weaken fun _ _ h => ⟨h,base_match c a _⟩
    obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
    obtain ⟨L⟩ := single_price C.legalStmt φ (tag_mem D (j+2))
    obtain ⟨B⟩ := double_price C.faultStmt φ (tag_mem D (j+2))
    refine insert_cell s (R:=NextCell L B F) ?_ ?_
    · rw [max_eq_right (by omega : 1≤j+2)]
      exact next_price L B s (lower_schemas w.schemas (by omega))
    exact (t.and w.toWorking (gets_counter w B s (by omega))).weaken
      fun _ _ q => ⟨q.1,matches_next e L B q.1 q.2⟩

#print axioms build_tower
end GapStudy.ThreeSort.Local.Obj.Lab
