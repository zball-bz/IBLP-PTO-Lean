import IBLPShift.StarCut

/-!
# Optimality of the operation count

The cost is one per entry of an op sequence, independently of the
natural number used for that operation. The first entry from Limit
costs one too. No normal-form hypothesis is put on competing sequences.
-/
namespace IBLP.Shift.Star
open WF030
variable {X Y Z : Diagram}

theorem peel (w : List ℕ) (pre : Y <+: X) (e : run op X w = Z) :
    Y <+: Z ∨ ∃ l, l.length ≤ w.length ∧ run op Y l = Z := by
  induction w generalizing X with
  | nil => exact .inl (e ▸ pre)
  | cons i w ih =>
    by_cases eq : Y=X
    · exact .inr ⟨i::w,le_rfl,eq.symm ▸ e⟩
    rcases ih (keepPrefix pre eq i) e with p|⟨l,t,u⟩
    · exact .inl p
    exact .inr ⟨l,t.trans (Nat.le_succ _),u⟩

theorem visit (w : List ℕ) (pre : Y <+: X) (e : run op X w = Z)
    (s : Sound Y) (q : Path Y Z) :
    ∃ l, l.length ≤ w.length ∧ run op Y l = Z := by
  rcases peel w pre e with sub|r
  · rcases pathCases q with eq|d
    · exact ⟨[],Nat.zero_le _,eq⟩
    have a := des_lt s d
    have b := proper_lt (s.ofPath q) sub (by rintro rfl;exact a.false)
    exact (a.not_ge b.le).elim
  · exact r

def initialTest (T U : Diagram) :=
  decide (T.length < U.length) && decide (T = U.take T.length)

theorem smaller_test (h : initialTest X Y = true) (s : Sound Y) : R X < R Y := by
  obtain ⟨l,e⟩ := Bool.and_eq_true_iff.mp h
  have g : X.length < Y.length := of_decide_eq_true l
  exact proper_lt s (List.prefix_iff_eq_take.mpr (of_decide_eq_true e))
    (fun p => g.ne (congrArg List.length p))

def certificate (target : Diagram) : Diagram → List ℕ → Bool
  | V,[] => decide (V=target)
  | V,i::w => decide (V ≠ []) && (decide (i=0) || initialTest (op V (i-1)) target) &&
       certificate target (op V i) w

theorem shortest {v : List ℕ} (s : Path IBLP.D X) (c : certificate Y X v = true) :
    run op X v=Y ∧ ∀ w, run op X w=Y → v.length ≤ w.length := by
  induction v generalizing X with
  | nil =>
    exact ⟨of_decide_eq_true c,fun _ _ => Nat.zero_le _⟩
  | cons i v ih =>
    simp only [certificate,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
    have d := sound030.ofPath s
    have next := s.next i (d.always i)
    obtain ⟨a,small⟩ := ih next c.2
    have path' := (d.next i).paths.mp (show Generated op (op X i) Y from ⟨v,a⟩)
    have l := down next path'
    have yx := l.trans_lt (step_lt d ⟨c.1.1,i,rfl⟩)
    refine ⟨a,?_⟩
    intro w e
    cases w with
    | nil =>
      have g : X=Y := e
      exact (yx.ne (congrArg R g.symm)).elim
    | cons j w =>
      have ix : i≤j := by
        by_contra! h
        have u := c.1.2.resolve_left (by omega)
        have b : op X j <+: op X (i-1) := d.nested (by omega)
        have p := (d.next j).paths.mp (show Generated op (op X j) Y from ⟨w,e⟩)
        have z := down (s.next j (d.always j)) p
        have lo := down (s.next (i-1) (d.always _)) (Path.ofPrefix b)
        exact (smaller_test u (sound030.ofPath (next.trans path'))).not_ge (z.trans lo)
      obtain ⟨l,t,g⟩ := visit w (d.nested ix) e (d.next i) path'
      exact Nat.succ_le_succ ((small l g).trans t)

def fromB : List ℕ := [2,2,0,0] ++ List.replicate 8 1 ++ [2] ++ List.replicate 7 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem tested : certificate Q IBLP.B fromB = true := by cbv

theorem cost_B (w : List ℕ) (e : run op IBLP.B w=Q) : 20 ≤ w.length :=
  (shortest Path.belowB tested).2 _ e

theorem before_B (w : List ℕ) (e : run op I0 w=Q) : 21 ≤ w.length := by
  cases w with
  | nil =>
    have d : I0 = Q := e
    exact ((by decide : I0 ≠ Q) d).elim
  | cons i w =>
    have small : ∀ X : Diagram, X <+: Q → X.length < Q.length → run op X w=Q → False := by
      intro X u l v
      have s := path.trans (Path.ofPrefix u)
      have g := proper_lt (sound030.ofPath path) u (fun k => l.ne (congrArg List.length k))
      exact g.not_ge (down s ((sound030.ofPath s).paths.mp ⟨_,v⟩))
    have p : IBLP.B <+: op I0 i := by
      match i with
      | 0 => exact (small base (List.prefix_iff_eq_take.mpr rfl) (by decide) e).elim
      | 1 =>
        change run op (op I0 1) w=Q at e
        rw [show op I0 1=four by decide] at e
        exact (small four (List.prefix_iff_eq_take.mpr rfl) (by decide) e).elim
      | 2 => rw [I02]
      | i+3 => exact (show IBLP.B <+: IBLP.D from List.prefix_append _ _).trans (aboveD i)
    have sb := sound030.ofPath Path.belowB
    have pathB : Path IBLP.B Q := sb.paths.mp ⟨fromB,(shortest Path.belowB tested).1⟩
    obtain ⟨l,t,a⟩ := visit w p e sb pathB
    exact Nat.succ_le_succ ((cost_B _ a).trans t)

/-- No shorter op-sequence from any entry at Limit reaches Q. -/
theorem optimal (i : ℕ) (w : List ℕ) (e : fromLimit i w=Q) : 22 ≤ 1+w.length := by
  have sub : I0 <+: entry (i+2) := by rw [←entry0]; exact entry_prefix (by omega)
  rcases peel w sub e with pre|⟨l,t,g⟩
  · have h : I0 = Q.take I0.length := List.prefix_iff_eq_take.mp pre
    exact ((by decide : I0 ≠ Q.take I0.length) h).elim
  have := before_B l g
  omega

theorem exact_length : fromLimit 0 address=Q ∧ 1+address.length=22 ∧
    ∀ i w, fromLimit i w=Q → 22 ≤ 1+w.length :=
  ⟨address_eq,rfl,optimal⟩

#print axioms exact_length
end IBLP.Shift.Star
