import GapBridge.YMove

/-!
# An exact Pascal lift of a legal 1-Y expression

The newly inserted lowest mountain has height c in column c, and
its extracted row is the entire original sequence with the original
inherited ancestry. This includes the padding columns.
-/
namespace OneY.Pascal
open Numeric YCertificate

def triangle (v : Nat → Nat) : Nat → Nat → Nat
  | 0, i => v i
  | n+1, i => triangle v n i + triangle v n (i+1)

def face (v : Nat → Nat) (r c : Nat) :=
  if r ≤ c then triangle v (c-r) r else 0

variable {s : ZeroY.Expr} {v w : Nat → Nat} {c i r t : Nat}

theorem tri_pos (hv : ∀ k, 0 < v k) (n j : Nat) : 0 < triangle v n j := by
  induction n generalizing j with
  | zero => exact hv j
  | succ n ih => rw [triangle]; exact Nat.add_pos_left (ih j) _

theorem tri_eq (n j : Nat) (q : ∀ k, k ≤ j+n → v k = w k) :
    triangle v n j = triangle w n j := by
  induction n generalizing j with
  | zero => exact q _ (Nat.le_refl j)
  | succ n ih =>
    rw [triangle,triangle,ih j (fun k l => q k (by omega)),
      ih (j+1) (fun k l => q k (by omega))]

theorem live (hv : ∀ k, 0 < v k) : 0 < face v r c ↔ r ≤ c := by
  unfold face
  split
  · exact iff_of_true (tri_pos hv _ _) (by assumption)
  · exact iff_of_false (Nat.lt_irrefl _) (by assumption)

theorem adjacent (v : Nat → Nat) (h : r ≤ c) :
    face v r (c+1) = face v r c + face v (r+1) (c+1) := by
  simp only [face,if_pos h,if_pos (show r ≤ c+1 by omega),if_pos (Nat.succ_le_succ h),
    Nat.succ_sub_succ_eq_sub,show c+1-r = (c-r)+1 by omega,triangle]

theorem top (v : Nat → Nat) (c : Nat) : face v c c = v c := by
  simp [face,triangle]

def packed (s : ZeroY.Expr) : List Nat :=
  (List.range s.values.length).map (face (val s 0) 0)

theorem legal (s : ZeroY.Expr) : ZeroY.Legal (packed s) := by
  constructor
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact (live (base s).positive).mpr (Nat.zero_le _)
  · rcases s.legal.2 with e|e
    · exact Or.inl (by simp [packed,e])
    right
    have nz : 0 < s.values.length := by
      apply Nat.lt_of_not_ge
      intro h
      rw [List.eq_nil_of_length_eq_zero (show s.values.length = 0 by omega)] at e
      contradiction
    have v : val s 0 0 = 1 := by
      change s.values[0]?.getD 1 = 1
      rw [← List.head?_eq_getElem?, e]
      rfl
    simp only [packed, List.head?_eq_getElem?, List.getElem?_map,
      List.getElem?_range nz, Option.map_some, top, v]

def up (s : ZeroY.Expr) : ZeroY.Expr := ⟨packed s,legal s⟩

@[simp] theorem length (s : ZeroY.Expr) : (up s).values.length = s.values.length := by
  simp [up,packed]

theorem read (h : c < s.values.length) :
    val (up s) 0 c = face (val s 0) 0 c := by
  change (packed s)[c]?.getD 1 = _
  simp [packed,List.getElem?_range h]

theorem last (h : c < s.values.length)
    (vals : ∀ j, j < s.values.length → val (up s) r j = face (val s 0) r j)
    (choice : ∃ F : ParentForest,
      par (up s) r c = restrictedParent F (val (up s) r) c ∧
      (r < c → F.parent c = some (c-1))) (lo : r < c) :
    par (up s) r c = some (c-1) := by
  obtain ⟨F,rule,edge⟩ := choice
  rw [rule,restrictedParent_some_iff]
  have p : c-1 < c := by omega
  refine ⟨ParentForest.ancestor_to_zeroY (.direct (edge lo)),?_,?_,?_⟩
  · rw [vals _ (by omega)]
    exact (live (base s).positive).mpr (by omega)
  · rw [vals _ h,vals _ (by omega)]
    have b := adjacent (val s 0) (by omega : r ≤ c-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at b
    have e : 0 < face (val s 0) (r+1) c := (live (base s).positive).mpr lo
    omega
  · intro q a _ _
    exact Nat.le_sub_one_of_lt (ZeroY.Forest.ancestor_lt F.parent_left a)

theorem rows_up (s : ZeroY.Expr) (r : Nat) :
    (∀ j, j < s.values.length → val (up s) r j = face (val s 0) r j) ∧
    (∀ j, j < s.values.length → r < j → par (up s) r j = some (j-1)) := by
  induction r with
  | zero =>
    refine ⟨fun _ h => read h,?_⟩
    intro j hj h
    apply last hj (fun _ q => read q) _ h
    refine ⟨linearForest,rfl,?_⟩
    cases j with
    | zero => omega
    | succ k => exact fun _ => rfl
  | succ r ih =>
    have vals : ∀ j, j < s.values.length →
        val (up s) (r+1) j = face (val s 0) (r+1) j := by
      intro j hj
      change (line (up s) r).difference j = _
      unfold Row.difference
      by_cases h : r < j
      · have f := ih.2 j hj h
        change (line (up s) r).forest.parent j = _ at f
        rw [f]
        change val _ r j - val _ r (j-1) = _
        rw [ih.1 j hj,ih.1 _ (by omega)]
        have eq := adjacent (val s 0) (by omega : r ≤ j-1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at eq
        omega
      · rw [face,if_neg (by omega : ¬r+1≤j)]
        cases f : (line (up s) r).forest.parent j with
        | none => rfl
        | some p =>
          have fp := (line (up s) r).forest.parent_left f
          have v : 0 < val (up s) r p := ((line (up s) r).parent_values f).1
          rw [ih.1 p (by omega)] at v
          have := (live (base s).positive).mp v
          omega
    refine ⟨vals,?_⟩
    intro j hj h
    exact last hj vals ⟨(line (up s) r).forest,rfl,fun l => ih.2 _ hj (by omega)⟩ h

theorem exact_height (h : c < s.values.length) :
    height (base (up s)).row c = c := by
  have eq : ∀ r, 0 < val (up s) r c ↔ r ≤ c := by
    intro r
    rw [(rows_up _ _).1 _ h]
    exact live (base s).positive
  exact Nat.le_antisymm ((eq _).mp
    (height_live _ ((base (up s)).positive _)))
    ((live_iff_le_height _ ((base (up s)).positive _) _).mp ((eq c).mpr (Nat.le_refl _)))

theorem exact_top (s : ZeroY.Expr) (c : Nat) :
    topValue (base (up s)).row c = val s 0 c := by
  by_cases lt : c < s.values.length
  · rw [topValue,exact_height lt]
    exact ((rows_up s c).1 _ lt).trans (top _ _)
  have pad : (up s).values.length ≤ c := by rw [length];omega
  rw [topValue_eq_of_no_parent _ ((base (up s)).positive _)
    (ofSequence_no_padding_parent _ pad)]
  change (up s).values[c]?.getD 1 = s.values[c]?.getD 1
  rw [List.getElem?_eq_none pad,List.getElem?_eq_none (by omega : s.values.length ≤ c)]

theorem pseudo (h : c < s.values.length) :
    (Pseudo.forest (mountain (base (up s)).row (base (up s)).positive)).parent c =
      linearForest.parent c := by
  let M := mountain (base (up s)).row (base (up s)).positive
  have hh : M.height c = c := exact_height h
  cases c with
  | zero => exact (Pseudo.parent_none_iff M _).mpr hh
  | succ i =>
    apply (Pseudo.parent_some_iff M (i+1) i).mpr
    have hi : M.height i = i := exact_height (by omega : i < s.values.length)
    refine ⟨by omega,⟨.direct ?_,Or.inr (by omega)⟩,fun q f => Nat.le_of_lt_succ f.1.lt⟩
    rw [hh,Nat.add_sub_cancel]
    exact (rows_up s i).2 _ h (Nat.lt_succ_self _)

theorem extract_up (s : ZeroY.Expr) : (base (up s)).extract = base s := by
  apply rootedRow_eq_of_row_eq
  apply Row.ext_values_parents (funext (exact_top s))
  funext i
  by_cases hi : i < s.values.length
  · exact restrictedParent_agreesBelow _ _ _ _ _ (fun _ l => pseudo l)
      (fun j _ => exact_top s j) hi
  · exact ((base (up s)).extract.row.parent_none_of_one (exact_top s i |>.trans
      (by change s.values[i]?.getD 1 = 1; rw [List.getElem?_eq_none (by omega : s.values.length ≤ i)]; rfl))).trans
        (ofSequence_no_padding_parent s.values (by omega)).symm

#print axioms extract_up
end OneY.Pascal
