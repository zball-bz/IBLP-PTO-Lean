import TR.Pairs
import IBLPShift.StarShortest

/-! Minimal cost over arbitrary operation indices, with the first index
at Limit included in the count. -/
namespace IBLP.Shift.TR
open WF030
variable {X Y : Diagram}

theorem proper_test (p : X <+: Y) (d : X.length<Y.length) : Star.initialTest X Y=true := by
  simp only [Star.initialTest,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨d,List.prefix_iff_eq_take.mp p⟩

theorem no_growth (X : Diagram) : (op X 1).length ≤ X.length := by
  rw [op]
  split
  · rw [List.length_dropLast];omega
  · rw [if_pos rfl,List.length_take];omega

theorem run_length (X : Diagram) (k : ℕ) :
    (run op X (List.replicate k 1)).length≤X.length := by
  induction k generalizing X with
  | zero => exact le_rfl
  | succ k ih =>
    rw [run,List.replicate_succ,List.foldl_cons]
    exact (ih (op X 1)).trans (no_growth X)

theorem ones_cert (k : ℕ) (e : run op X (List.replicate k 1) = Y)
    (pos : Y≠[]) (len : X.length=Y.length) (pre : X.dropLast <+: Y) :
    Star.certificate Y X (List.replicate k 1)=true := by
  induction k generalizing X with
  | zero => exact decide_eq_true e
  | succ k ih =>
    have lt : 0<Y.length := List.length_pos_iff.mpr pos
    have nx : X≠[] := List.length_pos_iff.mp (by omega)
    rw [List.replicate_succ] at *
    change run op (op X 1) (List.replicate k 1) = Y at e
    have r := run_length (op X 1) k
    rw [e] at r
    have len' : (op X 1).length=Y.length := by have := no_growth X;omega
    have keep : (op X 1).dropLast=X.dropLast := by
      rw [List.dropLast_eq_take,←show X.dropLast.length=(op X 1).length-1 by
        rw [List.length_dropLast];omega]
      exact (List.prefix_iff_eq_take.mp (opLength X 1)).symm
    rw [Star.certificate,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true]
    exact ⟨⟨decide_eq_true nx, .inr (proper_test (X:=X.dropLast) pre (by rw [List.length_dropLast];omega))⟩,
      ih e len' (by rw [keep];exact pre)⟩

theorem zeros_cert (k : ℕ) (u : List ℕ) (pos : zeros X k ≠ [])
    (rest : Star.certificate Y (zeros X k) u = true) :
    Star.certificate Y X (List.replicate k 0 ++ u) = true := by
  induction k generalizing X with
  | zero => exact rest
  | succ k ih =>
    change run op X (List.replicate (k+1) 0) ≠ [] at pos
    rw [List.replicate_succ] at pos
    have nz : X≠[] := by
      rintro rfl
      apply pos
      have t : ∀ w, run op [] w=[] := by
        intro w
        induction w with
        | nil => rfl
        | cons j w ih =>
          change run op (op [] j) w = _
          have e : op [] j=[] := by rw [op,if_pos (.inr rfl)];rfl
          rw [e];exact ih
      exact t _
    unfold zeros at rest
    rw [List.replicate_succ] at rest
    rw [List.replicate_succ,List.cons_append,Star.certificate,Bool.and_eq_true,Bool.and_eq_true,
      Bool.or_eq_true]
    exact ⟨⟨decide_eq_true nz,.inl (by decide)⟩,ih (X:=op X 0) pos rest⟩

theorem word_cert (n : ℕ) : Star.certificate (gate n) IBLP.D (word n) = true := by
  rw [word,Star.certificate,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨⟨by decide,.inr ?_⟩,?_⟩
  · change Star.initialTest (seed n) (gate n) = true
    exact proper_test (List.prefix_append _ _) (by simp [gate])
  change Star.certificate (gate n) (seed (n+1)) _ = true
  apply zeros_cert
  · rw [first_step];simp
  apply ones_cert
  · have h := address n
    rw [word,run,List.foldl_cons,List.foldl_append] at h
    exact h
  · simp [gate]
  · rw [first_step];simp [gate]
  · rw [first_step,List.dropLast_concat];exact List.prefix_append _ _

theorem word_len (n : ℕ) : (word n).length=n+8 := by simp [word]

theorem min_D (n : ℕ) (w : List ℕ) (e : run op IBLP.D w=gate n) : n+8 ≤ w.length := by
  rw [←word_len];exact (Star.shortest (.here _) (word_cert n)).2 _ e

#print axioms min_D
end IBLP.Shift.TR
