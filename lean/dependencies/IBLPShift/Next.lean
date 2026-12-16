import IBLPShift.Eight

/-! Actual addresses for the first epsilon point above each F d. -/
namespace IBLP.Shift
open WF030 OneY.PairPTO Ordinal

theorem eight_step (d : ℕ) :
    run op (F (d+1)) (List.replicate 8 1)=after (F d) := by
  have e : leaf d = ⟨2,[2,3,4,(F d).length+1],[]⟩ := by
    rw [F_len,show 4+d+1=5+d by omega];rfl
  have h := sound030.ofPath (F_path (d+1))
  rw [F_succ,e] at h ⊢
  exact eight (leaf_prior d) h

theorem next_path_F (d : ℕ) : Path IBLP.D (after (F d)) := by
  rw [←eight_step];exact below_run (F_path _) _

theorem F_ne (d : ℕ) : F d≠[] :=
  List.ne_nil_of_length_pos (by rw [F_len];omega)

theorem epsilon_F (d : ℕ) :
    R (run op (F (d+1)) (List.replicate 8 1)) = epsilonAbove (R (F d)) := by
  rw [eight_step,after_eq (F_ne d) (next_path_F d)]

theorem between (d : ℕ) : R (F d)<R (after (F d)) ∧ R (after (F d)) < R (F (d+1)) := by
  refine ⟨by rw [after_eq (F_ne d) (next_path_F d)]; exact epsilonAbove_lt _,?_⟩
  have ne : after (F d) ≠ F (d+1) := by
    rw [F_succ,after]
    simp [leaf]
  have q : Path (F (d+1)) (after (F d)) := by
    rw [←eight_step]
    exact (sound030.ofPath (F_path (d+1))).paths.mp ⟨_,rfl⟩
  have s := sound030.ofPath (F_path (d+1))
  exact des_lt s ((pathCases q).resolve_left (Ne.symm ne))

#print axioms epsilon_F
#print axioms between
end IBLP.Shift
