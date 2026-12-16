import TR.Crossing

/-! Location as a *physical prefix*, conditional only on rank bounds.
For the KP interval there are at most two possible six-row prefixes.
For the clock hierarchy the number of possible prefixes is j+1. -/
namespace IBLP.Shift.TR
open WF030

variable {X Y T : Diagram} {n j : ℕ}

theorem order_path (p : Path IBLP.D X) (q : Path IBLP.D Y) (h : R Y≤R X) : Path X Y := by
  rcases sound030.comparable p q with d|d
  · exact d
  rcases pathCases d with rfl|h'
  · exact .here _
  exact ((des_lt (sound030.ofPath q) h').not_ge h).elim

theorem same_rank (p : Path IBLP.D X) (q : Path IBLP.D Y) (h : R X=R Y) : X=Y := by
  rcases pathCases (order_path p q h.ge) with a|a
  · exact a
  exact ((des_lt (sound030.ofPath p) a).ne h.symm).elim

theorem force_prefix (p : Path IBLP.D T) (d : Path X Y) (q : T <+: X)
    (h : R T≤R Y) : T <+: Y := by
  rcases barrier d q with b|b
  · exact b
  rcases pathCases b with w|w
  · rw [w]
  exact ((des_lt (sound030.ofPath p) w).not_ge h).elim

theorem first_interval (p : Path IBLP.D X) (t : Path IBLP.D T)
    (l : R (op X 1)≤R T) (h : R T<R X) : op X 1 <+: T := by
  have f := sound030.ofPath p
  have u := p.next 1 (f.always 1)
  rcases unroll (order_path p t h.le) with eq|⟨_,i,a⟩
  · exact (h.ne (congrArg R eq.symm)).elim
  rcases Nat.lt_or_ge i 1 with small|big
  · exact force_prefix u ((Path.ofPrefix (f.nested small.le)).trans a)
      (List.prefix_refl _) l
  exact force_prefix u a (f.nested big) l

theorem exact_interval (p : Path IBLP.D X) (t : Path IBLP.D T)
    (e : (op X 1).length=X.length) (ne : X≠[]) :
    (op X 1 <+: T) ↔ R (op X 1)≤R T ∧ R T<R X := by
  refine ⟨fun a => ⟨Star.down t (Path.ofPrefix a),?_⟩,fun w => first_interval p t w.1 w.2⟩
  by_contra! g
  have b := step_lt (sound030.ofPath p) (Y:=op X 1) ⟨ne,1,rfl⟩
  have u := p.next 1 ((sound030.ofPath p).always 1)
  have v := force_prefix u (order_path t p g) a b.le
  exact b.ne (congrArg R (v.eq_of_length e))

theorem kp_partition (p : Path IBLP.D T) (l : R U≤R T)
    (h : R T<R (seed 0)) :
    (U <+: T ∧ R T<R (op IBLP.D 1)) ∨
    (op IBLP.D 1 <+: T ∧ R (op IBLP.D 1)≤R T) := by
  have w : Path IBLP.D (op IBLP.D 1) := below_run (.here _) [1]
  rcases lt_or_ge (R T) (R (op IBLP.D 1)) with g|g
  · left
    refine ⟨?_,g⟩
    rw [←U_steps] at l ⊢
    exact first_interval w p l g
  right
  exact ⟨force_prefix w (order_path (seed_path _) p h.le)
    (by rw [show op IBLP.D 1=(seed 0).dropLast by cbv];exact List.dropLast_prefix _) g,g⟩

theorem kp_short (p : Path IBLP.D T) (l : R U<R T)
    (h : R T<R (seed 0)) (k : T.length≤6) : T=op IBLP.D 1 := by
  rcases kp_partition p l.le h with a|a
  · have v := a.1.eq_of_length_le (by exact k)
    exact (l.ne (congrArg R v)).elim
  exact (a.1.eq_of_length_le (by rw [Cross.D1];exact k)).symm

theorem zero_prefix (n : ℕ) : Z n 0 <+: seed (n+1) := by
  obtain ⟨t,h⟩ := stair_start (n+1)
  rw [Z0,seed_len,seed_eq,seed_eq,layers_next (n+1),h]
  exact ⟨t,by simp⟩

theorem fixed_prefix (n : ℕ) (t : Path IBLP.D T) (h : R T<R (seed (n+1)))
    (l : R (Z n j)≤R T) : ∃ k≤j, Z n k <+: T := by
  induction j with
  | zero =>
    exact ⟨0,le_rfl,force_prefix (Z_path _ _) (order_path (seed_path _) t h.le)
      (zero_prefix _) l⟩
  | succ j ih =>
    rcases lt_or_ge (R T) (R (Z n j)) with u|u
    · rw [Z_next] at l
      exact ⟨j+1,le_rfl,by rw [Z_next];exact first_interval (Z_path n j) t l u⟩
    obtain ⟨k,w,q⟩ := ih u
    exact ⟨k,Nat.le_succ_of_le w,q⟩

theorem Z_strict {i j : ℕ} (n : ℕ) (v : i<j) (h : j≤5) : R (Z n j)<R (Z n i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp v with a|rfl
    · exact (Z_desc n j (by omega)).trans (ih a (by omega))
    exact Z_desc _ _ (by omega)

theorem unique_prefix (n : ℕ) (t : Path IBLP.D T) (h : R T<R (seed (n+1)))
    (l : R (Z n j)≤R T) (k : j≤5) : ∃! i, i≤j ∧ Z n i <+: T := by
  obtain ⟨i,hi,p⟩ := fixed_prefix n t h l
  refine ⟨i,⟨hi,p⟩,?_⟩
  rintro z ⟨hz,b⟩
  have eq : Z n z=Z n i := by
    rw [List.prefix_iff_eq_take.mp b,List.prefix_iff_eq_take.mp p,
      Z_size _ _ (hz.trans k),Z_size _ _ (hi.trans k)]
  rcases lt_trichotomy z i with u|u|u
  · exact ((Z_strict n u (hi.trans k)).ne (congrArg R eq.symm)).elim
  · exact u
  exact ((Z_strict n u (hz.trans k)).ne (congrArg R eq)).elim

theorem typed_cut (n : ℕ) (α : Ordinal.{0}) (v : j≤5)
    (l : R (Z n j)≤α) (h : α<R (seed (n+1))) :
    ∃! T, Path IBLP.D T ∧ R T=α ∧ (∃! i, i≤j ∧ Z n i <+: T) := by
  obtain ⟨T,t,_,w⟩ := strict_path (seed_path _) h
  refine ⟨T,⟨t,w,unique_prefix n t (w.symm ▸ h) (w.symm ▸ l) v⟩,?_⟩
  exact fun X g => same_rank g.1 t (g.2.1.trans w.symm)

#print axioms kp_partition
#print axioms kp_short
#print axioms typed_cut
end IBLP.Shift.TR
