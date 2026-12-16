import TR.Shortest

namespace IBLP.Shift.TR
open WF030

theorem long_entry (n : ℕ) : op I0 3 <+: op I0 (n+3) := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    exact ih.trans (by rw [ready0.opExpand,ready0.opExpand]; exact grows0 _)

theorem not_D (n : ℕ) : IBLP.D ≠ op I0 (n+3) := by
  intro e
  have l := (long_entry n).length_le
  rw [←e] at l
  exact (by decide : ¬(op I0 3).length ≤ IBLP.D.length) l

theorem six_prefix (n : ℕ) : layers 1 <+: gate n := by
  have p : ∀ k, layers 1 <+: layers (k+1) := by
    intro k
    induction k with
    | zero => exact List.prefix_refl _
    | succ k ih => rw [layers_next (k+1)];exact ih.trans (List.prefix_append _ _)
  rw [gate,seed_eq]
  exact (p n).trans (List.prefix_append _ _)

theorem incompatible (n : ℕ) : ¬(IBLP.D <+: gate n) ∧ ¬(I0 <+: gate n) := by
  have p := six_prefix n
  constructor
  · intro q
    have u := lineInitial q (i:=6) (by decide) (by decide)
    have v := lineInitial p (i:=6) (by decide) (by decide)
    exact (by decide : line IBLP.D 6 ≠ line (layers 1) 6) (u.symm.trans v)
  · intro q
    have u := lineInitial q (i:=4) (by decide) (by decide)
    have v := lineInitial p (i:=4) (by decide) (by decide)
    exact (by decide : line I0 4 ≠ line (layers 1) 4) (u.symm.trans v)

theorem min_I0 (n : ℕ) (w : List ℕ) (e : run op I0 w=gate n) : n+10 ≤ w.length := by
  cases w with
  | nil =>
    have v : I0=gate n := e
    exact ((incompatible n).2 (v ▸ List.prefix_refl _)).elim
  | cons i w =>
    have small : ∀ X : Diagram, X <+: layers 1 → X.length<6 → run op X w=gate n → False := by
      intro X p l h
      have u := p.trans (six_prefix n)
      have s := (gate_path n).trans (Path.ofPrefix u)
      have g : 6≤(gate n).length := (show 6≤(layers 1).length by decide).trans (six_prefix n).length_le
      have b := proper_lt (sound030.ofPath (gate_path n)) u (fun eq => by rw [eq] at l;omega)
      exact b.not_ge (Star.down s ((sound030.ofPath s).paths.mp ⟨_,h⟩))
    change run op (op I0 i) w=gate n at e
    match i with
    | 0 => exact (small base (List.prefix_iff_eq_take.mpr rfl) (by decide) e).elim
    | 1 =>
      rw [show op I0 1=four by decide] at e
      exact (small four (List.prefix_iff_eq_take.mpr rfl) (by decide) e).elim
    | 2 =>
      rw [I02] at e
      exact (small IBLP.B (List.prefix_iff_eq_take.mpr rfl) (by decide) e).elim
    | i+3 =>
      cases w with
      | nil =>
        have u : op I0 (i+3)=gate n := e
        exact ((incompatible n).1 (u ▸ aboveD i)).elim
      | cons j w =>
        rcases Star.peel w (keepPrefix (aboveD i) (not_D i) j) e with pre|⟨l,t,h⟩
        · exact ((incompatible n).1 pre).elim
        have b := min_D n _ h
        simp only [List.length_cons];omega

def fromRoot (n : ℕ) := 3::0::word n

theorem from_entry (n : ℕ) : fromLimit 0 (fromRoot n)=gate n := by
  rw [fromLimit,fromRoot,run,entry0,List.foldl_cons,List.foldl_cons,I030]
  exact address _

theorem min_word (n i : ℕ) (w : List ℕ) (e : fromLimit i w=gate n) : n+11≤1+w.length := by
  have sub : I0 <+: entry (i+2) := by rw [←entry0];exact entry_prefix (by omega)
  rcases Star.peel w sub e with pre|⟨l,t,h⟩
  · exact ((incompatible n).2 pre).elim
  have := min_I0 n l h
  omega

theorem optimal (n : ℕ) :
    fromLimit 0 (fromRoot n)=gate n ∧ 1+(fromRoot n).length=n+11 ∧
      ∀ i w, fromLimit i w=gate n → n+11≤1+w.length := by
  exact ⟨from_entry _,by rw [fromRoot,List.length_cons,List.length_cons,word_len];omega,min_word n⟩

#print axioms optimal
end IBLP.Shift.TR
