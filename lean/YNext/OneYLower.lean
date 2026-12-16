import YNext.Power
import YNext.TwoAnchors

/-! Unconditional lower bounds at all numbered 02 positions, and at
02 itself. The comparison uses genuine expansions on both sides. -/
namespace YNext.Tower
open IBLP IBLP.Shift IBLP.WF030
open OneY OneY.PairPTO OneY.PairPTO.Native
open OmegaY.PTO.Gap.Thin
variable {d : ℕ}

theorem initial (l : 0<d) (n : ℕ) :
    ∃ X, Path (op (op IBLP.B (d+1)) (d+2*n+6)) X ∧
      Reads d n (powerWord (d+1) n) X := by
  obtain ⟨X,f,g,p,s⟩ := Init.ready_at d n l (Nat.le_refl d)
  refine ⟨_,p.trans s.reach,s.valid.trans s.reach,power_shallow _ _,?_,
    Init.col X g d n,?_⟩
  · change Good (Tower.native (power (d+1) n)) d n (power (d+1) n).values.length
    rw [power_length]
    apply Good.raw
    intro j q
    have h := Nat.le_of_lt_succ q
    exact (Init.Ready.height (d:=d) le_rfl h).le.trans h
  change Full _ _ _ _ _ (power (d+1) n).values.length
  rw [power_length]
  exact s.full

theorem numbered (l : 0<d) : op IBLP.B (d+1)=Bands.X d := by
  obtain ⟨m,rfl⟩ : ∃m, d=m+1 := ⟨d-1,by omega⟩
  exact Weak.sparse _

theorem power_bound (l : 0<d) (n : ℕ) :
    rho (powerWord (d+1) n) ≤ Shift.R (op (Bands.X d) (d+2*n+6)) ∧
    Shift.R (op (Bands.X d) (d+2*n+6)) < Shift.R (Bands.X d) := by
  obtain ⟨X,p,h⟩ := initial l n
  rw [numbered l] at p
  have q := read_le h
  have a := sound030.ofPath (Bands.std d)
  have z := a.next (d+2*n+6)
  refine ⟨q.trans ?_,step_lt a ⟨?_,d+2*n+6,rfl⟩⟩
  · rcases pathCases p with e|e
    · exact (congrArg Shift.R e.symm).le
    exact (des_lt z e).le
  exact List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0<four.length)
    (Bands.anchor d).length_le)

theorem levels (d : ℕ) : seedRank (d+2) ≤ Shift.R (Bands.X d) := by
  rcases Nat.eq_zero_or_pos d with rfl|l
  · rw [Bands.X0];exact YNext.one.ge
  apply le_of_forall_lt
  intro α h
  obtain ⟨_,n,m⟩ := YCompare.source_step (s:=seedWord (d+2)) h
  have v : α≤rho (powerWord (d+1) n) := m
  obtain ⟨g,k⟩ := power_bound l n
  exact (v.trans g).trans_lt k

theorem all_widths (d n : ℕ) :
    roundRank (Nat.succ_pos d) n < Shift.R (Bands.X d) :=
  (roundRank_lt _ n).trans_le (levels _)

theorem strict_block (d : ℕ) : Shift.R (Bands.X d)<Shift.R IBLP.B := by
  rw [Bands.X]
  have s := sound030.ofPath Path.belowB
  have v := YCompare.fs_lt s (by decide) d
  rwa [fs,if_neg (by decide : (active IBLP.B).pivot≠0)] at v

theorem thin (d : ℕ) :
    Bare.pto (Bare.minus (d+1)) ≤ Shift.R (Bands.X d) ∧
    Bare.pto (Bare.plus (d+1)) ≤ Shift.R (Bands.X d) ∧
    rho (seedWord (d+2)) ≤ Shift.R (Bands.X d) ∧
    (seedWord (d+2)).val.values=[1,d+3] ∧
    Shift.R (Bands.X d)<Shift.R IBLP.B := by
  obtain ⟨a,b⟩ := Bare.integer_points (Nat.succ_pos d)
  exact ⟨a.trans_le (levels d),b.trans_le (levels d),levels d,rfl,strict_block d⟩

theorem alphabet : OneY.PairPTO.alpha ≤ Shift.R IBLP.B := by
  apply (alpha_lub 2).2
  rintro _ ⟨d,rfl⟩
  exact (levels d).trans (strict_block d).le

#print axioms initial
#print axioms power_bound
#print axioms levels
#print axioms all_widths
#print axioms thin
#print axioms alphabet
end YNext.Tower
