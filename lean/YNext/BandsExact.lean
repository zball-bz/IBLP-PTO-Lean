import YNext.LimitedRead

/-! Exact positive integer cuts of the original 02 diagram.
The 01 endpoint is the d=0 case. No bounded-prefix hypothesis
or comparison with a proposed notation is assumed. -/
namespace YNext
open IBLP IBLP.WF030 IBLP.Shift OneY.PairPTO
open OmegaY.PTO.Gap.Thin

theorem band_child (d h : ℕ) :
    Shift.R (op (Bands.X d) (h+2))<seedRank (d+2) := by
  have p := sound030.ofPath (Bands.std d)
  refine Inside.upper (n:=d+1) (p.next (h+2)) (Nat.succ_pos _) ?_
  exact fun _ T => Inside.Language.child_good T d h (Nat.lt_succ_self _)

theorem band_exact (d : ℕ) : Shift.R (Bands.X d)=seedRank (d+2) := by
  refine le_antisymm ?_ (Tower.levels d)
  have a : 0<(active (Bands.X d)).pivot := Inside.Tables.positive d
  rw [expand_lim (sound030.ofPath (Bands.std d)) a]
  exact Ordinal.iSup_le_iff.mpr fun h => (band_child d h).le

theorem integer (d : ℕ) :
    Shift.R (Bands.X d)=Bare.pto (Bare.minus (d+1)) ∧
    Shift.R (Bands.X d)=Bare.pto (Bare.plus (d+1)) ∧
    Shift.R (Bands.X d)=rho (seedWord (d+2)) ∧
    (seedWord (d+2)).val.values=[1,d+3] := by
  have e := band_exact d
  obtain ⟨a,b⟩ := Bare.integer_points (Nat.succ_pos d)
  exact ⟨e.trans a.symm,e.trans b.symm,e,rfl⟩

theorem second : Shift.R (fromLimit 0 [2,2])=rho (seedWord 3) ∧
    (seedWord 3).val.values=[1,4] := by
  rw [Weak.Window.concrete.1]
  exact ⟨band_exact 1,rfl⟩

theorem address_integer (d : ℕ) :
    Shift.R (fromLimit 0 [2,d+2])=rho (seedWord (d+3)) ∧
    (seedWord (d+3)).val.values=[1,d+4] := by
  change Shift.R (op (fromLimit 0 [2]) (d+2))=_ ∧ _
  rw [from02,Tower.numbered (d:=d+1) (Nat.succ_pos d)]
  exact ⟨band_exact (d+1),rfl⟩

#print axioms band_child
#print axioms band_exact
#print axioms integer
#print axioms second
#print axioms address_integer
end YNext
