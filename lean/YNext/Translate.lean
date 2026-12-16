import YNext.AllPages

/-! Preserve the exact previously calibrated low segment through ε₀.
At the endpoint use the actual first two rows, before it use the
single-parent scan, after it use the full multi-level translation. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

open YCompare.Flat (root pair draw root_rank pair_path)

def translate (s : GeneratedExpr) : Diagram :=
  if s.val.values=root.val.values then pair else
  match leTest s root with
  | .isTrue _ => draw s.val
  | .isFalse _ => forward s

theorem pair_eq : translate root=pair := if_pos rfl

theorem draw_eq (q : rho s<rho root) : translate s=draw s.val := by
  rw [translate,if_neg (fun e => q.ne (congrArg rho (values_ext e)))]
  split <;> rename_i h _
  · rfl
  exact (h q.le).elim

theorem above_eq (q : rho root<rho s) : translate s=forward s := by
  rw [translate,if_neg (fun e => q.ne (congrArg rho (values_ext e).symm))]
  split <;> rename_i h _
  · exact (q.not_ge h).elim
  rfl

theorem translate_valid (s : GeneratedExpr) : Path D (translate s) := by
  rcases lt_trichotomy (rho s) (rho root) with q|q|q
  · rw [draw_eq q];exact (YCompare.Flat.source_ok ⟨s,lex_lt.mp q⟩).2
  · rw [rho_inj q,pair_eq];exact pair_path
  rw [above_eq q];exact forward_valid _

theorem translate_low (q : rho s≤rho root) : Shift.R (translate s)=rho s := by
  rcases q.eq_or_lt with e|e
  · rw [rho_inj e,pair_eq,root_rank]
  rw [draw_eq e];exact (YCompare.Flat.source_rank ⟨s,lex_lt.mp e⟩).symm

theorem translate_cost (s : GeneratedExpr) : rho s≤Shift.R (translate s) := by
  rcases le_or_gt (rho s) (rho root) with q|q
  · exact (translate_low q).ge
  rw [above_eq q];exact forward_cost _

theorem strict (e : rho s<rho t) : Shift.R (translate s)<Shift.R (translate t) := by
  rcases le_or_gt (rho s) (rho root) with q|q
  · rw [translate_low q];exact e.trans_le (translate_cost t)
  rw [above_eq q,above_eq (q.trans e)];exact forward_strict e

theorem translate_iff : Shift.R (translate s)<Shift.R (translate t) ↔ rho s<rho t := by
  refine ⟨fun h => ?_,strict⟩
  rcases lt_trichotomy (rho s) (rho t) with a|a|a
  · exact a
  · exact (h.ne (by rw [rho_inj a])).elim
  exact (h.not_ge (strict a).le).elim

theorem root_small : rho root<seedRank 2 := by
  rw [YCompare.Flat.root_actual]
  exact (power_source 0 _).mp ⟨2,le_rfl⟩

theorem below_seed (d : ℕ) : rho root<rho (seedWord (d+2)) :=
  root_small.trans_le (seedRank_strict.monotone (by omega))

theorem translate_seed (d : ℕ) : translate (seedWord (d+2))=Bands.X d := by
  rw [above_eq (below_seed d),forward_seed]

theorem translate_lt (s : GeneratedExpr) : Shift.R (translate s)<Shift.R IBLP.B := by
  obtain ⟨d,v⟩ := (alpha_cofinal 2 _).mp (rho_lt_alpha s)
  have g := strict (t:=seedWord (d+2)) v
  rw [translate_seed] at g
  exact g.trans (Tower.strict_block d)

def encode (s : GeneratedExpr) : Beneath IBLP.B :=
  ⟨translate s,(fromD (translate_valid s)).1,
    (raw_lt (translate_valid s) Path.belowB).mp (translate_lt s)⟩

theorem map_iff : priorTo IBLP.B (encode s) (encode t) ↔ GeneratedLt s t :=
  ((raw_lt (translate_valid s) (translate_valid t)).symm.trans translate_iff).trans lex_lt

def embedding : GeneratedLt ↪r priorTo IBLP.B where
  toFun := encode
  inj' := by
    intro x y e
    have a : translate x=translate y := congrArg Subtype.val e
    apply rho_inj
    exact le_antisymm
      (le_of_not_gt (fun l => (strict l).ne (congrArg Shift.R a.symm)))
      (le_of_not_gt (fun l => (strict l).ne (congrArg Shift.R a)))
  map_rel_iff' := map_iff

#print axioms embedding
#print axioms translate_seed
#print axioms translate_low
end YNext.Book
