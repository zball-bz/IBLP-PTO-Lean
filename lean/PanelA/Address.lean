import PanelA.Cursor

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable History IBLP.WF030
abbrev blockAt (k : ℕ) : Block := ⟨History.diagram (Nat.unpair k).1,(Nat.unpair k).2⟩
def blockId (k : Block) := Nat.pair (encode k.X) k.m
@[simp] theorem blockAt_id (k : Block) : blockAt (blockId k)=k := by simp [blockAt,blockId]
theorem X_rec : Primrec (fun k => (blockAt k).X) :=
  diagram_pr.comp (Primrec.fst.comp Primrec.unpair)
theorem m_rec : Primrec (fun k => (blockAt k).m) := Primrec.snd.comp Primrec.unpair
theorem ctrl_rec : Primrec (fun k => encode (blockAt k).C) :=
  Primrec.encode.comp (PR.active.comp X_rec)
theorem Q_rec : Primrec (fun k => encode (blockAt k).Q) :=
  Primrec.encode.comp (PR.expand_pr.comp X_rec m_rec)

theorem send_rec : Primrec₂ (fun k i => (blockAt k).atRaw i) :=
  Primrec₂.mk (PR.send_pr.comp ((X_rec.comp Primrec.fst).pair Primrec.snd)
    (Primrec.succ.comp (m_rec.comp Primrec.fst)))

theorem φ_rec : Primrec₂ (fun k i => (blockAt k).φ i) :=
  Primrec₂.mk (PR.pin_pr.comp (X_rec.comp Primrec.fst) (send_rec.comp Primrec.fst Primrec.snd))
theorem pad_rec : Primrec₂ (fun k i => encode ((blockAt k).pad i)) :=
  Primrec₂.mk (Primrec.encode.comp (PR.ins_pr.comp (X_rec.comp Primrec.fst)
    (send_rec.comp Primrec.fst Primrec.snd)))
theorem done_rec : Primrec₂ (fun k i => encode ((blockAt k).done i)) :=
  Primrec₂.mk (Primrec.encode.comp (PR.out_pr.comp (X_rec.comp Primrec.fst)
    (send_rec.comp Primrec.fst (Primrec.succ.comp Primrec.snd))))
theorem change_rec : Primrec₂ (fun k i => IBLP.shiftPt (blockAt k).X i) :=
  Primrec₂.mk (PR.shift_pr.comp (X_rec.comp Primrec.fst) Primrec.snd)

abbrev X (A : World) (k : A.N) := A.raw.left k
abbrev copies (A : World) (k : A.N) := A.raw.right k
abbrev ctrl := lift ctrl_rec.to_comp
abbrev P (A : World) (k : A.N) := pivot A (ctrl A k)
abbrev base (A : World) (k : A.N) := minPt A (ctrl A k)
abbrev Q := lift Q_rec.to_comp
abbrev φ := lift₂ φ_rec.to_comp
abbrev pad := lift₂ pad_rec.to_comp
abbrev done := lift₂ done_rec.to_comp
abbrev change := lift₂ change_rec.to_comp

theorem X_def : DefArrow X := fun _ _ => Term.left
theorem copies_def : DefArrow copies := fun _ _ => Term.right
theorem ctrl_def : DefArrow ctrl := lift_def _
theorem P_def : DefArrow P := fun _ _ h => pivot_def (ctrl_def h)
theorem base_def : DefArrow base := fun _ _ h => minPt_def (ctrl_def h)
theorem Q_def : DefArrow Q := lift_def _
theorem φ_def : DefBinary φ := lift₂_def _
theorem pad_def : DefBinary pad := lift₂_def _
theorem done_def : DefBinary done := lift₂_def _
theorem change_def : DefBinary change := lift₂_def _

@[simp] theorem ctrl_std (k : ℕ) : ctrl genuine k=encode (blockAt k).C := eval_lift _ _
@[simp] theorem P_std (k : ℕ) : P genuine k=(blockAt k).P := by
  rw [P,ctrl_std,pivot,eval_lift]; simp [Block.P]
@[simp] theorem base_std (k : ℕ) : base genuine k=(blockAt k).A := by
  rw [base,ctrl_std,minPt,eval_lift];simp [Block.A]
@[simp] theorem Q_std (k : ℕ) : Q genuine k=encode (blockAt k).Q := eval_lift _ _
@[simp] theorem φ_std (k i : ℕ) : φ genuine k i=(blockAt k).φ i := eval_lift₂ _ _ _
@[simp] theorem pad_std (k i : ℕ) :
    pad genuine k i=encode ((blockAt k).pad i) := eval_lift₂ _ _ _
@[simp] theorem done_std (k i : ℕ) :
    done genuine k i=encode ((blockAt k).done i) := eval_lift₂ _ _ _
@[simp] theorem change_std (k i : ℕ) :
    change genuine k i=IBLP.shiftPt (blockAt k).X i := eval_lift₂ _ _ _

#print axioms φ_std
#print axioms done_std

end
end GapStudy.ThreeSort.Local.Arith.Moves
