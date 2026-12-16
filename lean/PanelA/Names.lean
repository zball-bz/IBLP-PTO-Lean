import PanelA.Sequence

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! A board is a pair of a diagram code and a pair (tip,table).
An entry of table is a pair (on,(slot,(start,(hot,rho)))).
The actual positions and the relay graphs are kept separate. -/
open Encodable

abbrev raw (A : World) (s : A.N) := A.raw.left s
abbrev tip (A : World) (s : A.N) := A.raw.left (A.raw.right s)
abbrev table (A : World) (s : A.N) := A.raw.right (A.raw.right s)
abbrev item (A : World) (s i : A.N) := nth A (table A s) i
abbrev node (A : World) (s i : A.N) := A.raw.right (item A s i)
abbrev slot (A : World) (s i : A.N) := A.raw.left (node A s i)
abbrev flags (A : World) (s i : A.N) := A.raw.right (node A s i)
abbrev rho (A : World) (s i : A.N) := A.raw.right (A.raw.right (flags A s i))
abbrev on (A : World) (s i : A.N) := A.raw.left (item A s i)≠0
abbrev start (A : World) (s i : A.N) := A.raw.left (flags A s i)≠0
abbrev hot (A : World) (s i : A.N) := A.raw.left (A.raw.right (flags A s i))≠0

abbrev rowCode (X i : ℕ) := encode (IBLP.line (History.diagram X) i)
abbrev readLine (u : ℕ) := (decode (α:=IBLP.Line) u).getD default
theorem readLine_pr : Primrec readLine := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
@[simp] theorem read_code (r : IBLP.Line) : readLine (encode r)=r := by simp [readLine]

theorem row_pr : Primrec₂ rowCode := Primrec₂.mk (Primrec.encode.comp
  (History.PR.line.comp (History.diagram_pr.comp Primrec.fst) Primrec.snd))

abbrev row := lift₂ row_pr.to_comp
abbrev pivot := lift (History.PR.pivot.comp readLine_pr).to_comp
abbrev center := lift (History.PR.center.comp readLine_pr).to_comp
abbrev father := lift (History.PR.father.comp readLine_pr).to_comp
abbrev minPt := lift (History.PR.minPt.comp readLine_pr).to_comp
abbrev count := lift (History.PR.count.comp readLine_pr).to_comp
abbrev period := lift (History.PR.period.comp readLine_pr).to_comp
abbrev pts := lift (Primrec.encode.comp (History.PR.pts.comp readLine_pr)).to_comp
abbrev marks := lift (Primrec.encode.comp (History.PR.marks.comp readLine_pr)).to_comp

abbrev p (A : World) (s i : A.N) := pivot A (row A (raw A s) i)
abbrev q (A : World) (s i : A.N) := father A (row A (raw A s) i)
abbrev e (A : World) (s i : A.N) := center A (row A (raw A s) i)

theorem raw_def : DefArrow raw := fun _ _ => Term.left
theorem tip_def : DefArrow tip := fun _ _ t => t.right.left
theorem table_def : DefArrow table := fun _ _ t => t.right.right
theorem node_def : DefBinary node := fun _ _ _ t k => (nth_def (table_def t) k).right
theorem slot_def : DefBinary slot := fun _ _ _ t k => (node_def t k).left
theorem rho_def : DefBinary rho := fun _ _ _ t k => (node_def t k).right.right.right
theorem on_def : DefRelation on := fun _ _ _ t k =>
  (nth_def (table_def t) k).left.not_eq zero_def
theorem start_def : DefRelation start := fun _ _ _ t k =>
  (node_def t k).right.left.not_eq zero_def
theorem hot_def : DefRelation hot := fun _ _ _ t k =>
  (node_def t k).right.right.left.not_eq zero_def

theorem row_def : DefBinary row := lift₂_def _
theorem pivot_def : DefArrow pivot := lift_def _
theorem center_def : DefArrow center := lift_def _
theorem father_def : DefArrow father := lift_def _
theorem minPt_def : DefArrow minPt := lift_def _
theorem count_def : DefArrow count := lift_def _
theorem period_def : DefArrow period := lift_def _
theorem pts_def : DefArrow pts := lift_def _
theorem marks_def : DefArrow marks := lift_def _
theorem p_def : DefBinary p := fun _ _ _ t i => pivot_def (row_def (raw_def t) i)
theorem q_def : DefBinary q := fun _ _ _ t i => father_def (row_def (raw_def t) i)
theorem e_def : DefBinary e := fun _ _ _ t i => center_def (row_def (raw_def t) i)

@[simp] theorem row_std (x i : ℕ) : row genuine x i=rowCode x i := eval_lift₂ _ _ _
@[simp] theorem p_std (s i : ℕ) :
    p genuine s i=(IBLP.line (History.diagram (raw genuine s)) i).pivot := by
  rw [p,row_std,rowCode,pivot,eval_lift];simp
@[simp] theorem q_std (s i : ℕ) :
    q genuine s i=(IBLP.line (History.diagram (raw genuine s)) i).father := by
  rw [q,row_std,rowCode,father,eval_lift];simp
@[simp] theorem e_std (s i : ℕ) :
    e genuine s i=(IBLP.line (History.diagram (raw genuine s)) i).center := by
  rw [e,row_std,rowCode,center,eval_lift];simp

#print axioms p_def
#print axioms e_std

end
end GapStudy.ThreeSort.Local.Arith.Moves
