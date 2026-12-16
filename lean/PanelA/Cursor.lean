import PanelA.Editor

namespace GapStudy.History.PR
open IBLP IBLP.WF030
variable {U : Type} [Primcodable U]

def initialFrame (X : Diagram) : Snapshot :=
  (X.dropLast,List.replicate (X.length-1) [],[])

def snapshot (X : Diagram) : ℕ → Snapshot
  | 0 => initialFrame X
  | i+1 => note (snapshot X i) (bareRow X (X.length+i))

theorem snapshot_ok (X : Diagram) (i : ℕ) : recover (snapshot X i)=cursor X i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [snapshot,note_ok,ih,cursor]

theorem snapshot_pr : Primrec₂ snapshot := by
  have h : Primrec initialFrame :=
    init.pair ((replicate.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
      (Primrec.const [])).pair (Primrec.const []))
  have t : Primrec₂ (fun (X : Diagram) (p : ℕ × Snapshot) =>
      note p.2 (bareRow X (X.length+p.1))) :=
    Primrec₂.mk (note_pr.comp (Primrec.snd.comp Primrec.snd)
      (bare_pr.comp Primrec.fst (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd))))
  apply (Primrec.nat_rec h t).of_eq
  intro X i
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun s => note s (bareRow X (X.length+i))) ih

def atStage (X : Diagram) (v : ℕ) := snapshot X (v-X.length)
theorem atStage_pr : Primrec₂ atStage :=
  Primrec₂.mk (snapshot_pr.comp Primrec.fst
    (Primrec.nat_sub.comp Primrec.snd (Primrec.list_length.comp Primrec.fst)))

theorem atStage_ok (X : Diagram) (v : ℕ) : recover (atStage X v)=stage X v :=
  snapshot_ok _ _

theorem out_pr : Primrec₂ (fun X v => (stage X v).out) :=
  (Primrec₂.mk (f:=fun X v => (atStage X v).1) (Primrec.fst.comp (show
    Primrec (fun p : Diagram × ℕ => atStage p.1 p.2) from atStage_pr))).of_eq
      fun X v => congrArg Editor.out (atStage_ok X v)

theorem pin_pr : Primrec₂ pin := by
  have q : Primrec (fun z : Diagram × ℕ => atStage z.1 z.2) := atStage_pr
  apply (Primrec₂.mk (f:=fun X v => lookup (atStage X v).2.2 v)
    (lookup_pr.comp (Primrec.snd.comp (Primrec.snd.comp q)) Primrec.snd)).of_eq
  exact fun X v => congrArg (fun a : Editor => a.addr v) (atStage_ok X v)

theorem shifted_pr : Primrec₂ shifted := by
  have a : Primrec (fun z : Diagram × ℕ => bareRow z.1 z.2) := bare_pr
  have r : Primrec₂ (fun (z : Diagram × ℕ) x => pin z.1 x) :=
    Primrec₂.mk (pin_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec₂.mk (mk (period.comp a) (Primrec.list_map (pts.comp a) r)
    (Primrec.list_map (marks.comp a) r))

theorem enhanced_pr : Primrec₂ enhanced := by
  have q : Primrec (fun z : Diagram × ℕ => atStage z.1 z.2) := atStage_pr
  have b : Primrec (fun z : Diagram × ℕ => (stage z.1 z.2).book) :=
    (Primrec.fst.comp (Primrec.snd.comp q)).of_eq fun z => congrArg Editor.book (atStage_ok z.1 z.2)
  exact Primrec₂.mk (complete_pr (out_pr.comp Primrec.fst Primrec.snd)
    b (shifted_pr.comp Primrec.fst Primrec.snd))

theorem ins_pr : Primrec₂ ins :=
  Primrec₂.mk (gap_pr (out_pr.comp Primrec.fst Primrec.snd) (enhanced_pr.comp Primrec.fst Primrec.snd))

theorem inner_pr : Primrec₂ (fun (u : Diagram × ℕ) (v : ℕ) => inner u.1 u.2 v) :=
  Primrec₂.mk (Primrec.list_reverse.comp (inside_pr.comp Primrec.snd
    ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))))

#print axioms pin_pr
#print axioms ins_pr
#print axioms inner_pr

end GapStudy.History.PR
