import IBLPHistory.Trace

/-! Primitive recursion through one full uncompleted copy and the frozen
star-record completion. For every input we use the original operations. -/
namespace GapStudy.History.PR
open IBLP IBLP.WF030
variable {A : Type} [Primcodable A]
  {d : A → Diagram} {c r : A → Line} {b : A → ℕ} {o : A → IBLP.Book}

theorem survives_pr (p : Primrec d) (q : Primrec c) (u : Primrec r) (v : Primrec b) :
    Primrec (fun x => survives (d x) (c x) (r x) (b x)) := by
  have fr : Primrec₂ (fun x n => decide (n < (c x).pivot)) :=
    Primrec₂.mk (Primrec.nat_lt.comp Primrec.snd ((pivot.comp q).comp Primrec.fst)).decide
  have y := find (trace_pr p u v) fr
  have t := Primrec.list_length.comp p
  have z := (Primrec.nat_le.comp (ap q t (afterPaired.comp u v)) (minPt.comp q)).decide
  let g := fun (x : A) (i : ℕ) => decide (i < (c x).minPt) ||
    (decide ((c x).ap (d x).length ((r x).afterPaired (b x)) ≤ (c x).minPt) &&
      (c x).marks.contains ((c x).ap (d x).length i))
  have s : Primrec₂ g := Primrec₂.mk (Primrec.or.comp
    (Primrec.nat_lt.comp Primrec.snd ((minPt.comp q).comp Primrec.fst)).decide
    (Primrec.and.comp (z.comp Primrec.fst) (mem _ _ ((marks.comp q).comp Primrec.fst)
      (ap (q.comp Primrec.fst) (t.comp Primrec.fst) Primrec.snd))))
  apply (Primrec.option_casesOn y (Primrec.const true) s).of_eq
  intro x
  unfold survives
  cases (IBLP.trace (d x) (r x) (b x)).find? (fun i => decide (i < (c x).pivot)) <;> rfl

theorem transfer_pr (p : Primrec d) (q : Primrec c) (u : Primrec r) :
    Primrec (fun x => transfer (d x) (c x) (r x)) := by
  have cast : Primrec₂ (fun x => (c x).ap (d x).length) :=
    Primrec₂.mk (ap (q.comp Primrec.fst) ((Primrec.list_length.comp p).comp Primrec.fst)
      Primrec.snd)
  have keep : Primrec₂ (fun x => survives (d x) (c x) (r x)) :=
    Primrec₂.mk (survives_pr (p.comp Primrec.fst) (q.comp Primrec.fst)
      (u.comp Primrec.fst) Primrec.snd)
  exact mk (period.comp u) (Primrec.list_map (pts.comp u) cast)
    (Primrec.list_map (filter (marks.comp u) keep) cast)

theorem copy_pr : Primrec copy :=
  Primrec.list_append.comp init
    (Primrec.list_map (Primrec.list_drop.comp
      (Primrec.nat_sub.comp (pivot.comp active) (Primrec.const 1)) Primrec.id)
        (g:=fun x => transfer x (IBLP.active x))
        (Primrec₂.mk (transfer_pr Primrec.fst (active.comp Primrec.fst) Primrec.snd)))

theorem copies_pr : Primrec₂ copies := by
  have a : Primrec₂ (fun (_ : Diagram) (u : ℕ × Diagram) => copy u.2) :=
    Primrec₂.mk (copy_pr.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.nat_rec Primrec.id a).of_eq (by
    intro d n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg copy ih)

theorem record_pr (p : Primrec d) (q : Primrec o) (u : Primrec r) (v : Primrec b) :
    Primrec (fun x => record (d x) (o x) (r x) (b x)) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp q
    (Primrec.nat_sub.comp (Primrec.option_getD.comp (last.comp (trace_pr p u v))
      (Primrec.const 0)) (Primrec.const 1))) (Primrec.const [])

theorem complete_pr (p : Primrec d) (q : Primrec o) (u : Primrec r) :
    Primrec (fun x => markCompletion (d x) (o x) (r x)) := by
  have recs : Primrec₂ (fun t => record (d t) (o t) (r t)) :=
    Primrec₂.mk (record_pr (p.comp Primrec.fst) (q.comp Primrec.fst)
      (u.comp Primrec.fst) Primrec.snd)
  have addPts := Primrec.list_flatMap (marks.comp u) recs
  have addStars := Primrec.list_flatMap (marks.comp u)
    (g:=fun x y => List.range' (y+1) (record (d x) (o x) (r x) y).length)
    (Primrec₂.mk (rangeFrom.comp (Primrec.succ.comp Primrec.snd)
      (Primrec.list_length.comp (recs.comp Primrec.fst Primrec.snd))))
  exact Primrec.ite (Primrec.eq.comp (empty.comp (marks.comp u)) (Primrec.const true)) u
    (mk (Primrec.nat_add.comp (period.comp u) (Primrec.list_length.comp addPts))
      (ordered_pr.comp (Primrec.list_append.comp
        (Primrec.list_append.comp (pts.comp u) addPts) addStars))
      (ordered_pr.comp (Primrec.list_append.comp (marks.comp u) addStars)))

#print axioms copies_pr
#print axioms complete_pr
end GapStudy.History.PR
