import IBLPHistory.Block

/-! Primitive-recursive assembly of families and whole expansion.
The state of scan includes the pending raw suffix so that a row
inserted by completion is never scanned twice. -/
namespace GapStudy.History.PR
open IBLP IBLP.WF030
variable {A : Type} [Primcodable A]
  {n i m : A → ℕ} {s : A → Line} {t : A → List ℕ}

theorem member_pr (a : Primrec n) (h : Primrec s) (k : Primrec t) (e : Primrec i) :
    Primrec (fun x => member (n x) (s x) (t x) (i x)) := by
  have p := period.comp h
  have u := pts.comp h
  have small := (Primrec.nat_lt.comp (Primrec.list_length.comp u)
    (Primrec.nat_mul.comp (Primrec.const 2) p)).decide
  have final := (Primrec.eq.comp e (Primrec.list_length.comp k)).decide
  have core := Primrec.ite (Primrec.eq.comp
    (Primrec.and.comp small (Primrec.not.comp final)) (Primrec.const true))
    (Primrec.list_append.comp (Primrec.list_take.comp (count.comp h) u)
      (Primrec.list_drop.comp p u)) u
  have step := Primrec.ite (Primrec.eq.comp (Primrec.or.comp small final) (Primrec.const true))
    p (Primrec.succ.comp p)
  exact mk (Primrec.nat_add.comp step e)
    (ordered_pr.comp (Primrec.list_append.comp
      (Primrec.list_append.comp core (Primrec.list_take.comp (Primrec.succ.comp e) k))
      (rangeFrom.comp (Primrec.succ.comp a) e)))
    (Primrec.list_append.comp (marks.comp h) (rangeFrom.comp a e))

theorem family_pr (a : Primrec n) (h : Primrec s) (k : Primrec t) :
    Primrec (fun x => family (n x) (s x) (t x)) :=
  Primrec.ite (Primrec.eq.comp (empty.comp k) (Primrec.const true))
    (Primrec.list_cons.comp h (Primrec.const []))
    (Primrec.list_map (g:=fun x => member (n x) (s x) (t x))
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp k)))
      (Primrec₂.mk (member_pr (a.comp Primrec.fst) (h.comp Primrec.fst)
        (k.comp Primrec.fst) Primrec.snd)))

theorem raise_pr (a : Primrec n) (b : Primrec m) (h : Primrec s) :
    Primrec (fun x => raiseAfter (n x) (m x) (s x)) := by
  have q : Primrec₂ (fun x v => if n x < v then v + m x else v) :=
    Primrec₂.mk (Primrec.ite (Primrec.nat_lt.comp (a.comp Primrec.fst) Primrec.snd)
      (Primrec.nat_add.comp Primrec.snd (b.comp Primrec.fst)) Primrec.snd)
  exact mk (period.comp h) (Primrec.list_map (pts.comp h) q) (Primrec.list_map (marks.comp h) q)

abbrev State := Diagram × IBLP.Book × Diagram

def scanChange (d : Diagram) (o : IBLP.Book) (r : Line) (l : Diagram) : State :=
  let w := markCompletion d o r
  let a := d.length + 1
  let q := gap d w
  (d ++ family a w q,o ++ (q :: List.replicate q.length []),
    if q.isEmpty then l else l.map (raiseAfter a q.length))

theorem change_pr {d : A → Diagram} {o : A → IBLP.Book} {r : A → Line} {l : A → Diagram}
    (p : Primrec d) (b : Primrec o) (j : Primrec r) (z : Primrec l) :
    Primrec (fun x => scanChange (d x) (o x) (r x) (l x)) := by
  have w := complete_pr p b j
  have a := Primrec.succ.comp (Primrec.list_length.comp p)
  have q := gap_pr p w
  have len := Primrec.list_length.comp q
  have part := family_pr a w q
  have shift : Primrec₂ (fun x => raiseAfter ((d x).length+1)
      (gap (d x) (markCompletion (d x) (o x) (r x))).length) :=
    Primrec₂.mk (raise_pr (a.comp Primrec.fst) (len.comp Primrec.fst) Primrec.snd)
  exact (Primrec.list_append.comp p part).pair
    ((Primrec.list_append.comp b (Primrec.list_cons.comp q
      (replicate.comp len (Primrec.const [])))).pair
        (Primrec.ite (Primrec.eq.comp (empty.comp q) (Primrec.const true)) z
          (Primrec.list_map z shift)))

def scanNext (w : State) : State :=
  match w.2.2 with
  | [] => w
  | a :: t => scanChange w.1 w.2.1 a t

theorem scanNext_pr : Primrec scanNext := by
  have h : Primrec₂ (fun (w : State) (u : Line × Diagram) =>
      scanChange w.1 w.2.1 u.1 u.2) := Primrec₂.mk
    (change_pr (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_casesOn (Primrec.snd.comp Primrec.snd) Primrec.id h).of_eq
  rintro ⟨d,o,_|⟨x,t⟩⟩ <;> rfl

theorem scan_pr : Primrec₂ (fun n (w : State) => scan n w.1 w.2.1 w.2.2) := by
  refine fuel scanNext Prod.fst (fun _ y => y) scanNext_pr Primrec.fst Primrec₂.right
    (fun _ => rfl) ?_
  rintro n ⟨d,o,_|⟨x,t⟩⟩
  · cases n <;> rfl
  rfl

theorem expand_pr : Primrec₂ expand := by
  let src := fun p : Diagram × ℕ => (copies p.1 p.2).dropLast.drop (p.1.length-1)
  have len := Primrec.nat_sub.comp (Primrec.list_length.comp (Primrec.fst (β:=ℕ) (α:=Diagram)))
    (Primrec.const 1)
  have z : Primrec src :=
    Primrec.list_drop.comp len (init.comp (copies_pr.comp Primrec.fst Primrec.snd))
  exact Primrec₂.mk (scan_pr.comp (Primrec.list_length.comp z) ((init.comp Primrec.fst).pair
    ((replicate.comp len (Primrec.const [])).pair z)))

theorem op_pr : Primrec₂ op :=
  Primrec₂.mk (Primrec.ite ((Primrec.eq.comp Primrec.snd (Primrec.const 0)).or
    (Primrec.eq.comp ((pivot.comp active).comp Primrec.fst) (Primrec.const 0)))
    (init.comp Primrec.fst)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1))
      (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst)
        (expand_pr.comp Primrec.fst (Primrec.const 1)))
      (expand_pr.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))))

theorem fs_pr : Primrec₂ fs :=
  Primrec₂.mk (Primrec.ite
    (Primrec.eq.comp ((pivot.comp active).comp Primrec.fst) (Primrec.const 0))
    (init.comp Primrec.fst) (expand_pr.comp Primrec.fst Primrec.snd))

theorem history {f : Rule} (h : Primrec₂ f) : Primrec₂ (run f) :=
  Primrec₂.mk (Primrec.list_foldl (h:=fun _ p => f p.1 p.2) Primrec.snd Primrec.fst
    (Primrec₂.mk (h.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))

#print axioms op_pr
#print axioms fs_pr
#print axioms history
end GapStudy.History.PR
