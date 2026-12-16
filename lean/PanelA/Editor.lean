import PanelA.Route

namespace GapStudy.History.PR
open IBLP IBLP.WF030
variable {U : Type} [Primcodable U]

/-! The editor has a function field. Keep its successive changes
in reverse order to compute the identical address by finite recursion. -/
abbrev Changes := List (ℕ × ℕ)
abbrev Snapshot := Diagram × IBLP.Book × Changes

def lookup (c : Changes) (v : ℕ) := c.foldr (fun a b => offsetPt a.1 a.2 b) v
def recover (s : Snapshot) : Editor := ⟨s.1,s.2.1,lookup s.2.2⟩

theorem shift_pr : Primrec₂ shiftPt :=
  Primrec₂.mk (ap (active.comp Primrec.fst) (Primrec.list_length.comp Primrec.fst) Primrec.snd)

theorem send_pr : Primrec₂ (fun (x : Diagram × ℕ) n => send x.1 n x.2) := by
  have q : Primrec₂ (fun (x : Diagram × ℕ) (y : ℕ × ℕ) =>
      shiftPt (copies x.1 y.1) y.2) :=
    Primrec₂.mk (shift_pr.comp (copies_pr.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
  apply (Primrec.nat_rec Primrec.snd q).of_eq
  intro x n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (shiftPt (copies x.1 n)) ih

theorem bare_pr : Primrec₂ bareRow :=
  Primrec₂.mk (line.comp (copies_pr.comp Primrec.fst (Primrec.succ.comp Primrec.snd)) Primrec.snd)

theorem lookup_pr : Primrec₂ lookup := by
  let s := fun (_ : Changes × ℕ) (p : (ℕ × ℕ) × ℕ) => offsetPt p.1.1 p.1.2 p.2
  have h : Primrec₂ s :=
    Primrec₂.mk (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)) (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd))
  exact Primrec₂.mk (Primrec.list_foldr Primrec.fst Primrec.snd h)

theorem pushed_pr {u : U → Changes} {r : U → Line} (t : Primrec u) (d : Primrec r) :
    Primrec (fun x => pushLine (lookup (u x)) (r x)) :=
  let k : Primrec₂ (fun x i => lookup (u x) i) :=
    Primrec₂.mk (lookup_pr.comp (t.comp Primrec.fst) Primrec.snd)
  mk (period.comp d) (Primrec.list_map (pts.comp d) k) (Primrec.list_map (marks.comp d) k)

def note (s : Snapshot) (r : Line) : Snapshot :=
  let a := recover s
  let T := a.fill r
  let n := a.out.length+1
  (s.1++a.item r, s.2.1++(T::List.replicate T.length []),(n,T.length)::s.2.2)

theorem note_ok (s : Snapshot) (r : Line) : recover (note s r)=(recover s).add r := rfl

theorem note_pr : Primrec₂ note := by
  have z : Primrec (fun p : Snapshot × Line => p.1.1) := Primrec.fst.comp Primrec.fst
  have a : Primrec (fun p : Snapshot × Line => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have b : Primrec (fun p : Snapshot × Line => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have d := complete_pr z a (pushed_pr b Primrec.snd)
  have t := gap_pr z d
  have n := Primrec.succ.comp (Primrec.list_length.comp z)
  have l := Primrec.list_length.comp t
  exact Primrec₂.mk ((Primrec.list_append.comp z (family_pr n d t)).pair
    ((Primrec.list_append.comp a (Primrec.list_cons.comp t
       (replicate.comp l (Primrec.const [])))).pair (Primrec.list_cons.comp (n.pair l) b)))

#print axioms send_pr
#print axioms note_pr

end GapStudy.History.PR
