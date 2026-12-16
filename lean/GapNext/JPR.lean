/-
Adapted from Carry/TopicPR.lean and its cited sources in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here all initial prices are
strictly earlier positions. Each component uses the same fixed width.
-/
import GapNext.JMachine

namespace GapStudy.GapNext.SpineOrder.Transcript
open OneY.PairPTO OneY.PairPTO.Window.Relax OneY.PairPTO.Window.Relax.Serial
open KB ACA.Geo Encodable
open Scripts (Box pack primrec_pack)
open scoped Classical

private theorem legal (s : Nat) {A : Type} [Primcodable A] :
    PrimrecRel (fun _ : A => (branch 2).legal (basis s)) :=
  primrec_valid_at s (n:=fun z => z.2.1) (Primrec.snd.comp Primrec.snd)

theorem read_pr (s : Nat) : Primrec ((branch 2).read (basis s)) :=
  KB.Code.primrec_unpack (legal s) Primrec.id

theorem width_pr (s : Nat) : Primrec (width s) := Primrec.fst.comp (read_pr s)
theorem path_pr (s : Nat) : Primrec (path s) := Primrec.snd.comp (read_pr s)

theorem root_pr (s : Nat) : Primrec (root s) :=
  KB.Code.primrec_pack (legal s) (Primrec.id.pair (Primrec.const []))

theorem digit_pr (s : Nat) : Primrec (digit s) :=
  (Primrec.list_getD 0).comp (path_pr s)
    (Primrec.nat_sub.comp (Primrec.list_length.comp (path_pr s)) (Primrec.const 1))

private theorem sub_check (p q : List Nat) :
    p = List.take p.length q ↔ ∃ v, q = p ++ v := by
  constructor
  · intro h
    exact ⟨q.drop p.length,(List.take_append_drop p.length q).symm.trans
      (congrArg (fun z => z ++ q.drop p.length) h.symm)⟩
  · rintro ⟨v,rfl⟩
    simp

theorem sub_pr (s : Nat) : PrimrecRel (Sub s) := by
  have hp := (path_pr s).comp (Primrec.fst : Primrec (@Prod.fst Nat Nat))
  have hx := (path_pr s).comp (Primrec.snd : Primrec (@Prod.snd Nat Nat))
  exact ((Primrec.eq.comp ((width_pr s).comp Primrec.fst) ((width_pr s).comp Primrec.snd)).and
    ((Primrec.eq.comp hp (Primrec.list_take.comp (Primrec.list_length.comp hp) hx)).of_eq
      (fun _ => sub_check _ _)))

theorem child_pr (s : Nat) : PrimrecRel (Child s) := by
  have hp := (path_pr s).comp (Primrec.fst : Primrec (@Prod.fst Nat Nat))
  have hx := (path_pr s).comp (Primrec.snd : Primrec (@Prod.snd Nat Nat))
  have hd := (digit_pr s).comp (Primrec.snd : Primrec (@Prod.snd Nat Nat))
  apply ((Primrec.eq.comp ((width_pr s).comp Primrec.fst) ((width_pr s).comp Primrec.snd)).and
    (Primrec.eq.comp hx (Primrec.list_append.comp hp
      (Primrec.list_cons.comp hd (Primrec.const []))))).of_eq
  exact fun z => ⟨fun h => ⟨h.1,_,h.2⟩,fun h => ⟨h.1,child_digit h⟩⟩

theorem initial_pr (s : Nat) : Primrec (initial s) :=
  Primrec.const (initial s 0)

theorem state_pr (s : Nat) : Primrec (state s) :=
  Primrec.option_getD.comp
    (primrec_evalB (Primrec.const 2) (path_pr s)
      (Primrec.option_some.comp ((initial_pr s).comp (width_pr s))))
    (Primrec.const (0,[]))

theorem start_pr (s : Nat) : Primrec (machine s).start := Primrec.encode.comp (initial_pr s)
theorem table_pr (s : Nat) : Primrec (machine s).state := Primrec.encode.comp (state_pr s)

#print axioms table_pr
end GapStudy.GapNext.SpineOrder.Transcript

