/-
Adapted from ACA/{GeoPR,GeoBridge}.lean in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
All symbols now refer to the unrestricted history tree.
-/
import Carry.TopicMachine
import OneYTruth.ACA.GeoBridge

namespace OneY.PairPTO.Window.Relax.Serial.Sort
open KB ACA.Geo Encodable
open Scripts (Box pack primrec_pack)
open scoped Classical

private theorem legal (s : Nat) {A : Type} [Primcodable A] :
    PrimrecRel (fun _ : A => (branch s).legal start) :=
  uniform_valid.comp ((Primrec.const s).pair Primrec.snd)

theorem read_pr (s : Nat) : Primrec ((branch s).read start) :=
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
  primrec_pack (D := fun _ => Scores.initial) (Primrec.const s) Primrec.id
    (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))

theorem state_pr (s : Nat) : Primrec (state s) :=
  Primrec.option_getD.comp
    (primrec_evalB (Primrec.const s) (path_pr s)
      (Primrec.option_some.comp ((initial_pr s).comp (width_pr s))))
    (Primrec.const (0,[]))

theorem start_pr (s : Nat) : Primrec (machine s).start := Primrec.encode.comp (initial_pr s)
theorem table_pr (s : Nat) : Primrec (machine s).state := Primrec.encode.comp (state_pr s)

def witness (s x y i : Nat) : Prop :=
  (decode (α := Box) y).isSome = true ∧
    finishB s i (decode (α := Box) x) = decode (α := Box) y

theorem witness_pr (s : Nat) :
    PrimrecPred (fun z : Nat × Nat × Nat => witness s z.1 z.2.1 z.2.2) := by
  have a : Primrec (fun z : Nat × Nat × Nat => decode (α := Box) z.1) :=
    Primrec.decode.comp Primrec.fst
  have b : Primrec (fun z : Nat × Nat × Nat => decode (α := Box) z.2.1) :=
    Primrec.decode.comp (Primrec.fst.comp Primrec.snd)
  exact (Primrec.eq.comp (Primrec.option_isSome.comp b) (Primrec.const true)).and
    (Primrec.eq.comp (primrec_finishB (Primrec.const s) (Primrec.snd.comp Primrec.snd) a) b)

theorem step_arith (s x y : Nat) : step s x y ↔ ∃ i a b,
    encode (α := Box) a = x ∧ encode (α := Box) b = y ∧ witness s x y i := by
  constructor
  · rintro ⟨a,b,rfl,rfl,i,h⟩
    exact ⟨i,a,b,rfl,rfl,by rw [witness,encodek,encodek]; exact ⟨rfl,h⟩⟩
  · rintro ⟨i,a,b,rfl,rfl,h⟩
    exact ⟨a,b,rfl,rfl,i,by rw [witness,encodek,encodek] at h; exact h.2⟩

theorem step_re (s : Nat) :
    REPred (fun z : Nat × Nat => step s z.1 z.2) := by
  let test := fun z : Nat × Nat => fun i : Nat => witness s z.1 z.2 i
  have check : PrimrecPred (fun z : (Nat × Nat) × Nat => test z.1 z.2) :=
    (witness_pr s).comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have f : Partrec (fun z => Nat.rfind fun i => Part.some (decide (test z i))) :=
    Partrec.rfind check.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  rcases z with ⟨x,y⟩
  rw [step_arith]
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := Nat.rfind_dom.mp h
    have b : witness s x y i := of_decide_eq_true (Part.mem_some_iff.mp hi).symm
    exact ⟨i,Denumerable.ofNat Scripts.Box x,Denumerable.ofNat Scripts.Box y,
      Denumerable.encode_ofNat _,Denumerable.encode_ofNat _,b⟩
  · rintro ⟨i,_,_,_,_,hi⟩
    exact Nat.rfind_dom.mpr ⟨i,Part.mem_some_iff.mpr (decide_eq_true hi).symm,fun _ => trivial⟩

#print axioms step_re
end OneY.PairPTO.Window.Relax.Serial.Sort
