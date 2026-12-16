/-
Adapted from BareGap/Width.lean in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Use legal unrestricted histories. The strict inequality is for the free rank at the given width.
-/
import Carry.TopicPR
import Carry.Maximum
import OneYTruth.BareGap.Width

namespace OmegaY.PTO.Gap.Thin.Bare.Free
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OneY.PairPTO.Window.Relax
open Ordinal
open scoped Ordinal Classical
open Nat.Partrec (Code)

theorem uniform_cmp : PrimrecPred (fun z : ℕ × ℕ × ℕ => Serial.Sort.compOrder z.1 z.2.1 z.2.2) :=
  KB.Branching.uniform_lt start Serial.branch Serial.uniform_valid

def Fibre (n m i : ℕ) := ((Serial.branch n).read start i).1 = m

theorem fibre_pr (n m : ℕ) : PrimrecPred (Fibre n m) := by
  have e : PrimrecPred ((Serial.branch n).legal start) :=
    Serial.primrec_valid_comp (Primrec.const n) Primrec.fst Primrec.snd
  have v : PrimrecRel (fun _ : ℕ => (Serial.branch n).legal start) := e.comp Primrec.snd
  exact Primrec.eq.comp (Primrec.fst.comp (KB.Code.primrec_unpack v Primrec.id)) (Primrec.const m)

def test (k x _ : ℕ) := Fibre k.unpair.1 k.unpair.2 x

theorem uniform_test : Presentation.Uniform test := by
  have e : PrimrecRel (fun z : ℕ × ℕ × ℕ => (Serial.branch z.1.unpair.1).legal start) :=
    Serial.primrec_valid_comp (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.fst.comp Primrec.fst))) (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.eq.comp
    (Primrec.fst.comp (KB.Code.primrec_unpack e (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))

noncomputable def fibreCode (n m : ℕ) : Code :=
  (Presentation.family_exists test uniform_test).choose.curry (Nat.pair n m)

noncomputable def compareCode (n : ℕ) : Code :=
  (Presentation.family_exists Serial.Sort.compOrder uniform_cmp).choose.curry n

theorem programs (n m : ℕ) : NoSearch (fibreCode n m) ∧ NoSearch (compareCode n) :=
  ⟨(Presentation.family_exists test uniform_test).choose_spec.1.curry _,
   (Presentation.family_exists Serial.Sort.compOrder uniform_cmp).choose_spec.1.curry _⟩

theorem uniform_programs : Primrec₂ fibreCode ∧ Primrec compareCode :=
  ⟨Code.primrec₂_curry.comp (Primrec.const _) Primrec₂.natPair,
   Code.primrec₂_curry.comp (Primrec.const _) Primrec.id⟩

theorem fibre_program (n m x y : ℕ) :
    (fibreCode n m).eval (Nat.pair x y) = Part.some (if Fibre n m x then 1 else 0) := by
  rw [fibreCode,(Presentation.family_exists test uniform_test).choose_spec.2]
  simp [test]

noncomputable def domainCode (n m : ℕ) := some (indexOf (fibreCode n m))
noncomputable def orderCode (n : ℕ) := indexOf (compareCode n)

theorem domain_eq (n m : ℕ) : Descent.inside standard (domainCode n m) = Fibre n m := by
  funext x
  apply propext
  rw [domainCode,Descent.inside,standard_index]
  change (∃ k, 1 ∈ Code.evaln k (fibreCode n m) (Nat.pair x x)) ↔ _
  rw [← Code.evaln_complete,fibre_program,Part.mem_some_iff]
  by_cases h : Fibre n m x <;> simp [h]

theorem order_eq {n : ℕ} (hn : 0 < n) : standard (orderCode n) = Serial.Sort.compOrder n :=
  standard_order ⟨compareCode n, Serial.Sort.compOrder n,
    (Presentation.family_exists Serial.Sort.compOrder uniform_cmp).choose_spec.2 n,Serial.Sort.ordered hn⟩

variable {n : ℕ} (hn : 0 < n) (m : ℕ)

noncomputable def tree : Declared.Order where
  dom := domainCode n m
  rel := orderCode n
  domain_dec := by rw [domain_eq]; exact (fibre_pr n m).computablePred
  edge_dec := by
    simp only [Descent.restrict,domain_eq,order_eq hn]
    exact (((fibre_pr n m).comp Primrec.fst).and
      (((fibre_pr n m).comp Primrec.snd).and (Serial.Sort.comp_pr n))).computablePred
  wo := by
    rw [order_eq hn]
    letI := Serial.Sort.ordered hn
    change IsWellOrder _ (Subrel (Serial.Sort.compOrder n) _)
    infer_instance

noncomputable def nodes (n m : ℕ) :
    (Serial.branch n).Node (start m) ≃ {x // Descent.inside standard (domainCode n m) x} where
  toFun p := ⟨(Serial.branch n).write start m p, by
    rw [domain_eq,Fibre,KB.Branching.read_write]⟩
  invFun x := ⟨((Serial.branch n).read start x.val).2,by
    have h : Fibre n m x.val := (congrFun (domain_eq n m) x.val).mp x.property
    unfold Fibre at h
    have l := (Serial.branch n).legal_read start x.val
    unfold KB.Branching.legal at l
    rwa [h] at l⟩
  left_inv p := Subtype.ext (congrArg Prod.snd ((Serial.branch n).read_write start m p))
  right_inv x := by
    apply Subtype.ext
    apply (Serial.branch n).read_injective start
    rw [KB.Branching.read_write]
    have h : Fibre n m x.val := (congrFun (domain_eq n m) x.val).mp x.property
    unfold Fibre at h
    exact Prod.ext h.symm rfl

noncomputable def treeType (hn : 0 < n) (m : ℕ) : Ordinal.{0} :=
  letI := (Serial.branch n).order (x := start m) (Serial.Sort.gets hn m)
  type ((Serial.branch n).before (start m))

theorem tree_eq : (tree hn m).otp = treeType hn m := by
  symm
  letI := (tree hn m).wo
  letI := (Serial.branch n).order (x := start m) (Serial.Sort.gets hn m)
  unfold treeType Declared.Order.otp
  apply type_eq.mpr
  refine ⟨⟨nodes n m,?_⟩⟩
  intro p q
  change standard (orderCode n) ((Serial.branch n).write start m p)
    ((Serial.branch n).write start m q) ↔ _
  rw [order_eq hn]
  exact (Serial.branch n).lt_write start m p q


theorem strict (d m : ℕ) : cost d m < (tree (Nat.succ_pos d) m).otp := by
  have h := Nat.succ_pos d
  have a := Serial.Sort.gets h m
  have eq : cost d m = a.rank := Priority.shiftRank (Serial.raw_eq d).symm (acc d m) a
  let B := Serial.branch (d+1)
  letI := B.order a
  rw [tree_eq,eq]
  exact (B.rank_le_root a).trans_lt (typein_lt_type _ _)

#print axioms strict
end OmegaY.PTO.Gap.Thin.Bare.Free
