import IBLPHistory.Forest
import OneYTruth.ACA.GeometricFormula

/-! A full-domain arithmetic presentation for the transfer proof.
Its nodes are a disjoint sum of copies of the very same fixed tree.
There is no assumption about the ambient model's standardness. -/
namespace GapStudy.History.Forest
open IBLP IBLP.WF030 IBLP.Shift Encodable
open OneY.PairPTO.KB OneY.PairPTO.Calibration OneY.PairPTO.ACA
variable {X : Diagram} {p q : ℕ}

noncomputable def state (X : Diagram) (p : ℕ) := run op X (path X p)

theorem state_pr (X : Diagram) : Primrec (fun p => encode (state X p)) :=
  Primrec.encode.comp ((PR.history PR.op_pr).comp (Primrec.const X) (path_pr X))

theorem append_one (X : Diagram) (w : List ℕ) (i : ℕ) :
    machine.valid X (w ++ [i]) ↔ machine.valid X w ∧ run op X w ≠ [] := by
  induction w generalizing X with
  | nil => simp [run,show ∀ x n, machine.enabled x n ↔ x ≠ [] from fun _ _ => Iff.rfl]
  | cons n w ih =>
    rw [List.cons_append,Branching.valid_cons,Branching.valid_cons,ih,and_assoc]
    rfl

theorem sound (h : Child X p q) : step (encode (state X p)) (encode (state X q)) := by
  have a := valid X q
  rw [child_digit h,append_one] at a
  have e : state X q = op (state X p) (digit X q) := by
    simp [state,child_digit h,run,List.foldl_append]
  exact (step_iff _ _).mpr ⟨a.2,_,e⟩

theorem complete {z : ℕ} (h : step (encode (state X p)) z) :
    ∃ q, Child X p q ∧ encode (state X q) = z := by
  obtain ⟨n,i,e⟩ := (step_input _ _).mp h
  let w := path X p ++ [i]
  have hw : machine.valid X w := (append_one _ _ _).mpr ⟨valid X p,n⟩
  let t := machine.write (start X) (width X p) ⟨w,hw⟩
  have a : width X t = width X p := by simp [width,t]
  have b : path X t = w := by simp [path,t]
  refine ⟨t,⟨a.symm,i,b⟩,?_⟩
  rw [state,b,←e]
  simp [w,state,run,List.foldl_append]

noncomputable def computer (X : Diagram) : Geo.Machine ℕ where
  toTree := tree X
  start _ := encode X
  step := step
  state x := encode (state X x)
  begin_at n := by
    change encode (state X (root X n)) = _
    simp [state,path,root,Branching.root,run]
  sound := fun h => sound h
  complete := fun _ _ h => complete h

theorem cmp_pr (X : Diagram) : PrimrecRel (cmp X) :=
  machine.primrec_lt (start X) (valid_pr.comp (Primrec.const X) Primrec.snd)

theorem forest_wf (s : Sound X) : IsWellOrder ℕ (cmp X) :=
  machine.orderSum (start X) (fun _ => s.acc)

theorem uniform (X : Diagram) : Presentation.Uniform (fun _ => cmp X) :=
  (cmp_pr X).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

noncomputable def full (X : Diagram) (s : Sound X) :=
  Presentation.family (fun _ => cmp X) (uniform X) (fun _ => forest_wf s) 0

theorem effective (s : Sound X) : NoSearch (full X s).index :=
  Presentation.family_noSearch _ _ _ _

theorem dominates (s : Sound X) : IBLP.Shift.R X < (full X s).otp := by
  rw [rank_of s]
  exact machine.rank_lt_sum (start X) (fun _ => s.acc) 0

#print axioms computer
#print axioms effective
#print axioms dominates
end GapStudy.History.Forest
