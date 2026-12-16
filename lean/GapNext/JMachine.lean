/-
Adapted from Carry/TopicMachine.lean and its cited sources in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here all initial prices are
strictly earlier positions. Each component uses the same fixed width.
-/
import GapNext.JTree

namespace GapStudy.GapNext.SpineOrder.Transcript
open OneY.PairPTO OneY.PairPTO.Window.Relax OneY.PairPTO.Window.Relax.Serial
open KB ACA.Geo Encodable
open Scripts (Box pack)
open scoped Classical

def initial (s n : Nat) := pack 2 (basis s n)

def run (s n : Nat) (p : List Nat) := evalB 2 p (some (initial s n))

noncomputable def state (s x : Nat) :=
  (run s (width s x) (path s x)).getD (0,[])

abbrev step (_s : Nat) := Serial.Sort.step 2

variable {s p q n x y : Nat}

theorem step_iff {a b : Box} :
    step s (encode a) (encode b) ↔ ∃ i, finishB 2 i (some a) = some b := Serial.Sort.step_iff

theorem run_valid (s n : Nat) (p : List Nat) :
    (branch 2).valid (basis s n) p ↔ (run s n p).isSome = true := by
  rw [valid_iff]
  have eq : run s n p = (eval 2 p (some (basis s n))).map (pack 2) :=
    evalB_pack _ _ (some (basis s n))
  rw [eq,Option.isSome_map]

theorem value (s x : Nat) : run s (width s x) (path s x) = some (state s x) := by
  have h := (run_valid _ _ _).mp (valid s x)
  unfold state
  cases eq : run s (width s x) (path s x) with
  | none => rw [eq] at h; contradiction
  | some b => rfl

theorem run_append (s n : Nat) (p : List Nat) (i : Nat) :
    run s n (p ++ [i]) = finishB 2 i (run s n p) := by
  simp [run,evalB,List.foldl_append]

theorem finish (h : Child s p q) :
    finishB 2 (digit s q) (some (state s p)) = some (state s q) := by
  have e := value s q
  rw [← h.1,child_digit h,run_append,value] at e
  exact e

theorem extend {z : Box} (h : finishB 2 y (some (state s p)) = some z) :
    ∃ q, Child s p q ∧ state s q = z := by
  let l := path s p ++ [y]
  have e : run s (width s p) l = some z := by
    unfold l
    rw [run_append,value]
    exact h
  have v : (branch 2).valid (basis s (width s p)) l :=
    (run_valid _ _ _).mpr (by rw [e]; rfl)
  let t := (branch 2).write (basis s) (width s p) ⟨l,v⟩
  have w : width s t = width s p := by simp [t,width]
  have b : path s t = l := by simp [t,path]
  refine ⟨t,⟨w.symm,y,b⟩,?_⟩
  have t' := value s t
  rw [w,b,e] at t'
  exact (Option.some.inj t').symm

noncomputable def machine (s : Nat) : Machine Nat where
  toTree := tree s
  start n := encode (initial s n)
  step := step s
  state x := encode (state s x)
  begin_at n := by
    change encode (state s (root s n)) = _
    simp [state,width,path,root,KB.Branching.root,run,evalB]
  sound := fun h => step_iff.mpr ⟨_,finish h⟩
  complete := by
    rintro i z ⟨a,b,e,f,y,h⟩
    change encode a = encode (state s i) at e
    rw [encode_injective e] at h
    obtain ⟨q,c,bq⟩ := extend h
    exact ⟨q,c,(congrArg encode bq).trans f⟩

theorem actual (s : Nat) : (machine s).lt = compOrder s := rfl
end GapStudy.GapNext.SpineOrder.Transcript

