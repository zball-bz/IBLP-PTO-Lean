/-
Adapted from ACA/GeoMachine.lean in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Read the unrestricted states from legal histories. Define a separate step code.
-/
import Carry.Topic
import OneYTruth.ACA.GeoMachine

namespace OneY.PairPTO.Window.Relax.Serial.Sort
open KB ACA.Geo Encodable
open Scripts (Box pack)
open scoped Classical

def initial (s n : Nat) := pack s (start n)

def run (s n : Nat) (p : List Nat) := evalB s p (some (initial s n))

noncomputable def state (s x : Nat) :=
  (run s (width s x) (path s x)).getD (0,[])

def step (s a b : Nat) : Prop :=
  ∃ x y : Box, encode x = a ∧ encode y = b ∧ ∃ i, finishB s i (some x) = some y

variable {s p q n x y : Nat}

theorem step_iff {a b : Box} :
    step s (encode a) (encode b) ↔ ∃ i, finishB s i (some a) = some b := by
  constructor
  · rintro ⟨c,d,h,k,t⟩
    rw [← encode_injective h,← encode_injective k]
    exact t
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem run_valid (s n : Nat) (p : List Nat) :
    (branch s).valid (start n) p ↔ (run s n p).isSome = true := by
  rw [valid_iff]
  have eq : run s n p = (eval s p (some (start n))).map (pack s) :=
    evalB_pack _ _ (some (start n))
  rw [eq,Option.isSome_map]

theorem value (s x : Nat) : run s (width s x) (path s x) = some (state s x) := by
  have h := (run_valid _ _ _).mp (valid s x)
  unfold state
  cases eq : run s (width s x) (path s x) with
  | none => rw [eq] at h; contradiction
  | some b => rfl

theorem run_append (s n : Nat) (p : List Nat) (i : Nat) :
    run s n (p ++ [i]) = finishB s i (run s n p) := by
  simp [run,evalB,List.foldl_append]

theorem finish (h : Child s p q) :
    finishB s (digit s q) (some (state s p)) = some (state s q) := by
  have e := value s q
  rw [← h.1,child_digit h,run_append,value] at e
  exact e

theorem extend {z : Box} (h : finishB s y (some (state s p)) = some z) :
    ∃ q, Child s p q ∧ state s q = z := by
  let l := path s p ++ [y]
  have e : run s (width s p) l = some z := by
    unfold l
    rw [run_append,value]
    exact h
  have v : (branch s).valid (start (width s p)) l :=
    (run_valid _ _ _).mpr (by rw [e]; rfl)
  let t := (branch s).write start (width s p) ⟨l,v⟩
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
end OneY.PairPTO.Window.Relax.Serial.Sort
