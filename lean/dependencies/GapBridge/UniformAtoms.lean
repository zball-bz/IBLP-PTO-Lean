import GapBridge.ParamSum
import GapBridge.PowerLower

/-!
# One enumerator of the positive atom relations for all band counts

This is the jointly recursive version of the construction in
OneYTruth/OmegaPTO/FormulaFair.lean, Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Dynamic
open OneY.PairPTO OneY.PairPTO.ACA Second Sentence Raw
open GOneCalc (Mode slice)
open scoped Fair.Code

def rel (K x y : ℕ) := ∃ m, SeenAtom K x.unpair.1 (x.unpair.2,y) m

open scoped Classical in
theorem re (K : ℕ) : REPred (fun z : ℕ × ℕ => rel K z.1 z.2) := by
  let p := fun z : ℕ × ℕ => fun m => SeenAtom K z.1.unpair.1 (z.1.unpair.2,z.2) m
  have a : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)
  have b : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)
  have r := Primrec.fst.comp a
  have t := Primrec.unpair.comp (Primrec.snd.comp a)
  have h := (Fair.Code.uniform K).comp r Primrec.snd
  have check : PrimrecPred (fun z : (ℕ × ℕ) × ℕ => p z.1 z.2) :=
    (Fair.Code.pr_enabled h (Primrec.fst.comp t) ((numericKey_pr K).comp (Primrec.snd.comp t))
      (Primrec.fst.comp b) (Primrec.snd.comp b)).of_eq (fun _ => Fair.Code.enabled_data)
  have f : Partrec (fun z => Nat.rfind fun i => Part.some (decide (p z i))) :=
    Partrec.rfind check.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := Nat.rfind_dom.mp h
    exact ⟨i,of_decide_eq_true (Part.mem_some_iff.mp hi).symm⟩
  · rintro ⟨i,hi⟩
    exact Nat.rfind_dom.mpr ⟨i,Part.mem_some_iff.mpr (decide_eq_true hi).symm,fun _ => trivial⟩

def spec (K a e i : ℕ) : Mode :=
  if i = 0 then .indexed a else if i = 1 then .indexed e
  else if i = 6 then .indexed (runIndex (.comp .succ .left))
  else .direct (symbols K 0 0 0 i)

variable {N : Type} {V : ℕ → N → N → Prop} {P L E : N → Prop} {K a e : ℕ}

theorem slice_eq (A : Raw V) (K : ℕ) (r : N)
    (hl : decode V L = fun x y => V a (A.pair r x) y)
    (he : decode V E = fun x y => V e (A.pair r x) y) :
    slice (spec K a e) A r = Param.vocab V K r L E := by
  funext i x y
  by_cases z : i=0
  · subst i; exact congrFun (congrFun hl.symm x) y
  by_cases o : i=1
  · subst i; exact congrFun (congrFun he.symm x) y
  by_cases b : i=6
  · subst i
    change V (runIndex (.comp .succ .left)) (A.pair r x) y = V succIndex r y
    apply propext
    rw [A.graph,A.comp_eq,A.succ_graph]
    simp [A.left_eq,A.succ_eq,A.left_pair]
  simp only [slice,spec,Param.vocab,language,if_neg z,if_neg o,if_neg b,Mode.interp]

set_option maxRecDepth 4096 in
theorem clauses_pure : Param.clauses.Pure := by
  have a := Sentence.pure
  simp only [body,Fml.Pure] at a
  exact ⟨by simp [Transfer.all',Transfer.arr,Fml.Pure],a.2.1,a.2.2.2⟩

theorem standard_clauses (K : ℕ) (ha : standard a = ParamSum.within K)
    (he : standard e = rel K) (r : ℕ) (ρ : ℕ → ℕ) :
    Param.clauses.Real (slice (spec K a e) standardModel r) (fun _ => False) ρ := by
  let o := IsWellOrder.linearOrder (Fair.Lt K r)
  let d : @Fair.Naming K r ℕ o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  let L := @orderSet ℕ o (Equiv.refl _)
  let E := @atomSet ℕ o K (r+1) (Equiv.refl _) d.witness
  have hl : decode standard L = fun x y => standard a (standardModel.pair r x) y := by
    rw [ha]
    funext x y
    apply propext
    rw [decode_eq standardModel,show standardModel.pair = Nat.pair from rfl]
    simp only [ParamSum.within,BlockSum.within,L,Sentence.orderSet,Nat.unpair_pair]
    rfl
  have hh : decode standard E = fun x y => standard e (standardModel.pair r x) y := by
    rw [he]
    funext x y
    apply propext
    rw [decode_eq standardModel,show standardModel.pair = Nat.pair from rfl]
    simp only [E,Sentence.atomSet,rel,Nat.unpair_pair]
    change (∃ m, (Fair.atTime K r m).Held x.unpair.1
      (mapKey (Equiv.refl ℕ) (key (Equiv.refl ℕ) K x.unpair.2)) y.unpair.1 y.unpair.2) ↔ _
    rw [numericKey_eq]
    rfl
  rw [slice_eq standardModel K r hl hh]
  apply (Param.read_clauses (Param.reading standardModel K r L E) _).mpr
  have good := @laws_of_bands ℕ o K (r+1) L E (Equiv.refl ℕ)
    (@names_order ℕ o (Equiv.refl ℕ)) d.witness (@names_table ℕ o K (r+1)
      (Equiv.refl _) d.witness)
  refine ⟨good.irrefl,good.trans,?_,good.weaken,good.reflect⟩
  obtain ⟨x,y,l,p,t,g⟩ := good.seed
  refine ⟨x,y,l,p,t,?_⟩
  intro i hi
  apply g
  rw [layers_nat]
  exact hi

#print axioms standard_clauses
end OmegaY.PTO.Gap.Dynamic
