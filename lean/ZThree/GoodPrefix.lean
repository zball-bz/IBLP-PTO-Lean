import ZThree.ArithPrefix

/-! The two rules for the actual good-state predicate. Their
numerical inputs may be nonstandard. The first rule is proved by
internal arithmetic induction with the fixed good set as a parameter.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space History OneY.PairPTO.ACA
open Arith (World Canonical EmptyCode Prefix)

structure Arena {M : Model} {D : Basis M} [OrderedBasis D] (W : Scope D)
    (K : Space D) (r : ℕ) where
  data : Prepared W (r+1) K
  truth : History.TrueArithmetic M
  action : Obj D → Obj D → Prop
  G : Obj D
  rule : GoodSet W action G

variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {r : ℕ}

namespace Arena
variable (E : Arena W K r)

abbrev A : World := Arith.model D.B.ar.raw E.truth

def good (i : M.N) := mem (natObj D i) E.G

theorem empty : E.good (EmptyCode E.A) :=
  (E.rule.progresses _).mpr fun _ h => (Arith.empty_no_step E.A _ h).elim

theorem rule_step (i : M.N) :
    E.good i ↔ ∀ j, E.A.pred stepIndex i j → E.good j := E.rule.progresses _

theorem rule_all {x : M.N} (h : ∀ i, E.good (Arith.act E.A x i)) : E.good x := by
  refine (E.rule_step x).mpr ?_
  intro y p
  obtain ⟨_,_,i,rfl⟩ := (Arith.step_read _ _ _).mp p
  exact h _

theorem rule_one {x : M.N} (c : Canonical E.A x) (k : E.good x) (i : M.N) :
    E.good (Arith.act E.A x i) := by
  by_cases e : x=EmptyCode E.A
  · rw [e]
    have t : ∀ i, Arith.act E.A (EmptyCode E.A) i=EmptyCode E.A := by
      apply Arith.transfer (P:=fun A => ∀ i, Arith.act A (EmptyCode A) i=EmptyCode A)
      · arith_form
      intro j
      rw [EmptyCode,Arith.diagram_std,Arith.act_std,History.diagram_encode]
      have l : (IBLP.active []).pivot=0 := by decide
      rw [IBLP.op,if_pos (.inr l)];rfl
    rw [t]
    exact E.empty
  exact (E.rule_step _).mp k _ (Arith.expand_step _ _ c e i)

theorem take {x : M.N} (c : Canonical E.A x) (p : E.good x) (i : M.N) :
    E.good (Arith.take E.A x i) := by
  let B := D.B.ar
  let P := fun j => ¬ M.pred lessIndex j i → E.good (Arith.take E.A x j) →
    E.good (Arith.take E.A x i)
  obtain ⟨u,h⟩ := extract E.G
  have q : Simple (numCtx M) P := by
    have d : Arith.DefBinary Arith.take := Arith.lift₂_def _
    have z := d.low E.truth B.raw (Num.const x) (num (numId M))
    have l := num (numId M)
    exact (l.lt (Num.const i)).neg.imp
      (Simple.imp ((z.mem (Real.const u)).congr fun _ => h _)
       (((Num.const (Arith.take E.A x i)).mem (Real.const u)).congr fun _ => h _))
  have s : ∀ j, P j := by
    refine (q.toDef false 0).strong B.model (zero_iff.mpr D.B.low) ?_
    intro j ih l k
    by_cases m : M.pred lessIndex i j
    · rcases B.pred j with rfl|⟨j,rfl⟩
      · exact (B.zero _ m).elim
      apply ih j (B.lt_succ j) (fun h => (B.succ j i).mpr h m)
      rcases Arith.prefix_step E.A x j with e|e
      · exact e ▸ k
      exact (E.rule_step _).mp k _ e
    obtain rfl := B.linear.trichotomous _ _ l m
    exact k
  let n := Arith.size E.A x
  by_cases l : M.pred lessIndex n i
  · rw [Arith.if_long _ _ _ (fun h => B.linear.irrefl _ (B.linear.trans _ _ _ l h)),c]
    exact p
  apply s n l
  rw [Arith.if_long _ _ _ (B.linear.irrefl _),c]
  exact p

theorem earlier_prefix {x y : M.N} (c : Canonical E.A x) (p : E.good x) (l : Prefix E.A y x) :
    E.good y := by
  unfold Prefix at l
  exact l ▸ E.take c p (Arith.size E.A y)

theorem live_below : Inside K E.G := by
  have k := E.data.toWorking
  have h := ((mem_ordinal _ _).mp k.omega_lt).1
  have u : Sub E.G (omegaObj D) := fun _ m => E.rule.numbers m
  obtain ⟨S,p,v⟩ := earlier_stage k.is_limit h
  exact k.subset p E.rule.set (fun _ m => (mem_level _ _).mpr (v.down (u _ m)))

end Arena
#print axioms Arena.take
#print axioms Arena.live_below
end GapStudy.ThreeSort.Local.Obj
