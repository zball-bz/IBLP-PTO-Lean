import YNext.WorldRead

/-! Numerical induction with bounded formula parameters, and the
complete progress and prefix rules in each input model. -/
namespace YNext.Inside
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Formula Function Levels Check Bare
open GapStudy GapStudy.History
open GapStudy.ThreeSort.Local
open IBLP
open scoped Classical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {P : Presentation}
variable {X : Diagram}

variable {B : Case n}

namespace Case
open BoundedDef
variable {Y Z : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)}
variable {x y : Y → B.N}

theorem below_num (B : Case n) (i j : B.N) : B.W lessIndex i j ↔ Mem B.V i.val j.val := by
  letI := Canonical.numOrder B.H
  exact B.numbers.agree i j

open scoped Arith.Moves
scoped instance order (B : Case n) : LinearOrder B.N := Arith.Moves.numOrder B.A
scoped instance zero (B : Case n) : Zero B.N := Arith.Moves.numZero B.A

theorem constant (t : B.N) : Calc B.H Γ (fun _ => t) := Eval.number B.H (Term.const _)

theorem self (B : Case n) : Calc B.H {Val B} (fun x => x) := Eval.number B.H (.inl rfl)

theorem strong (P : B.A.N→Prop) (d : Def B.V {Val B} P)
    (h : ∀ i, (∀ j, j< i → P j) → P i) : ∀ i, P i := by
  obtain ⟨s,b,p⟩ := d.neg.separate B.H B.H.omega (fun x => (B.H.numbers _).mp x.property)
  intro i
  by_contra a
  obtain ⟨u,t,w⟩ := Canonical.regular B.H s ⟨_,(p i).mpr a⟩
  let j : B.N := ⟨u,(B.H.numbers _).mpr (b _ t)⟩
  apply (p j).mp t
  refine h j (fun k l => ?_)
  by_contra e
  exact w k.val ((B.below_num k j).mp l) ((p k).mpr e)

theorem walk (P : B.A.N→Prop) (d : Def B.V {Val B} P)
    (z : P 0) (p : ∀ i, P i → P (B.A.raw.S i)) : ∀ i, P i := by
  apply strong P d
  intro i h
  rcases Arith.Moves.zero_or_next i with rfl|⟨j,rfl⟩
  · exact z
  exact p j (h j (Arith.Moves.succ_gt _))

namespace Table
variable (T : Table B)

theorem empty : T.good (Arith.EmptyCode B.A) :=
  (T.progresses _).mpr (fun _ h => (Arith.empty_no_step B.A _ h).elim)

theorem rule_all {x : B.A.N} (h : ∀ i, T.good (Arith.act B.A x i)) : T.good x := by
  apply (T.progresses x).mpr
  intro y e
  obtain ⟨_,_,i,rfl⟩ := (Arith.step_read B.A x y).mp e
  exact h i

theorem rule_one {x : B.A.N} (u : Arith.Canonical B.A x) (h : T.good x) (i : B.A.N) :
    T.good (Arith.act B.A x i) := by
  by_cases e : x=Arith.EmptyCode B.A
  · rw [e]
    have q : ∀ a, Arith.act B.A (Arith.EmptyCode B.A) a=Arith.EmptyCode B.A := by
      apply Arith.transfer (P:=fun A => ∀ i, Arith.act A (Arith.EmptyCode A) i=Arith.EmptyCode A)
      · arith_form
      intro j
      rw [Arith.EmptyCode,Arith.diagram_std,Arith.act_std,History.diagram_encode]
      have l : (IBLP.active []).pivot=0 := by decide
      rw [IBLP.op,if_pos (.inr l)];rfl
    rw [q]
    exact T.empty
  exact (T.progresses _).mp h _ (Arith.expand_step B.A x u e i)

theorem take {x : B.A.N} (c : Arith.Canonical B.A x) (p : T.good x) (i : B.A.N) :
    T.good (Arith.take B.A x i) := by
  let P := fun j : B.A.N => i≤j → T.good (Arith.take B.A x j) → T.good (Arith.take B.A x i)
  have q : Def B.V {Val B} P := by
    have t := self B
    have y := constant (Γ:={Val B}) (B:=B) i
    have v := taught T (binary Arith.Moves.take_def (constant x) t)
    have e := taught T (constant (Γ:={Val B}) (Arith.take B.A x i))
    exact (named_rel t y lessIndex).neg.imp (v.imp e)
  have s : ∀ j, P j := by
    apply strong P q
    intro j h l k
    rcases l.eq_or_lt with e|e
    · rw [e];exact k
    rcases Arith.Moves.zero_or_next j with rfl|⟨j,rfl⟩
    · exact (e.not_ge (Arith.Moves.zero_bound _ _)).elim
    apply h j (Arith.Moves.succ_gt _) ((Arith.Moves.lt_next _ _ _).mp e)
    rcases Arith.prefix_step B.A x j with u|u
    · rw [u] at k;exact k
    exact (T.progresses _).mp k _ u
  let m := Arith.size B.A x
  rcases le_total i m with l|l
  · apply s m l
    rw [Arith.if_long _ _ _ (show ¬m<m from lt_irrefl _),c]
    exact p
  rw [Arith.if_long _ _ _ (show ¬i<m from l.not_gt),c]
  exact p

theorem prefix_step {x y : B.A.N} (c : Arith.Canonical B.A x) (p : T.good x)
    (u : Arith.Prefix B.A y x) : T.good y := by
  unfold Arith.Prefix at u
  exact u ▸ T.take c p (Arith.size B.A y)

end Table
#print axioms strong
#print axioms Table.take
end Case
end
end YNext.Inside
