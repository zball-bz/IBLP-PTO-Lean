import GapBridge.PowerLower

/-!
# A single well-order over the recursive arithmetic base

Adjoin a greatest point first. This handles fixed points of exponentiation
as well as successor orders. Only the actual relation must have a primitive
recursive comparison; the given index need not be its fastest program.
-/
namespace OmegaY.PTO.Gap.Power
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second Raw Transfer
open Ordinal
variable {B : ℕ → ℕ → Prop} {Γ : Set Formula} {T : Presentation}
  {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

def raisedOrder (B : ℕ → ℕ → Prop) (x y : ℕ) :=
  0<x ∧ (y=0 ∨ B (x-1) (y-1))

theorem order_pr (h : PrimrecRel B) : PrimrecRel (raisedOrder B) :=
  (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst).and
    ((Primrec.eq.comp Primrec.snd (Primrec.const 0)).or
      (h.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
        (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))))

theorem raised_wellorder (B : ℕ → ℕ → Prop) [h : IsWellOrder ℕ B] :
    IsWellOrder ℕ (raisedOrder B) where
  wf := by
    have v (x : ℕ) : Acc (raisedOrder B) (x+1) := by
      induction x using h.wf.induction with
      | h x ih =>
        constructor
        rintro (_|y) ⟨l,m⟩
        · omega
        exact ih y (m.resolve_left (by omega))
    have a : Acc (raisedOrder B) 0 := by
      constructor
      rintro (_|x) ⟨l,_⟩
      · omega
      exact v x
    exact ⟨fun x => by cases x with | zero => exact a | succ y => exact v y⟩
  trichotomous x y p q := by
    cases x <;> cases y
    · rfl
    · exact (q ⟨Nat.succ_pos _,.inl rfl⟩).elim
    · exact (p ⟨Nat.succ_pos _,.inl rfl⟩).elim
    exact congrArg Nat.succ (Std.Trichotomous.trichotomous (r:=B) _ _
      (fun l => p ⟨Nat.succ_pos _,.inr l⟩) (fun l => q ⟨Nat.succ_pos _,.inr l⟩))

attribute [local instance] raised_wellorder

theorem raised_lt (B : ℕ → ℕ → Prop) [h : IsWellOrder ℕ B] :
    type B < type (raisedOrder B) := by
  have ranks (x : ℕ) : typein B x ≤ typein (raisedOrder B) (x+1) := by
    induction x using h.wf.induction with
    | h x ih =>
      apply le_of_forall_lt
      intro a l
      obtain ⟨y,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
      exact (ih y ((typein_lt_typein _).mp l)).trans_lt ((typein_lt_typein _).mpr
        ⟨Nat.succ_pos _,.inr ((typein_lt_typein _).mp l)⟩)
  apply lt_of_le_of_lt _ (typein_lt_type (raisedOrder B) 0)
  apply le_of_forall_lt
  intro a l
  obtain ⟨x,rfl⟩ := typein_surj _ l
  exact (ranks x).trans_lt ((typein_lt_typein _).mpr ⟨Nat.succ_pos _,.inl rfl⟩)

theorem induction_top {L Q : ℕ} (m : ModelOf numberTruth W D)
    (e : standard Q=raisedOrder (standard L)) (p : Induct D (W L)) : Induct D (W Q) := by
  obtain ⟨S,_,_,_,pred⟩ := (Sentence.raw_of_truth m).raw
  intro X x step i
  let tr := m.transfer X
  have low (y z) (l : W Q (S.S y) (S.S z)) : W L y z := by
    let f : Fml := arr (.and (.rel succIndex 0 1)
      (.and (.rel succIndex 2 3) (.rel Q 1 3))) (.rel L 0 2)
    have u : ∀ σ, f.Real standard (fun _ => False) σ := by
      intro σ
      simp only [f,real_arr,Fml.Real,standardModel.succ_graph,e,raisedOrder]
      rintro ⟨a,b,c,d⟩
      rw [a,b] at d
      exact d.resolve_left (Nat.succ_ne_zero _)
    let ρ : ℕ → N
      | 0 => y
      | 1 => S.S y
      | 2 => z
      | _ => S.S z
    exact (real_arr _ _ _).mp (tr.truth f (by simp [f,arr,Fml.Pure]) u ρ)
      ⟨(S.succ_graph _ _).mpr rfl,(S.succ_graph _ _).mpr rfl,l⟩
  have no (y) : ¬ W Q S.zero y := by
    have v := tr.truth (arr (.rel zeroIndex 0 0) (.neg (.rel Q 0 1))) (by simp [arr,Fml.Pure])
      (by intro σ; rw [real_arr,Fml.Real,standardModel.zero_graph,Fml.Real,Fml.Real,e]
          intro z l
          have t := l.1
          rw [z] at t
          exact Nat.lt_irrefl 0 t) (fun k => if k=0 then S.zero else y)
    exact (real_arr _ _ _).mp v ((S.zero_graph _ _).mpr rfl)
  have d : DefFn W X S.S := fun i j =>
    (Definable₂.rel W X succIndex i j).of_eq (fun _ => (S.succ_graph _ _).trans eq_comm)
  have all : ∀ y, X (S.S y) := by
    refine p _ (m.closed x ((Definable.predicate _ _).subst d)) ?_
    intro z prev
    apply step
    intro y l
    rcases pred y with rfl|⟨u,rfl⟩
    · exact (no _ l).elim
    exact prev _ (low u z l)
  rcases pred i with rfl|⟨v,rfl⟩
  · apply step
    intro y l
    rcases pred y with rfl|⟨v,rfl⟩
    · exact (no _ l).elim
    exact all _
  exact all _

theorem first_above (h : PrimrecRel T.lt) (v : Proven arithmeticTruth Γ T) :
    Reach Γ (Order.succ T.otp) := by
  letI := T.wo
  obtain ⟨Q,m,e⟩ := build (raisedOrder T.lt) (order_pr h)
  have q : Q.otp = type (raisedOrder T.lt) := by cases Q;cases e;rfl
  refine ⟨Q,by rw [e];exact order_pr h,m,?_,
    (Order.succ_le_iff.mpr (raised_lt T.lt)).trans_eq q.symm⟩
  apply complete
  intro N _ W D non base hyp
  obtain ⟨P,hp⟩ := non
  have a : Induct D (W (indexOf T.index)) := (real_inductionOn _ _ _).mp
    (sound v base hyp (fun _ => Classical.arbitrary N) (fun _ => P) (fun _ => hp))
  exact induction_valid (induction_top ⟨⟨P,hp⟩,base⟩ (by rw [standard_order,standard_order,e]) a)

theorem single_WO (T : Presentation) (p : PrimrecRel T.lt) :
    woPTO aca₀ {wo T.index} = epsilonAbove T.otp ∧
    woPTO strongBase {wo T.index} = epsilonAbove T.otp := by
  apply exact_types (first_above p _) (single_upper pa_correct T)
  exact .hyp rfl

#print axioms first_above
#print axioms single_WO
end OmegaY.PTO.Gap.Power
