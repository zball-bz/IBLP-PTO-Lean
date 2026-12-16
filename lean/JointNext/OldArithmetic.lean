import JointNext.HeadTruth

/-! The old reals form a model of the specified second-order calculus.
No hypothesis that all ambient reals are old occurs here. -/
namespace GapStudy.Joint.Old
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open OmegaY.PTO.Gap Reduct Thin
open OldInduction (old)
open NatPlus (wObj)
variable {U : Type} {V : ℕ → U → U → Prop} (H : HeadData V)

theorem exists_set : ∃ A, sets H A := ⟨_,wObj H,fun _ p => p,rfl⟩

theorem into {A : Num V → Prop} (e : sets H A) : Reals V A := by
  obtain ⟨r,h,rfl⟩ := e
  exact ⟨r.val,fun x a => (H.numbers _).mpr (h ⟨x,H.closed r.property a⟩ a),rfl⟩

theorem separation (p : Formula) (i : ℕ) (ρ : ℕ → Num V) (η : ℕ → Num V → Prop)
    (s : ∀ j, sets H (η j)) :
    sets H (fun n => p.Real (Eliminate.relation H) (sets H) (update ρ i n) η) := by
  obtain ⟨f,g,σ,h,e,t,u⟩ := inputs s (depth p) i ρ
  obtain ⟨r,b⟩ := H.model.separate (render f g p) (pure _ _ _) (fresh p h e) σ (fun _ _ => False)
  rw [t] at b
  refine ⟨r,fun _ v => ((b _).mp v).1,funext fun n => propext ?_⟩
  exact (b (old H n)).trans ((and_iff_right (NatPlus.mem H n)).trans
    (truth p h e (u n) (fun _ _ => False)))

theorem full : SetTree.Full (Eliminate.relation H) (sets H) := by
  intro p i X e ρ η s
  refine ⟨_,separation H p i ρ η s,?_⟩
  rw [real_all]
  intro n
  simp only [Real,real_imp,update_self,real_updateSet e]
  exact ⟨id,id⟩

include H in
theorem numbers : Nonempty (Num V) := ⟨⟨_,(H.numbers _).mpr H.least.1.1.choose_spec.1⟩⟩

theorem arithmetic : ModelOf paBase (Eliminate.relation H) (sets H) := by
  have m := Bare.Reglue.arithmetic H
  refine ⟨exists_set H,?_⟩
  intro p h
  cases h with
  | number a =>
    intro ρ η s
    have b := m.base p (.number a) ρ η (fun j => into H (s j))
    apply (Formula.forget_real _ (pa_correct p a).1 _ _ (fun _ => False) _ _).mpr
    exact (Formula.forget_real _ (pa_correct p a).1 _ _ (fun _ => False) _ _).mp b
  | induction =>
    obtain ⟨n⟩ := numbers H
    obtain ⟨X,e⟩ := m.existsSet
    have t := (real_inductionOn _ _ _).mp
      (m.base _ .induction (fun _ => n) (fun _ => X) (fun _ => e))
    exact induction_valid fun P u => t P (into _ u)
  | comp _ a => exact full H _ _ _ a

#print axioms full
#print axioms arithmetic
end GapStudy.Joint.Old
