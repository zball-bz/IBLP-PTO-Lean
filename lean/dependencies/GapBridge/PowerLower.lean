import GapBridge.PowerTransfer

/-! Iterating finite coefficient orders yields the first epsilon number
strictly above the reference rank. Arithmetic truth is eliminated at the
end of each finite argument, keeping a lower bound on the type. -/
namespace OmegaY.PTO.Gap.Power
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second
open Ordinal
open scoped Ordinal

variable {Γ : Set Formula} {a : Ordinal.{0}}
def Reach (Γ : Set Formula) (a : Ordinal.{0}) :=
  ∃ Q : Presentation, PrimrecRel Q.lt ∧ NoSearch Q.index ∧
    Proven arithmeticTruth Γ Q ∧ a ≤ Q.otp

theorem build (B : ℕ → ℕ → Prop) [t : IsWellOrder ℕ B] (h : PrimrecRel B) :
    ∃ Q : Presentation, NoSearch Q.index ∧ Q.lt = B := by
  classical
  have d : PrimrecPred (fun z : ℕ => B z.unpair.1 z.unpair.2) :=
    PrimrecPred.comp h Primrec.unpair
  obtain ⟨c,n,f⟩ := compile_test d
  have e (x y : ℕ) : c.eval (Nat.pair x y) = Part.some (if B x y then 1 else 0) := by
    simp [f]
  exact ⟨⟨c,B,e,t⟩,n,rfl⟩

theorem raise (w : Reach Γ a) : Reach Γ (ω ^ a) := by
  obtain ⟨A,ap,_,d,g⟩ := w
  letI := A.wo
  letI := ordered A.lt
  obtain ⟨Q,h,e⟩ := build (cmp A.lt) (cmp_pr ap)
  refine ⟨Q,by rw [e];exact cmp_pr ap,h,?_,?_⟩
  · apply complete
    intro N _ W D non base hyp
    obtain ⟨P,hp⟩ := non
    have a : Induct D (W (indexOf A.index)) := (real_inductionOn _ _ _).mp
      (sound d base hyp (fun _ => Classical.arbitrary N) (fun _ => P) (fun _ => hp))
    exact induction_valid (ti ap (standard_order A) ((standard_order Q).trans e) ⟨⟨P,hp⟩,base⟩ a)
  · have q : Q.otp = type (cmp A.lt) := by
      cases Q
      cases e
      rfl
    exact (opow_le_opow_right omega0_pos g).trans ((big A.lt).trans_eq q.symm)

theorem lower (w : Reach Γ (Order.succ a)) (cap : Ordinal.{0})
    (h : ∀ P : Presentation, NoSearch P.index → Proven strongBase Γ P → P.otp ≤ cap) :
    epsilonAbove a ≤ cap := by
  apply nfp_le
  intro n
  have r : Reach Γ ((fun b : Ordinal.{0} => ω ^ b)^[n] (Order.succ a)) := by
    induction n with
    | zero => exact w
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact raise ih
  obtain ⟨Q,_,ns,p,l⟩ := r
  obtain ⟨T,t,u,v⟩ := strong_cofinal ns p
  exact l.trans (v.trans (h T t u))

theorem exact_types (w : Reach Γ (Order.succ a))
    (h : epsilonAbove a ∈ upperBounds (spectrum aca₀ Γ)) :
    woPTO aca₀ Γ = epsilonAbove a ∧ woPTO strongBase Γ = epsilonAbove a := by
  have sub : spectrum strongBase Γ ⊆ spectrum aca₀ Γ := by
    rintro _ ⟨P,p,rfl⟩
    exact ⟨P,strong_sub p,rfl⟩
  have b : BddAbove (spectrum aca₀ Γ) := ⟨_,h⟩
  have l : epsilonAbove a ≤ woPTO strongBase Γ :=
    lower w _ fun P _ p => le_csSup (b.mono sub) ⟨P,p,rfl⟩
  have m : woPTO strongBase Γ ≤ woPTO aca₀ Γ :=
    csSup_le' fun _ r => le_csSup b (sub r)
  have u : woPTO aca₀ Γ ≤ epsilonAbove a := csSup_le' h
  exact ⟨le_antisymm u (l.trans m),le_antisymm (m.trans u) l⟩

theorem raise_successor {b : Ordinal.{0}} (w : Reach Γ b)
    (l : b < ω ^ b) : Reach Γ (Order.succ b) := by
  obtain ⟨Q,c,d,e,g⟩ := raise w
  exact ⟨Q,c,d,e,(Order.succ_le_iff.mpr l).trans g⟩

theorem fair_growth (K r : ℕ) : type (Fair.Lt K r) < ω ^ type (Fair.Lt K r) := by
  have a : type (Fair.Lt K r) ≤ ω ^ type (Fair.Lt K r) :=
    (isNormal_opow one_lt_omega0).strictMono.le_apply
  have z : 1 < ω ^ type (Fair.Lt K r) :=
    one_lt_omega0.trans_le ((omega_otp (Fair.Code.presentation K r)).trans a)
  rw [Fair.tail,← one_add_one_eq_two,← add_assoc] at a z ⊢
  exact isPrincipal_add_omega0_opow _ ((lt_add_of_pos_right _ one_pos).trans_le a) z

theorem reach_fair (K r : ℕ) :
    Reach {Sentence.scheme K r} (Order.succ (type (Fair.Lt K r))) := by
  apply raise_successor _ (fair_growth K r)
  exact ⟨Fair.Code.presentation K r,Fair.Code.pr_order K r,Fair.Code.primitive K r,
    (Sentence.fragment_truth K r).1,le_rfl⟩

theorem exactly_one (K r : ℕ) :
    woPTO aca₀ {Sentence.scheme K r} = epsilonAbove (mu K (r+1)) ∧
    woPTO strongBase {Sentence.scheme K r} = epsilonAbove (mu K (r+1)) := by
  rw [← Fair.type_eq_mu]
  apply exact_types (reach_fair K r)
  rintro _ ⟨T,p,rfl⟩
  apply obstruction pa_correct (omega_otp (Fair.Code.presentation K r)) T p
  rintro M _ e
  rw [Set.mem_singleton_iff.mp e]
  exact fair_sat K M r le_rfl

#print axioms lower
#print axioms exactly_one
end OmegaY.PTO.Gap.Power
