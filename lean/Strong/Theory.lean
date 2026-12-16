import Strong.Scheme

namespace GapStudy.GapNext.Strong
open ThreeSort ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open Weak (Before)
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}


/-! Strong zero-level recursion in the same arithmetic and
deductive calculus as the comprehension hierarchy. -/
def S : Set Formula := Tagged.T 0 ∪ Set.range (fun p => Tagged.statement (Syntax.axiomFor p))

theorem semantics (p : ThreeSort.Full) :
    Derives (calculus base woAll) S (Tagged.statement p) ↔
      ∀ (M : ThreeSort.Model) (B : Local.Ground M), Scheme B →
        ∀ ρ : ThreeSort.Env M, p.eval ρ := by
  constructor
  · intro d M B h
    apply (Tagged.statement_back M p).mp
    apply sound d (base_back (M:=M) B.ar.model)
    rintro q (t|⟨s,rfl⟩)
    · exact T_back (zero_iff.mpr B.low) q t
    exact (Tagged.statement_back M _).mpr ((Syntax.all_iff B).mpr h s)
  intro t
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ V D ne b g
  obtain ⟨h,q⟩ := (Tagged.T_models ne (d:=0)).mp (fun a d => g a (.inl d))
  obtain ⟨B⟩ := Local.ground ((base_iff h ne).mp b) q
  refine (Tagged.statement_iff h ne p).mpr (t _ B ((Syntax.all_iff B).mp ?_))
  intro s
  exact (Tagged.statement_iff h ne _).mp (g _ (.inr ⟨s,rfl⟩))

theorem strong_wo (q : Declared.Order) :
    derives S q ↔ ∀ (M : ThreeSort.Model) (B : Local.Ground M), Scheme B → WO M q := by
  let p := Descent.declaredWO q.dom q.rel
  refine (semantics (.low (embed p id id))).trans ?_
  exact forall_congr' fun M => forall_congr' fun B => forall_congr' fun _ =>
    (low_iff M p).trans (WO_iff B.ar.model q)


theorem low : Tagged.T 0 ⊆ S := Set.subset_union_left
theorem level (Q : Declared.Order) (p : derives (Tagged.T 0) Q) : derives S Q :=
  Derives.mono p low

open Local
open SetTree (Term)

def stepCtx (M : ThreeSort.Model) := (null M Unit).upF.upR.upR.upR
def Step (P : M.F → M.R → M.R → M.R → Prop) : Prop :=
  Simple (stepCtx M) (fun u => P u.1.1.1.2 u.1.2 u.1.1.2 u.2)

variable {P : M.F → M.R → M.R → M.R → Prop}

theorem step (h : ∀ {X} {Γ : Ctx M X} (f i e x), Term Γ.fam f → Term Γ.real i →
    Term Γ.real e → Term Γ.real x → Simple Γ (fun z => P (f z) (i z) (e z) (x z))) : Step P :=
  h _ _ _ _
    ((Local.Map.upR _).fam ((Local.Map.upR _).fam ((Local.Map.upR _).fam
      (show Term (null M Unit).upF.fam Prod.snd from .inl (.inl rfl)))))
    ((Local.Map.upR (null M Unit).upF.upR.upR).real (.inl (.inl rfl)))
    ((Local.Map.upR (null M Unit).upF.upR.upR).real ((Local.Map.upR (null M Unit).upF.upR).real (.inl (.inl rfl)))) (.inl (.inl rfl))

theorem pull_bind (r : ThreeSort.Env M) (u : ℕ → ℕ) (x : M.R) :
    (r.bind .real x).pullR (ThreeSort.Env.lift u)=(r.pullR u).bind .real x := by
  have a : cons r.r x ∘ ThreeSort.Env.lift u=cons (r.r ∘ u) x := by
    funext i;cases i <;> rfl
  simp [ThreeSort.Env.pullR,ThreeSort.Env.bind,a]

theorem Step.code (h : Step P) :
    ∃ p : Low, ∃ σ : ThreeSort.Env M, ∀ F I E x, p.eval (input σ I E x F) ↔ P F I E x := by
  obtain ⟨a,v,b,t⟩ := Code.low_iff.mp h
  obtain ⟨d,v₁,b₁,e₁⟩ := bindR b
  obtain ⟨c,v₂,b₂,e₂⟩ := bindR b₁
  obtain ⟨j,v₃,b₃,e₃⟩ := bindR b₂
  obtain ⟨u,v₄,_,e₄⟩ := bindF b₃
  refine ⟨(((a.renameR d).renameR (ThreeSort.Env.lift c)).renameR (ThreeSort.Env.lift (ThreeSort.Env.lift j))).rename u,v₄ (),fun F I E x => ?_⟩
  rw [Low.rename_eval,Low.renameR_eval,Low.renameR_eval,Low.renameR_eval]
  unfold input
  change a.eval (((((((((v₄ ()).top F).pull u).bind .real E).bind .real I).bind .real x).pullR (ThreeSort.Env.lift (ThreeSort.Env.lift j))).pullR (ThreeSort.Env.lift c)).pullR d) ↔ _
  rw [pull_bind,pull_bind,pull_bind]
  rw [e₄,e₃,e₂,e₁]
  exact t (((((),F),E),I),x)

theorem Scheme.solve {B : Ground M} (h : Scheme B) (p : Step P) :
    ∃ F : M.F, ∀ I E : M.R, Weak.Clock B I E → ∃ G, Restricts B F I E G ∧
      ∀ x, Bit B F I E x ↔ P G I E x := by
  obtain ⟨a,σ,t⟩ := p.code
  obtain ⟨F,s⟩ := h a σ
  refine ⟨F,fun I E e => ?_⟩
  obtain ⟨G,r,v⟩ := s _ _ e
  exact ⟨G,r,fun x => (v x).trans (t _ _ _ _)⟩

#print axioms strong_wo
#print axioms Step.code
#print axioms Scheme.solve

end GapStudy.GapNext.Strong

