import GapNext.WeakTheory

/-! Bind one family, one number and one real in a parameterized low predicate.
This is a metatheorem about the finitary scheme, not an extra second-order oracle. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

open Local
open SetTree (Term)
def stepCtx (M : ThreeSort.Model) := ((null M Unit).upF.upN).upR

def Step (P : M.F → M.N → M.R → Prop) : Prop :=
  Simple (stepCtx M) (fun u => P u.1.1.2 u.1.2 u.2)

variable {P : M.F → M.N → M.R → Prop}

theorem step (h : ∀ {X} {Γ : Ctx M X} (f i x),
    Term Γ.fam f → Term Γ.num i → Term Γ.real x →
    Simple Γ (fun z => P (f z) (i z) (x z))) : Step P :=
  h _ _ _ (((Local.Map.upR _).fam ((Local.Map.upN _).fam (show
    Term (null M Unit).upF.fam Prod.snd from .inl (.inl rfl)))))
    ((Local.Map.upR _).num (.inl (.inl rfl))) (.inl (.inl rfl))

theorem Step.code (h : Step P) :
    ∃ p : Low, ∃ σ : ThreeSort.Env M, ∀ F i x, p.eval (input σ i x F) ↔ P F i x := by
  obtain ⟨a,v,b,t⟩ := Code.low_iff.mp h
  obtain ⟨d,v₁,b₁,e₁⟩ := bindR b
  obtain ⟨c,v₂,b₂,e₂⟩ := bindN b₁
  obtain ⟨u,v₃,_,e₃⟩ := bindF b₂
  refine ⟨((a.renameR d).renameN c).rename u,v₃ (),fun F i x => ?_⟩
  rw [Low.rename_eval,Low.renameN_eval,Low.renameR_eval]
  change a.eval (((((((v₃ ()).top F).pull u).bind .num i).pullN c).bind .real x).pullR d) ↔ _
  rw [e₃,e₂,e₁]
  exact t ((((),F),i),x)

theorem Scheme.solve {B : Ground M} {I E : M.R} (h : Scheme B)
    (c : Clock B I E) (p : Step P) :
    ∃ F : M.F, ∀ i, M.lower i I → ∃ G, Restricts B I E F i G ∧
      ∀ x, Bit B F i x ↔ P G i x := by
  obtain ⟨a,σ,t⟩ := p.code
  obtain ⟨F,s⟩ := h I E c a σ
  refine ⟨F,fun i e => ?_⟩
  obtain ⟨G,r,v⟩ := s i e
  exact ⟨G,r,fun x => (v x).trans (t G i x)⟩

#print axioms Step.code
#print axioms Scheme.solve
end GapStudy.GapNext.Weak

