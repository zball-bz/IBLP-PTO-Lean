import KPLevels.FirstUpper

/-! A direct implementation of the arbitrary-clock schema for
any step whose family and two real arguments are uniformly low. -/
namespace GapStudy.RealClock
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open GapStudy.GapNext
noncomputable section
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}
open Local
open OmegaY.PTO.Gap.SetTree (Term)

def stepCtx (M : ThreeSort.Model) := (null M Unit).upF.upR.upR

def Step (P : M.F → M.R → M.R → Prop) :=
  Simple (stepCtx M) (fun z => P z.1.1.2 z.1.2 z.2)

variable {P : M.F → M.R → M.R → Prop}

theorem make_step (h : ∀ {X} {Γ : Local.Ctx M X} (F i x),
    Term Γ.fam F → Term Γ.real i → Term Γ.real x →
      Simple Γ (fun z => P (F z) (i z) (x z))) : Step P :=
  h _ _ _ ((Local.Map.upR _).fam ((Local.Map.upR _).fam
    (show Term (null M Unit).upF.fam Prod.snd from .inl (.inl rfl))))
    ((Local.Map.upR _).real (show Term (null M Unit).upF.upR.real Prod.snd from .inl (.inl rfl)))
    (.inl (.inl rfl))

theorem Step.code (d : Step P) :
    ∃p : Low, ∃ρ : ThreeSort.Env M, ∀F i x, p.eval (input ρ i x F) ↔ P F i x := by
  obtain ⟨p,v,h,t⟩ := Code.low_iff.mp d
  obtain ⟨a,u,k,e⟩ := bindR h
  obtain ⟨b,q,j,f⟩ := bindR k
  obtain ⟨c,r,_,g⟩ := bindF j
  refine ⟨((p.renameR a).renameR (ThreeSort.Env.lift b)).rename c,r (),?_⟩
  intro F i x
  rw [Low.rename_eval,Low.renameR_eval,Low.renameR_eval]
  unfold input
  change p.eval (((((((r ()).top F).pull c).bind .real i).bind .real x).pullR
    (ThreeSort.Env.lift b)).pullR a) ↔ _
  rw [g,Strong.pull_bind,f,e]
  exact t ((((),F),i),x)

theorem Scheme.solve {B : Local.Ground M} (h : Scheme B) {I E : M.F}
    (k : Clock B I E) (d : Step P) :
    ∃F, ∀i, M.upper i I → ∃G, Restricts B I E F i G ∧ ∀x, B.edge F i x ↔ P G i x := by
  obtain ⟨p,ρ,r⟩ := d.code
  obtain ⟨F,e⟩ := h _ _ k p ρ
  refine ⟨F,fun i m => ?_⟩
  obtain ⟨G,s,u⟩ := e _ m
  exact ⟨G,s,fun x => (u x).trans (r G i x)⟩

theorem Restricts.read {B : Local.Ground M} {I E F G : M.F} {i j x : M.R}
    (e : Restricts B I E F i G) :
    B.edge G j x ↔ B.edge F j x ∧ M.upper j I ∧ B.edge E j i := by
  refine (e _).trans (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨k,m,n,y,q⟩
    obtain ⟨rfl,rfl⟩ := B.pair_eq q
    exact ⟨m,n⟩
  exact fun h => ⟨_,h.1,h.2,_,rfl⟩

#print axioms Scheme.solve
end
end GapStudy.RealClock
