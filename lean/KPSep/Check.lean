import KPSep.Sets

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! Checked constructors for the bounded formulas. -/
theorem dVar [Nonempty U] {q : X × U → U}
    (e : ∀ z, q z=q (z.1,Classical.arbitrary U))
    (h : Term Γ (fun x => q (x,Classical.arbitrary U))) :
    Term (up Γ id) q := by
  have t := h.fst id
  exact (funext e).symm ▸ t

theorem dAll {R : X → U → Prop} (t : Term Γ f)
    (p : Def V (up Γ id) (fun z => R z.1 z.2)) :
    Def V Γ (fun x => ∀ y, Mem V y (f x) → R x y) := PacketTower.forall_mem t p

theorem dSome {R : X → U → Prop} (t : Term Γ f)
    (p : Def V (up Γ id) (fun z => R z.1 z.2)) :
    Def V Γ (fun x => ∃ y, Mem V y (f x) ∧ R x y) := PacketTower.exists_mem t p

theorem dNe (l : Term Γ f) (r : Term Γ g) : Def V Γ (fun x => f x≠g x) :=
  (Def.eq l r).neg

open Lean Meta Elab Tactic in
private def rule (e : Lean.Expr) : Lean.Name := Id.run do
  let n := e.getAppFn.constName?.getD .anonymous
  if e.isForall then
    if e.bindingBody!.hasLooseBVar 0 then return ``dAll
    return ``BoundedDef.Def.imp
  if n == ``Exists then return ``dSome
  if n == ``And then return ``BoundedDef.Def.and
  if n == ``Or then return ``BoundedDef.Def.or
  if n == ``Iff then return ``BoundedDef.Def.iff
  if n == ``Not then return ``BoundedDef.Def.neg
  if n == ``Eq then return ``BoundedDef.Def.eq
  if n == ``Ne then return ``dNe
  if n == ``Reduct.Mem then return ``BoundedDef.Def.mem
  if n == ``Graph.Entry then return ``BoundedDef.Def.entry
  if n == ``Graph.Pair then return ``PacketTower.pair
  if n.isAnonymous then return .anonymous
  return Lean.Name.str `GapStudy.Separation ("check_" ++ n.getString!)

open Lean Meta Elab Tactic in
elab "kp_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  if t.isAppOf ``BoundedDef.Term then
    evalTactic (← `(tactic| first
      | assumption | exact BoundedDef.Term.const _ | exact ident
      | exact BoundedDef.Term.snd _ _
      | (apply dVar; exact fun _ => rfl)))
  else
    unless t.isAppOf ``BoundedDef.Def do throwError "expected bounded predicate or variable"
    let arg := t.appArg!.consumeMData.headBeta
    let e := if arg.isLambda then arg.bindingBody!.consumeMData.headBeta else arg
    let r := rule e
    if !r.isAnonymous && (← getEnv).contains r then
      liftMetaTactic fun g => do g.apply (← mkConstWithFreshMVarLevels r)
    else evalTactic (← `(tactic| assumption))

macro "kp_form" : tactic => `(tactic| repeat' kp_step)

end
end GapStudy.Separation
