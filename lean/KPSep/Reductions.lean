import KPSep.Append

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


theorem someF {R : X → U → Prop} (p : FO V (up Γ id) (fun z => R z.1 z.2)) :
    FO V Γ (fun x => ∃ y, R x y) := p.some

theorem allF {R : X → U → Prop} (p : FO V (up Γ id) (fun z => R z.1 z.2)) :
    FO V Γ (fun x => ∀ y, R x y) := p.all

theorem E1.start {R : Process V} (l : Term Γ f) :
    E1 V Γ (fun y => R.start (f y)) := R.root.comp (one_map l)
theorem E1.move {R : Process V} (l : Term Γ f) (r : Term Γ g) :
    E1 V Γ (fun y => R.next (f y) (g y)) := R.rule.read l r

open Lean Meta Elab Tactic in
elab "e1_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  if t.isAppOf ``E1 then
    let v := t.appArg!.consumeMData.headBeta
    let e := if v.isLambda then v.bindingBody!.consumeMData.headBeta else v
    let r := e.getAppFn.constName?.getD .anonymous
    let n :=
      if e.isForall then
        if e.bindingBody!.hasLooseBVar 0 then ``E1.below_all else ``E1.implied
      else if r == ``Exists then
        let u := e.appArg!.consumeMData.headBeta
        let x := if u.isLambda then u.bindingBody!.consumeMData.headBeta else u
        if x.isAppOf ``And && x.appFn!.appArg!.isAppOf ``Reduct.Mem then ``E1.below_some
        else ``E1.exists'
      else if r == ``And then ``E1.and
      else if r == ``Or then ``E1.or
      else if r == ``Process.start then ``E1.start
      else if r == ``Process.next then ``E1.move
      else if r.isAnonymous then ``E1.bounded
      else Lean.Name.str `GapStudy.Separation ("e1_" ++ r.getString!)
    let k := if (← getEnv).contains n then n else ``E1.bounded
    liftMetaTactic fun g => do g.apply (← mkConstWithFreshMVarLevels k)
  else if t.isAppOf ``KP then
    evalTactic (← `(tactic| assumption))
  else
    evalTactic (← `(tactic| kp_step))

macro "e1_form" : tactic => `(tactic| repeat' e1_step)

end
end GapStudy.Separation
