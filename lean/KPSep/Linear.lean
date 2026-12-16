import KPSep.Delta

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! A strict class order whose predecessor sets have indicated
bounds. The two examples below are the ordinal-indexed appearance
stages and a set-sized order on an ordinal subdomain. -/
structure Chain (V : Relation U) where
  node : U → Prop
  lt : U → U → Prop
  box : U → U
  nodes : D1 V {id} node
  defined : D1 V (up {id} id) (fun z : U × U => lt z.1 z.2)
  term : Term {id} box
  domain : ∀ ⦃x y⦄, lt x y → node x ∧ node y
  bound : ∀ ⦃x y⦄, lt x y → Mem V x (box y)
  trans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z
  irrefl : ∀ x, ¬lt x x
  line : ∀ ⦃x y⦄, node x → node y → lt x y ∨ x=y ∨ lt y x

variable {D : Chain V}

theorem chain_node (D : Chain V) (x : Term Γ f) :
    D1 V Γ (fun z => D.node (f z)) := D.nodes.comp (one_map x)

theorem chain_lt (D : Chain V) (x : Term Γ f) (y : Term Γ g) :
    D1 V Γ (fun z => D.lt (f z) (g z)) := D.defined.comp (add_map (one_map x) y)

theorem chain_box (D : Chain V) (x : Term Γ f) :
    Term Γ (fun z => D.box (f z)) := (one_map x).term D.term

open Lean Meta Elab Tactic in
elab "d1_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  if t.isAppOf ``D1 then
    let v := t.appArg!.consumeMData.headBeta
    let e := if v.isLambda then v.bindingBody!.consumeMData.headBeta else v
    let r := e.getAppFn.constName?.getD .anonymous
    let n :=
      if e.isForall then
        if e.bindingBody!.hasLooseBVar 0 then ``D1.all else ``D1.imp
      else if r == ``Exists then ``D1.some
      else if r == ``And then ``D1.and
      else if r == ``Or then ``D1.or
      else if r == ``Not then ``D1.neg
      else if r == ``Iff then ``D1.iff
      else if r == ``Chain.lt then ``chain_lt
      else if r == ``Chain.node then ``chain_node
      else if r.isAnonymous then ``D1.bounded
      else Lean.Name.str `GapStudy.Separation ("d1_" ++ r.getString!)
    let k := if (← getEnv).contains n then n else ``D1.bounded
    liftMetaTactic fun g => do g.apply (← mkConstWithFreshMVarLevels k)
  else if t.isAppOf ``KP then
    evalTactic (← `(tactic| assumption))
  else
    evalTactic (← `(tactic| first | apply chain_box | kp_step))

macro "d1_form" : tactic => `(tactic| repeat' d1_step)

end
end GapStudy.Separation
