import YNext.MultiCode

/-! Dispatch the additional tests on vector prices and labels.
The original arithmetic formula rules are reused unchanged. -/
namespace YNext.Inside.Language.Multi
open Lean Meta Elab Tactic
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Def Eval)

private def headName (e : Lean.Expr) : Lean.Name :=
  e.consumeMData.headBeta.getAppFn.constName?.getD .anonymous

private def multiBinary (e : Lean.Expr) : Lean.Name :=
  let t := e.getAppArgs[0]?.getD e
  let n := headName e
  let l := `YNext.Inside.Language.Multi
  if t.isAppOf ``Moment || t.isAppOf `YNext.Inside.Language.Multi.Label then
    l ++ (if n == ``Eq then `same else if n == ``Ne then `neTime
      else if n == ``LT.lt then `ltTime else `leTime)
  else if t.isAppOf ``Key then
    l ++ (if n == ``Eq then `eqKey else if n == ``Ne then `neKey
      else if n == ``LT.lt then `ltKey else `leKey)
  else if t.isAppOf ``Price then
    l ++ (if n == ``Eq then `eqPrice else if n == ``Ne then `nePrice
      else if n == ``LT.lt then `ltPrice else `lePrice)
  else .anonymous

private def multiRule (e : Lean.Expr) : Lean.Name :=
  let n := headName e
  match n with
  | ``Eq | ``Ne | ``LT.lt | ``LE.le => multiBinary e
  | ``Moment.owner => ``Seen.owner
  | ``Moment.digit => ``Seen.digit
  | ``packet => ``send
  | ``tag => ``recover
  | _ =>
    if n.isAnonymous then .anonymous else
    let j := if (`GapStudy.ThreeSort.Local.Arith).isPrefixOf n then "arith_" else "view_"
    Lean.Name.str `YNext.Inside.Language.Multi (j ++ n.getString!)

elab "vector_step" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  unless t.isApp do throwError "expected a predicate application"
  let k := headName t
  let p := t.appArg!.consumeMData.headBeta
  let e := if p.isLambda then p.bindingBody!.consumeMData.headBeta else mkApp p (mkBVar 0)
  let rule := if p.isLambda && !e.hasLooseBVar 0 then
      match k with
      | ``Seen => ``Seen.fixed
      | ``ReadPrice => ``ReadPrice.fixed
      | ``ReadKey => ``ReadKey.fixed
      | _ => .anonymous
    else multiRule e
  if !rule.isAnonymous && (← getEnv).contains rule then
    liftMetaTactic fun g => do g.apply (← mkConstWithFreshMVarLevels rule)
  else if k == ``Seen || k == ``ReadKey || k == ``ReadPrice then
    evalTactic (← `(tactic| first | assumption | (apply liftM; exact fun _ => rfl)))
  else
    evalTactic (← `(tactic| inside_step))

macro "vector_form" : tactic => `(tactic| repeat' vector_step)
end YNext.Inside.Language.Multi
