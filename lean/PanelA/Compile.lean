import PanelA.Names

/-! Tactic for generating first-order definitions. The output is
a proof term formed from the term and formula combinators. -/
namespace GapStudy.ThreeSort.Local.Arith.Moves
open Lean Meta Elab Tactic
open OneY.PairPTO.ACA

private def byHead (n : Lean.Name) : Lean.Name :=
  match n with
  | ``And => ``Def.and
  | ``Or => ``Def.or
  | ``Iff => ``Def.iff
  | ``Not => ``Def.neg
  | ``Exists => ``Def.exists'
  | ``True => ``Def.top
  | ``False => ``Def.bottom
  | ``Eq => ``Arith.Term.eq
  | ``Ne => ``Arith.Term.not_eq
  | ``LT.lt => ``lt_def
  | ``LE.le => ``le_def
  | ``World.pred => ``Arith.Term.rel
  | ``Kit.left => ``Arith.Term.left
  | ``Kit.right => ``Arith.Term.right
  | ``Kit.S => ``Arith.Term.succ
  | ``Kit.zero => ``Arith.Term.zero
  | ``Kit.run => ``Arith.Term.run
  | ``Kit.pair => ``Arith.Term.pair
  | ``HAdd.hAdd => ``add_def
  | ``HSub.hSub => ``sub_def
  | ``HMul.hMul => ``mul_def
  | ``number | ``OmegaY.PTO.Sentence.num => ``Arith.Term.isNum
  | ``lift => ``Arith.Term.lift
  | ``lift₂ => ``Arith.Term.lift₂
  | _ => n.appendAfter "_def"

private def formBody (x : Lean.Expr) : Lean.Expr := Id.run do
  let mut e := x.consumeMData.headBeta
  for _ in [:2] do
    if e.isLambda then e := e.bindingBody!.consumeMData.headBeta
  return e

elab "arith_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOf ``Arith.Term || t.isAppOf ``Arith.Def do
    throwError "expected a numerical term or predicate"
  let e := formBody t.appArg!
  let rule := if e.isForall then
      if e.bindingBody!.hasLooseBVar 0 then ``Def.all' else ``Def.imp
    else byHead (e.getAppFn.constName?.getD Lean.Name.anonymous)
  let sibling := Lean.Name.str `GapStudy.ThreeSort.Local.Arith.Moves (rule.getString!)
  let rule := if (← getEnv).contains rule then rule else sibling
  if e.isAppOf ``OfNat.ofNat then
    evalTactic (← `(tactic| first | exact zero_def | exact one_def | exact Arith.Term.isNum))
  else if (← getEnv).contains rule then
    liftMetaTactic fun g => do
      g.apply (← mkConstWithFreshMVarLevels rule)
  else
    evalTactic (← `(tactic| first
      | assumption
      | exact (Mark.snd _).term
      | (apply premise; exact fun _ _ => rfl)))

macro "route_form" : tactic => `(tactic| repeat' arith_step)
end GapStudy.ThreeSort.Local.Arith.Moves
