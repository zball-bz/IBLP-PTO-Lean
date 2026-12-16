import YNext.Features

/-! Generate proofs by applying our introduction rules. The elaborator
uses only dispatch and metavariable unification. -/
namespace YNext.Inside.Language
open Lean Meta Elab Tactic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Def Eval)
open Clock (Moment Seen)
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct

private def headName (e : Lean.Expr) : Lean.Name :=
  e.consumeMData.headBeta.getAppFn.constName?.getD .anonymous

private def oldKind (x : Lean.Expr) : Bool :=
  let k := headName x
  k == ``Case.O || k == ``Old

private def axisKind (x : Lean.Expr) : Bool :=
  let k := headName x
  k == ``Clock.Ord || k == ``Canonical.Axis

private def binderRule (x : Lean.Expr) (ex : Bool) : Lean.Name :=
  if oldKind x then if ex then ``someO else ``everyO
  else if axisKind x then if ex then ``someA else ``everyA
  else if ex then ``someN else ``everyN

private def binaryRule (e : Lean.Expr) : Lean.Name :=
  let t := e.getAppArgs[0]?.getD e
  let n := headName e
  let l := `YNext.Inside.Language
  if t.isAppOf ``Fin then
    l ++ (if n == ``Eq then `eqFin else if n == ``Ne then `neFin
      else if n == ``LT.lt then `ltFin else `leFin)
  else if t.isAppOf ``Moment || t.isAppOf `YNext.Inside.Language.Label then
    l ++ (if n == ``Eq then `same else if n == ``Ne then `neTime
      else if n == ``LT.lt then `ltTime else `leTime)
  else if n == ``Eq then
    if oldKind t then ``equal
    else if axisKind t then ``Eval.axis_eq
    else if t.isAppOf ``Moment then ``same
    else ``Eval.num_eq
  else if n == ``Ne then
    if oldKind t then ``One else if axisKind t then ``Ane else ``Nne
  else if n == ``LT.lt then if axisKind t then ``Eval.axis_lt else ``Nlt
  else if axisKind t then ``Ale else ``Nle

private def lookupRule (e : Lean.Expr) : Lean.Name := Id.run do
  if e.isForall then
    if e.bindingBody!.hasLooseBVar 0 then return binderRule e.bindingDomain! false
    return ``Def.imp
  let n := headName e
  match n with
  | ``Exists =>
    if h : 0<e.getAppArgs.size then return binderRule (e.getAppArgs[0]) true
    return .anonymous
  | ``And => return ``Def.and
  | ``Or => return ``Def.or
  | ``Iff => return ``Def.iff
  | ``Not => return ``Def.neg
  | ``Eq | ``Ne | ``LT.lt | ``LE.le => return binaryRule e
  | ``Mem => return ``member
  | ``Graph.Entry => return ``entry
  | ``Graph.Pair => return ``pair_at
  | ``Moment.Lt => return ``Seen.before
  | ``Moment.owner => return ``Seen.owner
  | ``Moment.digit => return ``Seen.digit
  | ``packet => return ``send
  | ``tag => return ``recover
  | ``asOrd => return ``readOrd
  | ``ordCode => return ``code_ord
  | ``box => return ``code_box
  | ``fst => return ``code_fst
  | ``snd => return ``code_snd
  | ``natAt => return ``code_index
  | ``atObj => return ``code_at
  | ``Case.number => return ``num_at
  | ``asNum => return ``code_num
  | ``HAdd.hAdd => return `YNext.Inside.Language.nadd
  | ``HSub.hSub => return `YNext.Inside.Language.nsub
  | ``Kit.S => return ``Nnext
  | ``Case.Table.good => return ``taught
  | _ =>
    if n.isAnonymous then return .anonymous
    let j := if (`GapStudy.ThreeSort.Local.Arith).isPrefixOf n then "arith_" else "view_"
    return Lean.Name.str `YNext.Inside.Language (j ++ n.getString!)

private def constantRule (k : Lean.Name) : Lean.Name :=
  match k with
  | ``Def => ``Def.constProp
  | ``Number | ``Local.Calc => ``num_const
  | ``Object => ``object_const
  | ``Place | ``Local.Point => ``Eval.constAxis
  | ``Seen => ``Seen.fixed
  | `YNext.Inside.Language.ReadFin => `YNext.Inside.Language.ReadFin.fixed
  | _ => .anonymous

elab "inside_step" : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta.consumeMData
  let k := headName t
  unless [``Def,``Number,``Object,``Place,``Seen,``Local.Calc,``Local.Point,``Eval,`YNext.Inside.Language.ReadFin].contains k do
    throwError "expected a readable bounded term or assertion"
  unless t.isApp do throwError "expected a predicate application"
  let p := t.appArg!.consumeMData.headBeta
  let e := if p.isLambda then p.bindingBody!.consumeMData.headBeta else mkApp p (mkBVar 0)
  let rule := if p.isLambda && !e.hasLooseBVar 0 then constantRule k
    else lookupRule e
  if !rule.isAnonymous && (← getEnv).contains rule then
    liftMetaTactic fun g => do g.apply (← mkConstWithFreshMVarLevels rule)
  else
    evalTactic (← `(tactic| first
      | assumption
      | exact hereN _ _
      | exact hereO _ _
      | exact hereA _ _
      | (apply liftN; exact fun _ => rfl)
      | (apply liftO; exact fun _ => rfl)
      | (apply liftA; exact fun _ => rfl)
      | (apply liftM; exact fun _ => rfl)))

macro "inside_form" : tactic => `(tactic| repeat' inside_step)

end YNext.Inside.Language

