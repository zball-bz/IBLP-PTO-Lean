import ZThree.LabRules

/-! Small proof-term generator for the bounded language. Dispatch
uses the head symbol of the actual predicate or term. The generated
proof is entirely composed of the checked introduction theorems. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Lean Meta Elab Tactic

private def nameOf (t : Lean.Expr) : Lean.Name :=
  t.consumeMData.headBeta.getAppFn.constName?.getD .anonymous

private def takeBody (e : Lean.Expr) (n : ℕ) : Lean.Expr := Id.run do
  let mut x := e.consumeMData.headBeta
  for _ in [:n] do
    if x.isLambda then x := x.bindingBody!.consumeMData.headBeta
  return x

private def byLabel (k : Lean.Name) (n : String) := Lean.Name.str k n

private def boundedLabel (k : Lean.Name) (e : Lean.Expr) (ex : Bool) : Lean.Name := Id.run do
  let b := if ex then takeBody e.appArg! 1 else e.bindingBody!.consumeMData.headBeta
  let l := if ex then
     if b.isAppOf ``And then b.appFn!.appArg! else b
    else if b.isForall then b.bindingDomain! else b
  if l.getAppNumArgs ≥ 2 && l.appFn!.appArg!.consumeMData.isBVar then
    if l.isAppOf ``Obj.mem then return byLabel k (if ex then "someMem" else "allMem")
    if l.isAppOf ``Obj.before then return byLabel k (if ex then "someEarlier" else "allEarlier")
  if k == ``Statement then return if ex then ``Statement.existsNum else ``Statement.allNum
  return if ex then ``Ground.exNum else ``Ground.allNum

private def labRule (k : Lean.Name) (e : Lean.Expr) : Lean.Name := Id.run do
  let n := nameOf e
  let c := if k == ``Rigid then ``Rigid else ``Statement
  let a := if k == ``Rigid then ``Rigid else ``Datum
  if e.isForall then
    if e.bindingBody!.hasLooseBVar 0 then return boundedLabel k e false
    return byLabel c "imp"
  if n == ``Exists then return boundedLabel k e true
  if n == ``And then return byLabel c "and"
  if n == ``Or then return byLabel c "or"
  if n == ``Iff then return byLabel c "iff"
  if n == ``Not then return byLabel c "neg"
  if n == ``Eq || n == ``Ne then
    let t := e.getAppArgs[0]!
    let k' := if t.isAppOf ``Obj || k == ``Rigid then a else ``Numeric
    return byLabel k' (if n == ``Eq then "eq" else "neq")
  match n with
  | ``True => return ``Ground.top
  | ``False => return ``Ground.bottom
  | ``LT.lt => return ``Numeric.lt
  | ``LE.le => return ``Numeric.le
  | ``HAdd.hAdd => return ``Numeric.add
  | ``HSub.hSub => return ``Numeric.sub
  | ``OneY.PairPTO.ACA.Kit.S => return ``Numeric.succ
  | ``OneY.PairPTO.ACA.Kit.zero => return ``Numeric.zero
  | ``Obj.mem => return byLabel a "mem"
  | ``Obj.before => return byLabel a "before"
  | ``At => return byLabel a "entry"
  | ``Here => return ``Datum.here
  | ``Generic.position => return ``Datum.selected
  | ``Generic.marking => return ``Datum.lower
  | ``Obj.pair => return ``Datum.pair
  | ``Lab.top => return ``Datum.top
  | ``omegaObj => return ``Datum.omega
  | ``digit => return ``Numeric.from_digit
  | ``natObj => return ``Numeric.coordinate
  | ``getN => return ``Datum.fetch
  | ``valOf => return ``Datum.val
  | ``fstOf => return ``Datum.first
  | ``sndOf => return ``Datum.second
  | ``Terms.tag => return ``Datum.tag
  | ``OmegaY.PTO.Sentence.num => return ``Numeric.num
  | _ => return byLabel `GapStudy.ThreeSort.Local.Obj.Lab ("cert_" ++ n.getString!)

elab "lab_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let k := nameOf t
  unless [``Statement,``Ground,``Rigid,``Numeric,``Datum].contains k do
    throwError "expected a bounded assertion or data term"
  let e := takeBody t.appArg! (if k == ``Statement then 4 else 1)
  let n := nameOf e
  if n == ``OfNat.ofNat then
    evalTactic (← `(tactic| first | exact Numeric.zero | exact Numeric.one | exact Numeric.num _))
  else
    let rule := if n == .anonymous && !e.isForall then .anonymous else labRule k e
    if !rule.isAnonymous && (← getEnv).contains rule then
      liftMetaTactic fun g => do g.apply (← mkConstWithFreshMVarLevels rule)
    else
      evalTactic (← `(tactic| first
        | assumption
        | exact Datum.snd _ _
        | exact Datum.var (by rfl)
        | (apply Numeric.up; exact fun _ => rfl)
        | (apply Datum.up; exact fun _ => rfl)))

macro "lab_form" : tactic => `(tactic| repeat' lab_step)

end GapStudy.ThreeSort.Local.Obj.Lab
