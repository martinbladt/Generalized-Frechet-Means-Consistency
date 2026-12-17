module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Basic

public meta section

open Lean Elab Command Meta

namespace PHI1Paper.Classicalize

/-- The statement `∀ P : Prop, P ∨ ¬ P`. -/
def emType : Expr :=
  .forallE `P (.sort .zero) (mkApp2 (mkConst ``Or) (.bvar 0) (mkApp (mkConst ``Not) (.bvar 0)))
    .default

/-- A proof, by the axiom of choice, of a binder type of the choice-free development. -/
def discharger? (d : Expr) : MetaM (Option Expr) := do
  if d.isForall then
    if ← isDefEq d emType then return some (mkConst ``Classical.em)
    return none
  match d.getAppFn with
  | .const n us =>
    if n == `PhiMeans.ChoiceFree.PHI1.IntegralDomination.PointCC then
      return some (mkApp (mkConst `PHI1Paper.ClassicalChoice.pointCC us) d.appArg!)
    else if n == `PhiMeans.ChoiceFree.PHI1.HasDescriptions then
      return some (mkApp (mkConst `PHI1Paper.ClassicalChoice.hasDescriptions us) d.appArg!)
    else return none
  | _ => return none

partial def loop (nm : Name) (lvls : List Level) (ty : Expr) (args : Array Expr) (count : Nat) :
    MetaM (Expr × Expr × Nat) := do
  match ty with
  | .forallE n d b bi =>
    match ← discharger? d with
    | some pf => loop nm lvls (b.instantiate1 pf) (args.push pf) (count + 1)
    | none =>
      withLocalDecl n bi d fun x => do
        let (t, v, c) ← loop nm lvls (b.instantiate1 x) (args.push x) count
        return (← mkForallFVars #[x] t, ← mkLambdaFVars #[x] v, c)
  | _ => return (ty, mkAppN (mkConst nm lvls) args, count)

/-- Re-derive theorem `nm` as `PHI1Classical.nm`, with every excluded-middle, `PointCC` and
`HasDescriptions` hypothesis supplied by the axiom of choice. Returns the number of
hypotheses removed. -/
def classicalizeConst (nm : Name) : MetaM Nat := do
  let ci ← getConstInfo nm
  unless (← isProp ci.type) do return 0
  let lvls := ci.levelParams.map mkLevelParam
  let (t, v, c) ← loop nm lvls ci.type #[] 0
  if c == 0 then return 0
  let newName := `PHI1Classical ++ nm
  let decl : TheoremVal :=
    { name := newName
      levelParams := ci.levelParams
      type := t
      value := v
      all := [newName] }
  addDecl (.thmDecl decl)
  return c

elab "classicalize " ids:ident+ : command => do
  for id in ids do
    let nm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let c ← liftTermElabM <| classicalizeConst nm
    if c == 0 then
      logWarning m!"classicalize: {nm} has no excluded-middle, PointCC or HasDescriptions hypothesis"
    else
      logInfo m!"classicalize: PHI1Classical.{nm} ({c} hypotheses discharged)"

end PHI1Paper.Classicalize
