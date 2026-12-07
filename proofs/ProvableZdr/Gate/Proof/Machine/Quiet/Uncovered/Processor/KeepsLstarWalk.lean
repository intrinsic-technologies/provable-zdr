import Lean
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsLstar
import X86.Helpers.Step
import X86.Helpers.Fetch_And_Execute
import X86.Helpers.Decode_Legacy_0
import X86.Helpers.Decode_Legacy_1
import X86.Helpers.Handle_Exception
import X86.Helpers.Handle_Asynchronous_Event
import X86.Helpers.Check_Debug_Traps

/-! # Automated `IA32_LSTAR` preservation proof generator for generated `X86` definitions

Defines `#keeps_lstar c` and the `keeps_lstar` tactic, walking the elaborated body of a
generated `X86` definition and registering a kernel-checked `Keeps` / `PKeeps` theorem under
`ProvableZdr.Gate.Proof.Census.KeepsLstar.Thm.<c>`. -/

namespace ProvableZdr.Gate.Proof.Census.KeepsLstar.Walk

open Lean Meta Elab Command
open ProvableZdr.Gate.Proof.Census.KeepsLstar

structure MInfo where
  isPartial : Bool
  eps : Expr
  sig : Expr
  alpha : Expr

def stateArg? (S : Expr) : Option Expr :=
  if S.isAppOfArity ``X86.State 1 then some S.appArg! else none

def errArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``X86.Runtime.Error 1 then some e.appArg! else none

/-- Recursion fuel of the walkers below: every recursive call spends one unit, so this bounds
the recursion depth. It is far above any depth a walk reaches; on exhaustion the walker
throws. -/
def walkFuel : Nat := 1000000

def monadInfo? (ty : Expr) (fuel : Nat := walkFuel) : MetaM (Option MInfo) := do
  let fuel + 1 := fuel | throwError "monadInfo?: fuel exhausted"
  let ty := (← instantiateMVars ty).consumeMData
  let direct (p : Bool) (args : Array Expr) : MetaM (Option MInfo) := do
    let some σ := stateArg? args[1]! <|> stateArg? (← whnfR args[1]!) | return none
    return some ⟨p, args[0]!, σ, args[2]!⟩
  if ty.isAppOfArity ``X86.Runtime.SpecM 3 then return ← direct false ty.getAppArgs
  if ty.isAppOfArity ``X86.Runtime.PartialSpecM 3 then return ← direct true ty.getAppArgs
  if ty.isAppOfArity ``LinuxUserProofs.Generated.M 3 then
    let a := ty.getAppArgs
    return some ⟨false, a[0]!, a[1]!, a[2]!⟩
  if ty.isAppOfArity ``LinuxUserProofs.Generated.PM 3 then
    let a := ty.getAppArgs
    return some ⟨true, a[0]!, a[1]!, a[2]!⟩
  if ty.isAppOfArity ``ExceptT 3 then
    let a := ty.getAppArgs
    let some ε := errArg? a[0]! | return none
    let m := a[1]!
    if m.isAppOfArity ``StateT 2 then
      let some σ := stateArg? (m.getArg! 0) | return none
      let inner := m.getArg! 1
      if inner.isConstOf ``Id then return some ⟨false, ε, σ, a[2]!⟩
      if inner.isConstOf ``Option then return some ⟨true, ε, σ, a[2]!⟩
      return none
    if m.isAppOfArity ``StateM 1 then
      let some σ := stateArg? m.appArg! | return none
      return some ⟨false, ε, σ, a[2]!⟩
    return none
  let ty' ← whnfR ty
  if ty' == ty then return none
  monadInfo? (fuel := fuel) ty'
termination_by structural fuel

def monadType (mi : MInfo) : Expr :=
  let st := mkApp (mkConst ``X86.State) mi.sig
  mkApp3 (mkConst (if mi.isPartial then ``X86.Runtime.PartialSpecM else ``X86.Runtime.SpecM))
    mi.eps st mi.alpha

def keepsConst (mi : MInfo) : Name :=
  if mi.isPartial then ``PKeeps else ``Keeps

def keepsType (mi : MInfo) (x : Expr) : Expr :=
  mkApp4 (mkConst (keepsConst mi)) mi.eps mi.sig mi.alpha x

def stateType (σ : Expr) : Expr := mkApp (mkConst ``X86.State) σ

def thmName (c : Name) : Name := `ProvableZdr.Gate.Proof.Census.KeepsLstar.Thm ++ c

structure HookHyp where
  proj : Name
  hyp : Expr

structure LemInfo where
  name : Name
  numParams : Nat
  hooks : Array (Nat × Array Name)
  deriving Inhabited

structure Ctx where
  hooks : Std.HashMap FVarId (Array HookHyp) := {}
  jps : Std.HashMap FVarId Expr := {}
  selfFix : Option (Name × Expr) := none
  depth : Nat := 0
  baseName : Name := .anonymous
  levelParams : List Name := []

initialize thmCache : IO.Ref (Std.HashMap Name LemInfo) ← IO.mkRef {}
initialize auxCounter : IO.Ref Nat ← IO.mkRef 0

def isCompoundNode (x : Expr) : Bool :=
  let x := x.consumeMData
  match x with
  | .letE .. => true
  | .app .. =>
    if let .const c _ := x.getAppFn then
      c == ``Bind.bind || c == ``SeqRight.seqRight || c == ``SeqLeft.seqLeft ||
      c == ``ite || c == ``dite || c == ``cond ||
      c == ``MonadExcept.tryCatch || c == ``MonadExceptOf.tryCatch || c == ``tryCatchThe
    else false
  | _ => false

def peelForall (ty : Expr) (ys : Array Expr) (i : Nat) : MetaM (Option Expr) := do
  if h : i < ys.size then
    let ty ← whnfR ty
    match ty with
    | .forallE _ _ b _ => peelForall (b.instantiate1 ys[i]) ys (i + 1)
    | _ => return none
  else
    return some ty
termination_by ys.size - i

def hookFields (inst : Expr) : MetaM (Array (Name × Expr)) := do
  let ty ← whnfR (← inferType inst)
  let some C := ty.getAppFn.constName? | return #[]
  if C == ``X86.Accelerate then return #[]
  let env ← getEnv
  let some info := getStructureInfo? env C | return #[]
  let mut out := #[]
  for f in info.fieldNames do
    let proj := C ++ f
    unless env.contains proj do continue
    let lvls := ty.getAppFn.constLevels!
    let projE := mkAppN (mkConst proj lvls) (ty.getAppArgs.push inst)
    let pty ← inferType projE
    let isComp ← forallTelescope pty fun _ res => do
      return (← monadInfo? res).isSome
    if isComp then out := out.push (proj, projE)
  return out

def hookHypType (proj : Name) (projE : Expr) : MetaM (Name × Expr) := do
  let pty ← inferType projE
  forallTelescope pty fun xs res => do
    let some mi ← monadInfo? res | throwError "hookHypType: not a computation {proj}"
    let x := mkAppN projE xs
    return (proj, ← mkForallFVars xs (keepsType mi x))

def alwaysUnfold : List Name := [
  ``X86.Runtime.assert, ``X86.Runtime.assertWithProof, ``X86.Runtime.invalidOperands,
  ``X86.Runtime.endExecution, ``X86.Runtime.externalFailure, ``X86.Runtime.print,
  ``X86.Runtime.traceEvent, ``X86.Runtime.guardedBool,
  ``X86.Runtime.liftNoSourceException, ``X86.Runtime.liftPartialNoSourceException,
  ``X86.Runtime.Array.get, ``X86.Runtime.Array.set
]

def isCacheableDef (c : Name) : MetaM (Option Nat) := do
  unless (`X86).isPrefixOf c do return none
  if (`X86.Runtime).isPrefixOf c then return none
  if (`X86.Machine).isPrefixOf c then return none
  if alwaysUnfold.contains c then return none
  let env ← getEnv
  if env.isProjectionFn c || isMatcherCore env c || isAuxRecursor env c || c == ``X86.UNSPECIFIED then return none
  let some info := env.find? c | return none
  let .defnInfo _ := info | return none
  forallTelescope info.type fun xs res => do
    if (← monadInfo? res).isSome then return some xs.size
    return none

/-- First-order pattern match for matcher equation LHS. -/
def foMatch (pat tgt : Expr) (fuel : Nat := walkFuel) : MetaM Bool := do
  let fuel + 1 := fuel | throwError "foMatch: fuel exhausted"
  let pat := pat.consumeMData
  let tgt := tgt.consumeMData
  if pat.isMVar then
    let mvarId := pat.mvarId!
    if ← mvarId.isAssigned then
      return ← isDefEq pat tgt
    mvarId.assign tgt
    return true
  match pat, tgt with
  | .app f1 a1, .app f2 a2 =>
    if ← foMatch (fuel := fuel) f1 f2 then foMatch (fuel := fuel) a1 a2 else return false
  | .lam _ _ _b1 _, .lam _ _ _b2 _ =>
    if ← isDefEq pat tgt then return true else return false
  | _, _ => isDefEq pat tgt
termination_by structural fuel

/-- Prove `∀ s, (f s).IA32_LSTAR = s.IA32_LSTAR`. -/
def proveLstarUpdate (σ f : Expr) : MetaM Expr := do
  let st := stateType σ
  withLocalDecl `s .default st fun s => do
    let fs := (mkApp f s).headBeta
    let lstarFs := mkApp2 (mkConst ``X86.State.IA32_LSTAR) σ fs
    let lstarS := mkApp2 (mkConst ``X86.State.IA32_LSTAR) σ s
    if ← isDefEq lstarFs lstarS then
      return ← mkLambdaFVars #[s] (← mkEqRefl lstarS)
    throwError "modify changes IA32_LSTAR: {← ppExpr fs}"

/-- Check whether `x` leaves the state untouched definitionally. -/
def tryConstLeaf (mi : MInfo) (x : Expr) : MetaM (Option Expr) := do
  let st := stateType mi.sig
  if !mi.isPartial then
    let ok ← withLocalDecl `s .default st fun s => do
      let xs := mkApp x s
      let snd := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero])
        (mkApp2 (mkConst ``Except) (mkApp (mkConst ``X86.Runtime.Error) mi.eps) mi.alpha) st xs
      isDefEq snd s
    if ok then
      let h ← withLocalDecl `s .default st fun s => do
        let eq ← mkEqRefl s
        mkLambdaFVars #[s] eq
      return some (mkAppN (mkConst ``keeps_of_snd_eq) #[mi.eps, mi.sig, mi.alpha, x, h])
    return none
  else
    return none

def unfoldProjInst? (x : Expr) : MetaM (Option Expr) := do
  let fn := x.getAppFn
  let .proj S i s := fn | return none
  let s' ← whnfR s
  if s'.isAppOf (S ++ `mk) then
    let some info := getStructureInfo? (← getEnv) S | return none
    let nParams := info.fieldNames.size
    let sArgs := s'.getAppArgs
    let base := sArgs.size - nParams
    if base + i < sArgs.size then
      return some (mkAppN sArgs[base + i]! x.getAppArgs).headBeta
  return none

def finiteEnumCtors? (ty : Expr) : MetaM (Option (Name × Array Name)) := do
  let ty ← whnfR ty
  let some I := ty.constName? | return none
  let env ← getEnv
  let some (.inductInfo indVal) := env.find? I | return none
  unless indVal.levelParams.isEmpty && indVal.numParams == 0 && indVal.numIndices == 0 do return none
  unless indVal.ctors.length > 0 && indVal.ctors.length ≤ 16 do return none
  for ctor in indVal.ctors do
    let some (.ctorInfo cinfo) := env.find? ctor | return none
    unless cinfo.numFields == 0 do return none
  return some (I, indVal.ctors.toArray)

mutual

def walk (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walk: fuel exhausted"
  let x := x.consumeMData
  if ctx.depth ≥ 10 && ctx.selfFix.isNone && ctx.baseName != .anonymous && isCompoundNode x then
    return ← extractAux (fuel := fuel) ctx mi x
  walkCore (fuel := fuel) ctx mi x
termination_by structural fuel

def extractAux (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "extractAux: fuel exhausted"
  let pf ← walkCore (fuel := fuel) { ctx with depth := 0 } mi x
  let goal := keepsType mi x
  let lctx ← getLCtx
  let mut used : Std.HashSet FVarId := {}
  let mut stack : Array Expr := #[goal, pf]
  while !stack.isEmpty do
    let e := stack.back!
    stack := stack.pop
    for fv in (Lean.collectFVars {} e).fvarIds do
      if !used.contains fv then
        if let some decl := lctx.find? fv then
          if !decl.isImplementationDetail then
            used := used.insert fv
            stack := stack.push decl.type
            if let some val := decl.value? then
              stack := stack.push val
  let mut allFVars : Array Expr := #[]
  let mut callArgs : Array Expr := #[]
  for decl in lctx do
    if used.contains decl.fvarId then
      allFVars := allFVars.push decl.toExpr
      if !decl.isLet then
        callArgs := callArgs.push decl.toExpr
  let thmTy ← mkForallFVars allFVars goal
  let thmVal ← mkLambdaFVars allFVars pf
  let idx ← auxCounter.modifyGet fun n => (n, n + 1)
  let auxName := ctx.baseName.appendAfter s!"_chunk_{idx}"
  addDecl <| .thmDecl {
    name := auxName
    levelParams := ctx.levelParams
    type := thmTy
    value := thmVal
  }
  return mkAppN (mkConst auxName (ctx.levelParams.map Level.param)) callArgs
termination_by structural fuel

def walkCore (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkCore: fuel exhausted"
  let x := x.consumeMData
  match x with
  | .letE n ty v b _ => walkLet (fuel := fuel) ctx mi n ty v b
  | .app .. | .const .. | .proj .. => walkApp (fuel := fuel) ctx mi x
  | .fvar fv =>
    if let some pf := ctx.jps[fv]? then return pf
    throwError "free computation variable {x}"
  | _ => throwError "unsupported computation node: {← ppExpr x}"
termination_by structural fuel

def walkLet (ctx : Ctx) (mi : MInfo) (n : Name) (ty v b : Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkLet: fuel exhausted"
  let isComp ← forallTelescope ty fun _ res => do return (← monadInfo? res).isSome
  let ctx1 := { ctx with depth := ctx.depth + 1 }
  withLetDecl n ty v fun fv => do
    if !isComp then
      let pf ← walk (fuel := fuel) ctx1 mi (b.instantiate1 fv)
      mkLetFVars #[fv] pf
    else
      let (hTy, hPf) ← lambdaTelescope v fun ys body => do
        let resTy ← match ← peelForall ty ys 0 with
          | some t => pure t
          | none => inferType body
        let some bmi ← monadInfo? resTy | throwError "join point type"
        let pf ← walk (fuel := fuel) ctx1 bmi body
        return (← mkForallFVars ys (keepsType bmi (mkAppN fv ys)), ← mkLambdaFVars ys pf)
      withLetDecl (n.appendAfter "_keeps") hTy hPf fun hv => do
        let ctx' := { ctx1 with jps := ctx1.jps.insert fv.fvarId! hv }
        let pf ← walk (fuel := fuel) ctx' mi (b.instantiate1 fv)
        mkLetFVars #[fv, hv] pf
termination_by structural fuel

def walkLift (ctx : Ctx) (mi : MInfo) (x inner : Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkLift: fuel exhausted"
  let innerTy0 ← inferType inner
  let innerTy ← whnfR innerTy0
  if innerTy.isAppOfArity ``Except 2 then
    let errTy := innerTy.getArg! 0
    if errTy.isAppOfArity ``X86.Runtime.Error 1 then
      let eArg := errTy.appArg!
      if eArg.isConstOf ``Empty then
        let lem := if mi.isPartial then ``pkeeps_liftExceptEmpty else ``keeps_liftExceptEmpty
        return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, inner]
      else
        let lem := if mi.isPartial then ``pkeeps_liftExcept else ``keeps_liftExcept
        return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, inner]
  if mi.isPartial then
    if innerTy0.isAppOfArity ``X86.Runtime.PartialResult 2 then
      let eArg := innerTy0.getArg! 0
      if eArg.isConstOf ``Empty && !mi.eps.isConstOf ``Empty then
        return mkAppN (mkConst ``pkeeps_liftPartialResultEmpty) #[mi.eps, mi.sig, mi.alpha, inner]
      return mkAppN (mkConst ``pkeeps_liftPartialResult) #[mi.eps, mi.sig, mi.alpha, inner]
    if innerTy.isAppOfArity ``ExceptT 3 && (innerTy.getArg! 1).isConstOf ``Option then
      let errTy := innerTy.getArg! 0
      if errTy.isAppOfArity ``X86.Runtime.Error 1 then
        let eArg := errTy.appArg!
        if eArg.isConstOf ``Empty && !mi.eps.isConstOf ``Empty then
          return mkAppN (mkConst ``pkeeps_liftPartialResultEmpty) #[mi.eps, mi.sig, mi.alpha, inner]
        return mkAppN (mkConst ``pkeeps_liftPartialResult) #[mi.eps, mi.sig, mi.alpha, inner]
  if let some pf ← tryConstLeaf mi x then return pf
  if let some x' ← unfoldDefinition? x then
    return ← walk (fuel := fuel) ctx mi x'.headBeta
  throwError "cannot walk lift: {← ppExpr x}"
termination_by structural fuel

def walkApp (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkApp: fuel exhausted"
  let fn := x.getAppFn
  let args := x.getAppArgs
  match fn with
  | .lam .. => walk (fuel := fuel) ctx mi x.headBeta
  | .mdata _ f => walk (fuel := fuel) ctx mi (mkAppN f args)
  | .fvar fv =>
    if let some pf := ctx.jps[fv]? then return mkAppN pf args
    throwError "unknown local computation {fn}"
  | .const c lvls => walkConst (fuel := fuel) ctx mi x c lvls args
  | .proj S i _ =>
    if (S == ``MonadLiftT || S == ``MonadLift) && i == 0 && args.size ≥ 1 then
      return ← walkLift (fuel := fuel) ctx mi x args.back!
    if let some x' ← unfoldProjInst? x then
      return ← walk (fuel := fuel) ctx mi x'
    throwError "unsupported projection: {← ppExpr x}"
  | _ => throwError "unsupported head: {← ppExpr x}"
termination_by structural fuel

def walkConst (ctx : Ctx) (mi : MInfo) (x : Expr) (c : Name) (lvls : List Level)
    (args : Array Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkConst: fuel exhausted"
  let env ← getEnv
  -- Self recursive call inside fixpoint_induct
  if let some (selfName, ihVar) := ctx.selfFix then
    if c == selfName then
      return mkAppN ihVar args
  -- Bind
  if c == ``Bind.bind && args.size == 6 then
    let α := args[2]!
    let β := args[3]!
    let xa := args[4]!
    let k := args[5]!
    let ctx1 := { ctx with depth := ctx.depth + 1 }
    let px ← walk (fuel := fuel) ctx1 { mi with alpha := α } xa
    let k := if k.isLambda then k else .lam `v α (mkApp k (.bvar 0)) .default
    let .lam kn kt kb _ := k | unreachable!
    let pk ← withLocalDecl kn .default kt fun v => do
      let pf ← walk (fuel := fuel) ctx1 { mi with alpha := β } (kb.instantiate1 v)
      mkLambdaFVars #[v] pf
    let lem := if mi.isPartial then ``pkeeps_bind else ``keeps_bind
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, α, β, xa, k, px, pk]
  -- SeqRight
  if c == ``SeqRight.seqRight && args.size == 6 then
    let α := args[2]!
    let β := args[3]!
    let xa := args[4]!
    let y := args[5]!
    let ctx1 := { ctx with depth := ctx.depth + 1 }
    let px ← walk (fuel := fuel) ctx1 { mi with alpha := α } xa
    let py ← walk (fuel := fuel) ctx1 { mi with alpha := β } (mkApp y (mkConst ``Unit.unit)).headBeta
    let lem := if mi.isPartial then ``pkeeps_seqRight else ``keeps_seqRight
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, α, β, xa, y, px, py]
  -- SeqLeft
  if c == ``SeqLeft.seqLeft && args.size == 6 then
    let α := args[2]!
    let β := args[3]!
    let xa := args[4]!
    let y := args[5]!
    let ctx1 := { ctx with depth := ctx.depth + 1 }
    let px ← walk (fuel := fuel) ctx1 { mi with alpha := α } xa
    let py ← walk (fuel := fuel) ctx1 { mi with alpha := β } (mkApp y (mkConst ``Unit.unit)).headBeta
    let lem := if mi.isPartial then ``pkeeps_seqLeft else ``keeps_seqLeft
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, α, β, xa, y, px, py]
  -- Functor.map
  if c == ``Functor.map && args.size == 6 then
    let α := args[2]!
    let β := args[3]!
    let f := args[4]!
    let xa := args[5]!
    let px ← walk (fuel := fuel) ctx { mi with alpha := α } xa
    let lem := if mi.isPartial then ``pkeeps_map else ``keeps_map
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, α, β, f, xa, px]
  -- Pure
  if c == ``Pure.pure && args.size == 4 then
    let lem := if mi.isPartial then ``pkeeps_pure else ``keeps_pure
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, args[3]!]
  -- Get
  if c == ``get || c == ``getThe || c == ``MonadState.get || c == ``MonadStateOf.get then
    let lem := if mi.isPartial then ``pkeeps_get else ``keeps_get
    return mkAppN (mkConst lem) #[mi.eps, mi.sig]
  -- Throw
  if c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``throwThe then
    let lem := if mi.isPartial then ``pkeeps_throw else ``keeps_throw
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, args.back!]
  -- Modify / ModifyGet
  if c == ``modify && args.size == 4 then
    let f := args[3]!
    let hf ← proveLstarUpdate mi.sig f
    let lem := if mi.isPartial then ``pkeeps_modify else ``keeps_modify
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, f, hf]
  if (c == ``modifyGet || c == ``MonadState.modifyGet || c == ``MonadStateOf.modifyGet) && args.size ≥ 1 then
    let f := args.back!
    let f2 := Expr.lam `s (stateType mi.sig)
      (mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) mi.alpha (stateType mi.sig) (mkApp f (.bvar 0))) .default
    let hf ← proveLstarUpdate mi.sig f2
    let lem := if mi.isPartial then ``pkeeps_modifyGet else ``keeps_modifyGet
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, f, hf]
  -- LiftM
  if c == ``liftM || c == ``MonadLiftT.monadLift || c == ``MonadLift.monadLift then
    return ← walkLift (fuel := fuel) ctx mi x args.back!
  -- TryCatch
  if c == ``MonadExcept.tryCatch || c == ``MonadExceptOf.tryCatch || c == ``tryCatchThe then
    let body := args[args.size - 2]!
    let handler := args[args.size - 1]!
    let ctx1 := { ctx with depth := ctx.depth + 1 }
    let px ← walk (fuel := fuel) ctx1 mi body
    let handler := if handler.isLambda then handler
      else .lam `e (mkApp (mkConst ``X86.Runtime.Error) mi.eps) (mkApp handler (.bvar 0)) .default
    let .lam hn ht hb _ := handler | unreachable!
    let ph ← withLocalDecl hn .default ht fun e => do
      let pf ← walk (fuel := fuel) ctx1 mi (hb.instantiate1 e)
      mkLambdaFVars #[e] pf
    let lem := if mi.isPartial then ``pkeeps_tryCatch else ``keeps_tryCatch
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, body, handler, px, ph]
  -- liftTotal
  if c == ``X86.Runtime.liftTotal && args.size == 4 then
    let px ← walk (fuel := fuel) ctx { mi with isPartial := false } args[3]!
    return mkAppN (mkConst ``pkeeps_liftTotal) #[mi.eps, mi.sig, mi.alpha, args[3]!, px]
  -- ExceptT.adapt
  if c == ``ExceptT.adapt && args.size == 7 then
    let some εin := errArg? args[0]! | throwError "adapt: source error type"
    let px ← walk (fuel := fuel) ctx { mi with eps := εin } args[6]!
    let lem := if mi.isPartial then ``pkeeps_adapt else ``keeps_adapt
    return mkAppN (mkConst lem) #[εin, mi.eps, mi.sig, mi.alpha, args[5]!, args[6]!, px]
  -- ite
  if c == ``ite && args.size == 5 then
    let ctx1 := { ctx with depth := ctx.depth + 1 }
    let d ← whnfD (mkApp2 (mkConst ``Decidable.decide) args[1]! args[2]!)
    if d.isConstOf ``Bool.true then
      let pt ← walk (fuel := fuel) ctx1 mi args[3]!
      let hc := mkApp3 (mkConst ``of_decide_eq_true) args[1]! args[2]!
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      let lem := if mi.isPartial then ``pkeeps_ite_pos else ``keeps_ite_pos
      return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, args[1]!, args[2]!, hc, args[3]!, args[4]!, pt]
    if d.isConstOf ``Bool.false then
      let pe ← walk (fuel := fuel) ctx1 mi args[4]!
      let hc := mkApp3 (mkConst ``of_decide_eq_false) args[1]! args[2]!
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false))
      let lem := if mi.isPartial then ``pkeeps_ite_neg else ``keeps_ite_neg
      return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, args[1]!, args[2]!, hc, args[3]!, args[4]!, pe]
    let pt ← withLocalDecl `hc .default args[1]! fun h => do
      mkLambdaFVars #[h] (← walk (fuel := fuel) ctx1 mi args[3]!)
    let pe ← withLocalDecl `hc .default (mkNot args[1]!) fun h => do
      mkLambdaFVars #[h] (← walk (fuel := fuel) ctx1 mi args[4]!)
    let lem := if mi.isPartial then ``pkeeps_ite else ``keeps_ite
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, args[1]!, args[2]!, args[3]!, args[4]!, pt, pe]
  -- dite
  if c == ``dite && args.size == 5 then
    let ctx1 := { ctx with depth := ctx.depth + 1 }
    let pt ← do
      let .lam n ty b bi := args[3]! | throwError "dite then branch"
      withLocalDecl n bi ty fun h => do
        let pf ← walk (fuel := fuel) ctx1 mi (b.instantiate1 h)
        mkLambdaFVars #[h] pf
    let pe ← do
      let .lam n ty b bi := args[4]! | throwError "dite else branch"
      withLocalDecl n bi ty fun h => do
        let pf ← walk (fuel := fuel) ctx1 mi (b.instantiate1 h)
        mkLambdaFVars #[h] pf
    let lem := if mi.isPartial then ``pkeeps_dite else ``keeps_dite
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, args[1]!, args[2]!, args[3]!, args[4]!, pt, pe]
  -- cond
  if c == ``cond && args.size == 4 then
    let ctx1 := { ctx with depth := ctx.depth + 1 }
    let pt ← walk (fuel := fuel) ctx1 mi args[2]!
    let pe ← walk (fuel := fuel) ctx1 mi args[3]!
    let lem := if mi.isPartial then ``pkeeps_cond else ``keeps_cond
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, args[1]!, args[2]!, args[3]!, pt, pe]
  -- ForIn.forIn
  if c == ``ForIn.forIn && args.size ≥ 3 then
    let xs := args[args.size - 3]!
    let init := args[args.size - 2]!
    let f := args[args.size - 1]!
    let xsTy ← whnfR (← inferType xs)
    let β ← inferType init
    let mb := { mi with alpha := mkApp (mkConst ``ForInStep [Level.zero]) β }
    let f ← if f.isLambda then pure f else etaExpand f
    let .lam n1 t1 b1 _ := f | throwError "forIn body"
    let hf ← withLocalDecl n1 .default t1 fun a => do
      let g := b1.instantiate1 a
      let g ← if g.isLambda then pure g else etaExpand g
      let .lam n2 t2 b2 _ := g | throwError "forIn body 2"
      withLocalDecl n2 .default t2 fun b => do
        let pf ← walk (fuel := fuel) ctx mb (b2.instantiate1 b)
        mkLambdaFVars #[a, b] pf
    if xsTy.isConstOf ``X86.Runtime.PartialLoop && mi.isPartial then
      return mkAppN (mkConst ``pkeeps_forIn_partialLoop) #[mi.eps, mi.sig, β, init, f, hf]
    if xsTy.isConstOf ``Std.Legacy.Range then
      let lem := if mi.isPartial then ``pkeeps_forIn_range else ``keeps_forIn_range
      return mkAppN (mkConst lem) #[mi.eps, mi.sig, β, xs, init, f, hf]
    if xsTy.isAppOfArity ``List 1 then
      let γ := xsTy.appArg!
      let lem := if mi.isPartial then ``pkeeps_forIn_list else ``keeps_forIn_list
      return mkAppN (mkConst lem) #[mi.eps, mi.sig, γ, β, xs, init, f, hf]
  -- X86.accelerated
  if c == ``X86.accelerated && args.size ≥ 3 then
    let α := args[0]!
    let f := args[1]!
    let inst := args[2]!
    let rest := args.extract 3 args.size
    let pfF ← walk (fuel := fuel) ctx mi (mkAppN f rest)
    let g ← mkFreshUserName `g
    let motive := Expr.lam g α (keepsType mi (mkAppN (.bvar 0) rest)) .default
    let eq := mkApp3 (mkConst ``X86.Accelerate.fast_eq) α f inst
    let lvl ← getLevel α
    let cong := mkApp6 (mkConst ``congrArg [lvl, Level.one]) α (mkSort Level.zero)
      (mkApp3 (mkConst ``X86.Accelerate.fast) α f inst) f motive eq
    return mkApp4 (mkConst ``Eq.mpr [Level.zero]) (keepsType mi x) (keepsType mi (mkAppN f rest)) cong pfF
  -- Eq.ndrec
  if c == ``Eq.ndrec && args.size == 6 then
    let px ← walk (fuel := fuel) ctx mi args[3]!
    let lem := if mi.isPartial then ``pkeeps_ndrec else ``keeps_ndrec
    return mkAppN (mkConst lem [lvls.head!])
      #[mi.eps, mi.sig, mi.alpha, args[0]!, args[1]!, args[4]!, args[5]!, args[3]!, px]
  -- X86.UNSPECIFIED
  if c == ``X86.UNSPECIFIED && args.size == 3 then
    return mkAppN (mkConst ``keeps_UNSPECIFIED) #[mi.eps, mi.sig, args[2]!]
  -- Matcher
  if isMatcherCore env c then
    if let ReduceMatcherResult.reduced e ← Meta.reduceMatcher? x then
      return ← walk (fuel := fuel) ctx mi e.headBeta
    return ← walkMatcher (fuel := fuel) ctx mi x
  -- CasesOn
  if isCasesOnRecursor env c then
    let x' ← whnfCore x
    if x' != x && !(x'.getAppFn.constName?.map (isCasesOnRecursor env)).getD false then
      return ← walk (fuel := fuel) ctx mi x'
    return ← walkCasesOn (fuel := fuel) ctx mi x
  -- Stateful hook calls
  for i in [:args.size] do
    if let .fvar fv := args[i]! then
      if let some hs := ctx.hooks[fv]? then
        if let some h := hs.find? (·.proj == c) then
          return mkAppN h.hyp (args.extract (i + 1) args.size)
  -- Cacheable X86 definitions
  if let some n ← isCacheableDef c then
    if args.size == n then
      return ← callCached (fuel := fuel) ctx c lvls args
  -- Try constant-state leaf or unfold
  if let some pf ← tryConstLeaf mi x then return pf
  match ← unfoldDefinition? x with
  | some x' => walk (fuel := fuel) ctx mi x'.headBeta
  | none => throwError "cannot walk {c}: {← ppExpr x}"
termination_by structural fuel

def walkMatcherBv8 (ctx : Ctx) (mi : MInfo) (app : MatcherApp) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkMatcherBv8: fuel exhausted"
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let P := Expr.lam `b bv8
    (keepsType mi (mkAppN (mkConst app.matcherName app.matcherLevels.toList)
      (app.params ++ #[app.motive, .bvar 0] ++ app.alts))) .default
  let rec go (lo width : Nat) (fuel : Nat) : MetaM Expr := do
    let fuel + 1 := fuel | throwError "walkMatcherBv8.go: fuel exhausted"
    if width == 1 then
      let lit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit lo)
      let lhs := mkAppN (mkConst app.matcherName app.matcherLevels.toList)
        (app.params ++ #[app.motive, lit] ++ app.alts)
      let rhs ← match ← Meta.reduceMatcher? lhs with
        | .reduced e => pure e.headBeta
        | _ => throwError "bv8 matcher did not reduce at {lo}: {app.matcherName}"
      let pfRhs ← walk (fuel := fuel) ctx mi rhs
      return mkApp3 (mkConst ``bv8_leaf) P (mkNatLit lo) pfRhs
    else
      let half := width / 2
      let pl ← go lo half fuel
      let pr ← go (lo + half) half fuel
      return mkApp5 (mkConst ``bv8_bisect) P (mkNatLit lo) (mkNatLit half) pl pr
  let allPf ← go 0 256 fuel
  return mkApp3 (mkConst ``bv8_all) P allPf app.discrs[0]!
termination_by structural fuel

def walkMatcherFiniteProd (ctx : Ctx) (mi : MInfo) (app : MatcherApp)
    (I1 : Name) (ctors1 : Array Name) (I2 : Name) (ctors2 : Array Name) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkMatcherFiniteProd: fuel exhausted"
  let A := mkConst I1
  let B := mkConst I2
  let prodTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) A B
  let makeApp (d : Expr) := mkAppN (mkConst app.matcherName app.matcherLevels.toList)
    (app.params ++ #[app.motive, d] ++ app.alts)
  let mkPair (a b : Expr) := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) A B a b
  let prodMotive := Expr.lam `p prodTy (keepsType mi (makeApp (.bvar 0))) .default
  let ctx1 := { ctx with depth := ctx.depth + 1 }
  let mkBranch ← withLocalDecl `a .default A fun a =>
    withLocalDecl `b .default B fun b => do
      let motiveA := Expr.lam `a' A (keepsType mi (makeApp (mkPair (.bvar 0) b))) .default
      let mut aBranches : Array Expr := #[]
      for c1 in ctors1 do
        let c1E := mkConst c1
        let motiveB := Expr.lam `b' B (keepsType mi (makeApp (mkPair c1E (.bvar 0)))) .default
        let mut bBranches : Array Expr := #[]
        for c2 in ctors2 do
          let lhs := makeApp (mkPair c1E (mkConst c2))
          let rhs ← match ← Meta.reduceMatcher? lhs with
            | .reduced e => pure e.headBeta
            | _ => throwError "finite prod matcher did not reduce at ({c1}, {c2}): {app.matcherName}"
          let pfRhs ← walk (fuel := fuel) ctx1 mi rhs
          bBranches := bBranches.push pfRhs
        let bCase := mkAppN (mkConst (I2 ++ `casesOn) [Level.zero]) (#[motiveB, b] ++ bBranches)
        aBranches := aBranches.push bCase
      let aCase := mkAppN (mkConst (I1 ++ `casesOn) [Level.zero]) (#[motiveA, a] ++ aBranches)
      mkLambdaFVars #[a, b] aCase
  return mkAppN (mkConst ``Prod.casesOn [Level.zero, Level.zero, Level.zero])
    #[A, B, prodMotive, app.discrs[0]!, mkBranch]
termination_by structural fuel

def walkMatcherFinitePair (ctx : Ctx) (mi : MInfo) (app : MatcherApp)
    (I1 : Name) (ctors1 : Array Name) (I2 : Name) (ctors2 : Array Name) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkMatcherFinitePair: fuel exhausted"
  let A := mkConst I1
  let B := mkConst I2
  let d1 := app.discrs[0]!
  let d2 := app.discrs[1]!
  let makeApp (a b : Expr) := mkAppN (mkConst app.matcherName app.matcherLevels.toList)
    (app.params ++ #[app.motive, a, b] ++ app.alts)
  let ctx1 := { ctx with depth := ctx.depth + 1 }
  let motiveA := Expr.lam `a' A (keepsType mi (makeApp (.bvar 0) d2)) .default
  let mut aBranches : Array Expr := #[]
  for c1 in ctors1 do
    let c1E := mkConst c1
    let motiveB := Expr.lam `b' B (keepsType mi (makeApp c1E (.bvar 0))) .default
    let mut bBranches : Array Expr := #[]
    for c2 in ctors2 do
      let lhs := makeApp c1E (mkConst c2)
      let rhs ← match ← Meta.reduceMatcher? lhs with
        | .reduced e => pure e.headBeta
        | _ => throwError "finite pair matcher did not reduce at ({c1}, {c2}): {app.matcherName}"
      let pfRhs ← walk (fuel := fuel) ctx1 mi rhs
      bBranches := bBranches.push pfRhs
    let bCase := mkAppN (mkConst (I2 ++ `casesOn) [Level.zero]) (#[motiveB, d2] ++ bBranches)
    aBranches := aBranches.push bCase
  return mkAppN (mkConst (I1 ++ `casesOn) [Level.zero]) (#[motiveA, d1] ++ aBranches)
termination_by structural fuel

def walkMatcher (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkMatcher: fuel exhausted"
  let some app ← matchMatcherApp? x | throwError "not a matcher app"
  unless app.remaining.isEmpty do throwError "matcher with extra arguments"
  if app.toMatcherInfo.overlaps.isEmpty && app.discrInfos.all (·.hName?.isNone) then
    return ← walkCasesOn (fuel := fuel) ctx mi x
  if app.discrInfos.all (·.hName?.isNone) then
    if app.discrs.size == 1 && app.alts.size > 16 then
      let discrTy ← whnfR (← inferType app.discrs[0]!)
      if discrTy.isAppOfArity ``BitVec 1 then
        if ← isDefEq discrTy.appArg! (mkNatLit 8) then
          return ← walkMatcherBv8 (fuel := fuel) ctx mi app
    if app.discrs.size == 1 && app.alts.size ≥ 8 then
      let discrTy ← whnfR (← inferType app.discrs[0]!)
      if discrTy.isAppOfArity ``Prod 2 then
        if let some (I1, ctors1) ← finiteEnumCtors? (discrTy.getArg! 0) then
          if let some (I2, ctors2) ← finiteEnumCtors? (discrTy.getArg! 1) then
            return ← walkMatcherFiniteProd (fuel := fuel) ctx mi app I1 ctors1 I2 ctors2
    if app.discrs.size == 2 && app.alts.size ≥ 8 then
      if let some (I1, ctors1) ← finiteEnumCtors? (← inferType app.discrs[0]!) then
        if let some (I2, ctors2) ← finiteEnumCtors? (← inferType app.discrs[1]!) then
          return ← walkMatcherFinitePair (fuel := fuel) ctx mi app I1 ctors1 I2 ctors2
  let eqns ← Match.getEquationsFor app.matcherName
  let motiveTy ← inferType app.motive
  let motive' ← forallTelescope motiveTy fun ds _ => do
    let inner := mkAppN (mkConst app.matcherName app.matcherLevels.toList)
      (app.params ++ #[app.motive] ++ ds ++ app.alts)
    mkLambdaFVars ds (keepsType mi inner)
  let lvls := match app.uElimPos? with
    | some pos => app.matcherLevels.toList.set pos Level.zero
    | none => app.matcherLevels.toList
  let sp := mkAppN (mkConst eqns.splitterName lvls) (app.params ++ #[motive'] ++ app.discrs)
  let mut altTy ← inferType sp
  let mut altProofs : Array Expr := #[]
  for i in [:app.alts.size] do
    let .forallE _ aty rest _ := altTy | throwError "splitter alternatives"
    let pfi ← forallTelescope aty fun zs target => do
      let target ← whnfR target.headBeta
      let lhs := target.appArg!
      let eqThm ← mkConstWithFreshMVarLevels eqns.eqnNames[i]!
      let (mvs, _, eqTy) ← forallMetaTelescope (← inferType eqThm)
      let some (_, l, rhs) := eqTy.eq? | throwError "matcher equation"
      unless ← foMatch l lhs do
        throwError "matcher equation does not apply: {app.matcherName}"
      let zTys ← zs.mapM inferType
      let mut zIdx := 0
      for mv in mvs do
        if !(← mv.mvarId!.isAssigned) then
          let mty ← inferType mv
          let mut done := false
          if zs.size > 0 then
            for offset in [:zs.size] do
              let idx := (zIdx + offset) % zs.size
              if ← isDefEq zTys[idx]! mty then
                mv.mvarId!.assign zs[idx]!
                zIdx := (idx + 1) % zs.size
                done := true
                break
          unless done do throwError "matcher equation hypothesis"
      let eqPf ← instantiateMVars (mkAppN eqThm mvs)
      let rhs := (← instantiateMVars rhs).headBeta
      let pfRhs ← walk (fuel := fuel) ctx mi rhs
      let keepsF := mkApp3 (mkConst (keepsConst mi)) mi.eps mi.sig mi.alpha
      let mty := monadType mi
      let cong := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) mty (mkSort Level.zero) lhs rhs keepsF eqPf
      let pf := mkApp4 (mkConst ``Eq.mpr [Level.zero]) (mkApp keepsF lhs) (mkApp keepsF rhs) cong pfRhs
      mkLambdaFVars zs pf
    altProofs := altProofs.push pfi
    altTy := rest
  instantiateMVars (mkAppN sp altProofs)
termination_by structural fuel

def walkCasesOn (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkCasesOn: fuel exhausted"
  let some app ← matchMatcherApp? x (alsoCasesOn := true) | throwError "not a casesOn app"
  unless app.remaining.isEmpty do throwError "casesOn with extra arguments"
  let motiveTy ← inferType app.motive
  let motive' ← forallTelescope motiveTy fun ds _ => do
    let inner := mkAppN (mkConst app.matcherName app.matcherLevels.toList)
      (app.params ++ #[app.motive] ++ ds ++ app.alts)
    mkLambdaFVars ds (keepsType mi inner)
  let lvls := match app.uElimPos? with
    | some pos => app.matcherLevels.toList.set pos Level.zero
    | none => app.matcherLevels.toList
  let head := mkAppN (mkConst app.matcherName lvls) (app.params ++ #[motive'] ++ app.discrs)
  let mut altProofs : Array Expr := #[]
  for i in [:app.alts.size] do
    let alt := app.alts[i]!
    let n := app.altNumParams[i]!
    let pfi ← lambdaBoundedTelescope alt n fun zs body => do
      let pf ← walk (fuel := fuel) ctx mi body
      mkLambdaFVars zs pf
    altProofs := altProofs.push pfi
  return mkAppN head altProofs
termination_by structural fuel

def ensureKeeps (c : Name) (fuel : Nat := walkFuel) : MetaM LemInfo := do
  let fuel + 1 := fuel | throwError "ensureKeeps: fuel exhausted"
  if let some info := (← thmCache.get)[c]? then return info
  let name := thmName c
  if let some ci := (← getEnv).find? name then
    let some n ← isCacheableDef c | throwError "cached {c} not cacheable"
    let hooks ← forallTelescope ci.type fun xs _ => do
      let mut out : Array (Nat × Array Name) := #[]
      for i in [:n] do
        let fs ← hookFields xs[i]!
        unless fs.isEmpty do out := out.push (i, fs.map Prod.fst)
      return out
    let info : LemInfo := ⟨name, n, hooks⟩
    thmCache.modify (·.insert c info)
    return info
  let ci ← getConstInfo c
  let .defnInfo dinfo := ci | throwError "{c} is not a definition"
  -- Pre-prove cacheable callees bottom-up at shallow stack depth
  for callee in dinfo.value.getUsedConstants do
    if callee != c then
      if (← isCacheableDef callee).isSome then
        if (← getEnv).find? (thmName callee) |>.isNone then
          discard <| ensureKeeps (fuel := fuel) callee
  let (thmTy, thmVal, nParams, hookSpec) ← try
    forallTelescope dinfo.type fun xs res => do
      let some mi ← monadInfo? res | throwError "{c}: result is not a computation: {← ppExpr res}"
      let mut hookDecls : Array (Name × (Array Expr → MetaM Expr)) := #[]
      let mut hookMap : Array (Nat × Array Name) := #[]
      let mut hookProjMeta : Array (FVarId × Name) := #[]
      for i in [:xs.size] do
        let fs ← hookFields xs[i]!
        unless fs.isEmpty do
          hookMap := hookMap.push (i, fs.map Prod.fst)
          for (proj, projE) in fs do
            let (hn, hty) ← hookHypType proj projE
            hookDecls := hookDecls.push (hn, fun _ => pure hty)
            hookProjMeta := hookProjMeta.push (xs[i]!.fvarId!, proj)
      let declInfos := hookDecls.map fun (hn, f) => (hn, BinderInfo.default, f)
      withLocalDecls declInfos fun hvars => do
        let mut hooks : Std.HashMap FVarId (Array HookHyp) := {}
        for j in [:hvars.size] do
          let (fv, proj) := hookProjMeta[j]!
          let arr := hooks.getD fv #[]
          hooks := hooks.insert fv (arr.push ⟨proj, hvars[j]!⟩)
        let ctx : Ctx := { hooks := hooks, depth := 0, baseName := name, levelParams := dinfo.levelParams }
        let body := (dinfo.value.beta xs).headBeta
        let pf ← walk (fuel := fuel) ctx mi body
        let allVars := xs ++ hvars
        let goal := keepsType mi (mkAppN (mkConst c (dinfo.levelParams.map Level.param)) xs)
        return (← mkForallFVars allVars goal, ← mkLambdaFVars allVars pf, xs.size, hookMap)
  catch e =>
    throwError "while proving {c}: {e.toMessageData}"
  try
    addDecl <| .thmDecl {
      name := name
      levelParams := dinfo.levelParams
      type := thmTy
      value := thmVal
    }
  catch e =>
    throwError "while adding {name}: {e.toMessageData}"
  let info : LemInfo := ⟨name, nParams, hookSpec⟩
  thmCache.modify (·.insert c info)
  return info
termination_by structural fuel

def callCached (ctx : Ctx) (c : Name) (lvls : List Level) (args : Array Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "callCached: fuel exhausted"
  let info ← ensureKeeps (fuel := fuel) c
  let mut hyps := #[]
  for (i, projs) in info.hooks do
    let arg := args[i]!
    let .fvar fv := arg | throwError "{c}: instance argument {i} is not a local variable: {← ppExpr arg}"
    let some hs := ctx.hooks[fv]? | throwError "{c}: no hooks for {← ppExpr arg}"
    for p in projs do
      let some h := hs.find? (·.proj == p) | throwError "{c}: missing hook {p}"
      hyps := hyps.push h.hyp
  return mkAppN (mkConst info.name lvls) (args ++ hyps)
termination_by structural fuel

end

elab "#keeps_lstar " id:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let info ← ensureKeeps c
    logInfo m!"proved {info.name}"

/-- Tactic that proves a `Keeps m` or `PKeeps m` goal by walking `m`, picking up any
local `Keeps`/`PKeeps` hypotheses (including fixpoint induction hypotheses and hook laws). -/
elab "keeps_lstar" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let tgt := tgt.consumeMData
  let (isPartial, eps, sig, alpha, x) ← do
    if tgt.isAppOfArity ``Keeps 4 then
      let a := tgt.getAppArgs
      pure (false, a[0]!, a[1]!, a[2]!, a[3]!)
    else if tgt.isAppOfArity ``PKeeps 4 then
      let a := tgt.getAppArgs
      pure (true, a[0]!, a[1]!, a[2]!, a[3]!)
    else
      throwError "keeps_lstar: expected Keeps or PKeeps goal, got {← ppExpr tgt}"
  let mi : MInfo := ⟨isPartial, eps, sig, alpha⟩
  let lctx ← getLCtx
  let mut hooks : Std.HashMap FVarId (Array HookHyp) := {}
  let mut jps : Std.HashMap FVarId Expr := {}
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let fvar := decl.toExpr
    let ty ← instantiateMVars decl.type
    let found ← forallTelescope ty fun _ body => do
      let b := body.consumeMData
      if b.isAppOfArity ``Keeps 4 || b.isAppOfArity ``PKeeps 4 then
        let m := b.appArg!.consumeMData
        let fn := m.getAppFn
        if let .fvar fv := fn then
          return (some (fv, fvar), #[])
        else if let .const proj _ := fn then
          let mut hs : Array (FVarId × HookHyp) := #[]
          for a in m.getAppArgs do
            if let .fvar instFv := a then
              hs := hs.push (instFv, ⟨proj, fvar⟩)
          return (none, hs)
      return (none, #[])
    if let some (fv, pf) := found.1 then
      jps := jps.insert fv pf
    for (instFv, hh) in found.2 do
      let arr := hooks.getD instFv #[]
      hooks := hooks.insert instFv (arr.push hh)
  let ctx : Ctx := { hooks := hooks, jps := jps }
  let pf ← walk ctx mi x
  goal.assign pf

end ProvableZdr.Gate.Proof.Census.KeepsLstar.Walk
