import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.KeepsCtlU
import X86.Helpers.Step
import X86.Helpers.Fetch_And_Execute
import X86.Helpers.Decode_Legacy_0
import X86.Helpers.Decode_Legacy_1
import X86.Helpers.Handle_Exception
import X86.Helpers.Check_Debug_Traps

/-! # Automated `Keeps` / `PKeeps` proof generator for generated `X86` definitions

Defines `#keeps_ctlu c`, which walks the elaborated body of a generated `X86` definition
and registers a kernel-checked `Keeps` / `PKeeps` theorem under
`ProvableZdr.Gate.Proof.Census.KeepsCtlU.Thm.<c>`. -/

namespace ProvableZdr.Gate.Proof.Census.KeepsCtlU.Walk

open Lean Meta Elab Command
open ProvableZdr.Gate.Proof.Census.KeepsCtlU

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

def thmName (c : Name) : Name := `ProvableZdr.Gate.Proof.Census.KeepsCtlU.Thm ++ c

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

initialize thmCache : IO.Ref (Std.HashMap Name LemInfo) ← IO.mkRef {}
initialize failCache : IO.Ref NameSet ← IO.mkRef {}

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
  ``X86.Runtime.assert, ``X86.Runtime.externalFailure, ``X86.Runtime.print,
  ``X86.Runtime.traceEvent, ``X86.Runtime.liftNoSourceException,
  ``X86.Runtime.liftPartialNoSourceException,
  ``X86.RFLAGS.assign, ``X86.DR7.setGD
]

def isCacheableDef (c : Name) : MetaM (Option Nat) := do
  unless (`X86).isPrefixOf c do return none
  if (`X86.Runtime).isPrefixOf c then return none
  if (`X86.Machine).isPrefixOf c then return none
  if alwaysUnfold.contains c then return none
  let env ← getEnv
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
  | .lam _ _ b1 _, .lam _ _ b2 _ =>
    if ← isDefEq pat tgt then return true else return false
  | _, _ => isDefEq pat tgt
termination_by structural fuel

/-- Prove `BitVec.extractLsb' pos 1 rflagsExpr = BitVec.extractLsb' pos 1 s.RFLAGS`. -/
def proveRflagsBitEq (σ s rflagsExpr : Expr) (pos : Nat) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "proveRflagsBitEq: fuel exhausted"
  let sRflags := mkApp2 (mkConst ``X86.State.RFLAGS) σ s
  let posE := mkNatLit pos
  let bitOf (e : Expr) := mkApp3 (mkConst ``BitVec.extractLsb') (mkNatLit 64) posE (mkNatLit 1) |> (fun f => mkApp f e)
  let _ := bitOf
  if ← isDefEq rflagsExpr sRflags then
    return ← mkEqRefl (mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit 64) posE (mkNatLit 1) sRflags)
  let mut e := rflagsExpr.consumeMData
  if !e.isAppOf ``X86.Runtime.setSlice then
    if let some e' ← unfoldDefinition? e then
      e := e'.headBeta.consumeMData
  if e.isAppOfArity ``X86.Runtime.setSlice 5 then
    let args := e.getAppArgs
    let x := args[1]!
    let start := args[2]!
    let width := args[3]!
    let val := args[4]!
    let cond :=
      mkApp2 (mkConst ``Bool.and)
        (mkApp2 (mkConst ``Decidable.decide)
          (mkApp4 (mkConst ``LT.lt [Level.zero]) (mkConst ``Nat) (mkConst ``instLTNat) posE (mkNatLit 64))
          (mkApp2 (mkConst ``Nat.decLt) posE (mkNatLit 64)))
        (mkApp2 (mkConst ``Bool.or)
          (mkApp2 (mkConst ``Decidable.decide)
            (mkApp4 (mkConst ``LE.le [Level.zero]) (mkConst ``Nat) (mkConst ``instLENat) (mkNatLit (pos + 1)) start)
            (mkApp2 (mkConst ``Nat.decLe) (mkNatLit (pos + 1)) start))
          (mkApp2 (mkConst ``Decidable.decide)
            (mkApp4 (mkConst ``LE.le [Level.zero]) (mkConst ``Nat) (mkConst ``instLENat)
              (mkApp6 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
                (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
                (mkApp2 (mkConst ``instHAdd [Level.zero]) (mkConst ``Nat) (mkConst ``instAddNat)) start width)
              posE)
            (mkApp2 (mkConst ``Nat.decLe)
              (mkApp6 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
                (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
                (mkApp2 (mkConst ``instHAdd [Level.zero]) (mkConst ``Nat) (mkConst ``instAddNat)) start width)
              posE)))
    let condWhnf ← whnfD cond
    unless condWhnf.isConstOf ``Bool.true do
      throwError "RFLAGS setSlice may touch bit {pos}: start={← ppExpr start}, width={← ppExpr width}"
    let stepEq := mkApp6 (mkConst ``extractLsb'_setSlice_bool) x start width val posE
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    let restEq ← proveRflagsBitEq (fuel := fuel) σ s x pos
    return ← mkEqTrans stepEq restEq
  throwError "unsupported RFLAGS update for bit {pos}: {← ppExpr rflagsExpr}"
termination_by structural fuel

def coreFieldIndex (field : Name) : MetaM Nat := do
  let some info := getStructureInfo? (← getEnv) ``X86.State | throwError "no X86.State"
  let some i := info.fieldNames.findIdx? (· == field) | throwError "no field {field}"
  return i

/-- Prove `∀ s, s.DR7.GD = 0 → ctlUView (f s) = ctlUView s`. -/
def proveCtlUViewUpdate (σ f : Expr) : MetaM Expr := do
  let st := stateType σ
  withLocalDecl `s .default st fun s => do
    let gdTy ← mkEq (mkApp (mkConst ``X86.DR7_Inputs.GD) (mkApp2 (mkConst ``X86.State.DR7) σ s))
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 1) (mkNatLit 0))
    withLocalDecl `hgd .default gdTy fun hgd => do
      let fs := (mkApp f s).headBeta
      let cvFs := mkApp2 (mkConst ``ctlUView) σ fs
      let cvS := mkApp2 (mkConst ``ctlUView) σ s
      if ← isDefEq cvFs cvS then
        return ← mkLambdaFVars #[s, hgd] (← mkEqRefl cvS)
      let mut b := fs.consumeMData
      unless b.isAppOf ``X86.State.mk do b ← whnfR b
      unless b.isAppOf ``X86.State.mk do b ← whnfD b
      unless b.isAppOf ``X86.State.mk do
        throwError "modify body does not reduce to X86.State.mk: {← ppExpr fs}"
      let getF (field : Name) : MetaM Expr := do
        let i ← coreFieldIndex field
        return b.getArg! (i + 1)
      let checkSame (field : Name) : MetaM Expr := do
        let v ← getF field
        let sv := mkApp2 (mkConst (``X86.State ++ field)) σ s
        unless ← isDefEq v sv do
          throwError "modify changes CtlUView field {field}: {← ppExpr v}"
        mkEqRefl sv
      let hefer ← checkSame `IA32_EFER
      let hcr0 ← checkSame `CR0
      let hcr4 ← checkSame `CR4
      let hdr7 ← do
        let v ← getF `DR7
        let sv := mkApp2 (mkConst ``X86.State.DR7) σ s
        if ← isDefEq v sv then mkEqRefl sv
        else
          let mut v' := v.consumeMData
          if let some u ← unfoldDefinition? v' then v' := u.headBeta.consumeMData
          let expected := mkApp5 (mkConst ``X86.Runtime.setSlice) (mkNatLit 64) sv (mkNatLit 13) (mkNatLit 1)
            (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 1) (mkNatLit 0))
          unless ← isDefEq v' expected do
            throwError "modify changes DR7 unexpectedly: {← ppExpr v}"
          pure (mkApp3 (mkConst ``setDR7_gd0_eq) σ s hgd)
      let hvmx ← checkSame `VMX_Operation_Mode
      let hsmm ← checkSame `«SMM::In_SMM»
      let hev ← checkSame `Current_Event
      let haet ← checkSame `AET_EVENT_CTRL
      let hthread ← checkSame `Thread_Status
      let hmsr ← checkSame `«MSRLIST::In_Process»
      let hxcr0 ← checkSame `XCR0
      let hpat ← checkSame `IA32_PAT
      let hmdt ← checkSame `IA32_MTRR_DEF_TYPE
      let hmfx ← checkSame `MTRR_Fixed
      let hmb ← checkSame `MTRR_Base
      let hmm ← checkSame `MTRR_Mask
      let hsb ← checkSame `IA32_SMRR_PHYSBASE
      let hsm ← checkSame `IA32_SMRR_PHYSMASK
      let hlstar ← checkSame `IA32_LSTAR
      let hcpl ← checkSame `CPL
      let pf := mkAppN (mkConst ``ctlUView_eq_of_fields)
        #[σ, s, fs, hefer, hcr0, hcr4, hdr7, hvmx, hsmm, hev, haet, hthread, hmsr, hxcr0, hpat, hmdt,
          hmfx, hmb, hmm, hsb, hsm, hlstar, hcpl]
      mkLambdaFVars #[s, hgd] pf

/-- Prove `c args` (a `PassesEnd`/`PPassesEnd`/`AdaptsEnd` side condition) by unfolding `c`,
introducing its binders and closing the equation by `rfl`. -/
def proveSideByRefl (c : Name) (args : Array Expr) : MetaM Expr := do
  let ty := mkAppN (mkConst c) args
  let ty' ← deltaExpand ty (· == c)
  let mv ← mkFreshExprMVar ty'
  let (_, g) ← mv.mvarId!.intros
  try g.refl catch _ => throwError "cannot prove {c} by rfl for {← ppExpr ty}"
  instantiateMVars mv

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

/-- Weak head normal form unfolding every definition (irreducible ones too); the kernel checks the
resulting `rfl` proofs without regard to reducibility. -/
def whnfAll (e : Expr) : MetaM Expr := withTransparency .all <| whnf e

/-- If `xa` is a guard `get >>= f` whose `f` reads CPL, and it fails from every CPL-3 state, return
`(E, T, proof)` for `keeps_bind_dead` / `pkeeps_bind_dead` (the proof is checked by `rfl`). -/
def tryDeadGuard (mi : MInfo) (xa : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let xa := xa.consumeMData
  -- either a guard on an already substituted state (it mentions `withCPL3`) or `get >>= f` reading CPL
  let substituted := (xa.find? fun e => e.isConstOf ``withCPL3).isSome
  let guard : Bool :=
    xa.isAppOfArity ``Bind.bind 6 &&
      (match (xa.getArg! 4).consumeMData.getAppFn.constName? with
        | some n => n == ``MonadState.get || n == ``MonadStateOf.get || n == ``getThe || n == ``get
        | none => false) &&
      ((xa.getArg! 5).find? fun e => e.isAppOfArity ``X86.State.CPL 2).isSome
  let reports := (xa.find? fun e => match e.constName? with
    | some c => (c.toString.splitOn "Report_").length > 1
    | none => false).isSome
  unless substituted || guard || reports do return none
  let st := stateType mi.sig
  try
    withLocalDecl `st .default st fun v => do
      let v3 := mkApp2 (mkConst ``withCPL3) mi.sig v
      let run ← whnfD (mkApp xa v3)
      let pair ← if mi.isPartial then do
          unless run.isAppOfArity ``Option.some 2 do return none
          whnfD run.appArg!
        else pure run
      unless pair.isAppOfArity ``Prod.mk 4 do return none
      let res ← whnfD (pair.getArg! 2)
      unless res.isAppOfArity ``Except.error 3 do return none
      let e := res.getArg! 2
      let t := pair.getArg! 3
      let E ← mkLambdaFVars #[v] e
      let T ← mkLambdaFVars #[v] t
      let resTy ← inferType res
      let lhs := if mi.isPartial then mkApp xa v3 else mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero])
        resTy st (mkApp xa v3)
      let pf ← mkLambdaFVars #[v] (← mkEqRefl lhs)
      return some (E, T, pf)
  catch _ => return none

/-- In a user-mode context (the term mentions `withCPL3`) a computation that may raise a `Report_*`
fault: if it fails from every `withCPL3 st`, leaving that state, it keeps the view (`keeps_of_dead`). -/
def tryDeadNode (mi : MInfo) (x : Expr) : MetaM (Option Expr) := do
  let x := x.consumeMData
  -- only a mode guard: `Current_Mode >>= k` in substituted context (cheap to evaluate)
  unless x.isAppOfArity ``Bind.bind 6 do return none
  unless (x.getArg! 4).consumeMData.getAppFn.isConstOf ``X86.Helpers.Current_Mode do return none
  unless (x.find? fun e => e.isConstOf ``withCPL3).isSome do return none
  let reports := (x.find? fun e => match e.constName? with
    | some c => (c.toString.splitOn "Report_").length > 1
    | none => false).isSome
  unless reports do return none
  let st := stateType mi.sig
  try
    withLocalDecl `st .default st fun v => do
      let v3 := mkApp2 (mkConst ``withCPL3) mi.sig v
      let run ← whnfAll (mkApp x v3)
      let pair ← if mi.isPartial then do
          unless run.isAppOfArity ``Option.some 2 do return none
          whnfAll run.appArg!
        else pure run
      unless pair.isAppOfArity ``Prod.mk 4 do return none
      let res ← whnfAll (pair.getArg! 2)
      unless res.isAppOfArity ``Except.error 3 do return none
      unless ← isDefEq (pair.getArg! 3) v3 do return none
      let E ← mkLambdaFVars #[v] (res.getArg! 2)
      let dead ← mkLambdaFVars #[v] (← mkEqRefl (mkApp x v3))
      let lem := if mi.isPartial then ``pkeeps_of_dead else ``keeps_of_dead
      return some (mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, x, E, dead])
  catch _ => return none

mutual

def walk (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walk: fuel exhausted"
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
  if isComp then
    -- a join point: prove it once for all arguments; if that fails (e.g. it is only reached after a
    -- CPL guard), inline it where it is used
    try
      return ← walkLetShared (fuel := fuel) ctx mi n ty v b
    catch _ =>
      return ← walk (fuel := fuel) ctx mi (b.instantiate1 v)
  walkLetShared (fuel := fuel) ctx mi n ty v b
termination_by structural fuel

def walkLetShared (ctx : Ctx) (mi : MInfo) (n : Name) (ty v b : Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkLetShared: fuel exhausted"
  let isComp ← forallTelescope ty fun _ res => do return (← monadInfo? res).isSome
  withLetDecl n ty v fun fv => do
    if !isComp then
      let pf ← walk (fuel := fuel) ctx mi (b.instantiate1 fv)
      mkLetFVars #[fv] pf
    else
      let (hTy, hPf) ← lambdaTelescope v fun ys body => do
        let some bmi ← monadInfo? (← inferType body) | throwError "join point type"
        let pf ← walk (fuel := fuel) ctx bmi body
        return (← mkForallFVars ys (keepsType bmi (mkAppN fv ys)), ← mkLambdaFVars ys pf)
      withLetDecl (n.appendAfter "_keeps") hTy hPf fun hv => do
        let ctx' := { ctx with jps := ctx.jps.insert fv.fvarId! hv }
        let pf ← walk (fuel := fuel) ctx' mi (b.instantiate1 fv)
        mkLetFVars #[fv, hv] pf
termination_by structural fuel

def walkApp (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkApp: fuel exhausted"
  if let some pf ← tryDeadNode mi x then return pf
  let fn := x.getAppFn
  let args := x.getAppArgs
  match fn with
  | .lam .. => walk (fuel := fuel) ctx mi x.headBeta
  | .mdata _ f => walk (fuel := fuel) ctx mi (mkAppN f args)
  | .fvar fv =>
    if let some pf := ctx.jps[fv]? then return mkAppN pf args
    throwError "unknown local computation {fn}"
  | .const c lvls => walkConst (fuel := fuel) ctx mi x c lvls args
  | .proj .. =>
    if let some x' ← unfoldProjInst? x then
      return ← walk (fuel := fuel) ctx mi x'
    -- a pure partial result lifted into the computation: the state is untouched
    if mi.isPartial && args.size ≥ 1 then
      let inner := args.back!
      let cand := mkAppN (mkConst ``pkeeps_liftPartialResult) #[mi.eps, mi.sig, mi.alpha, inner]
      let ok ← try isDefEq (← inferType cand) (keepsType mi x) catch _ => pure false
      if ok then
        return cand
      let cand2 := mkAppN (mkConst ``pkeeps_liftPartialResultEmpty) #[mi.eps, mi.sig, mi.alpha, inner]
      let ok2 ← try isDefEq (← inferType cand2) (keepsType mi x) catch _ => pure false
      if ok2 then
        return cand2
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
    -- a read of the state whose continuation reads CPL: walk it at CPL 3 (`keeps_get_bind_cpl`)
    let isGetXa := match xa.consumeMData.getAppFn.constName? with
      | some n => n == ``MonadState.get || n == ``MonadStateOf.get || n == ``getThe || n == ``get
      | none => false
    if isGetXa then
      let k' := if k.isLambda then k else .lam `v α (mkApp k (.bvar 0)) .default
      let .lam kn' kt' kb' _ := k' | unreachable!
      let readsCPL ← withLocalDecl kn' .default kt' fun v => do
        let body := kb'.instantiate1 v
        return (body.find? fun e => (e.isAppOfArity ``X86.State.CPL 2 || e.isAppOfArity ``X86.State.CR0 2 ||
          e.isAppOfArity ``X86.State.IA32_EFER 2) && e.appArg! == v).isSome
      if readsCPL then
        let pk ← withLocalDecl kn' .default kt' fun v => do
          let v3 := mkApp2 (mkConst ``withCPL3) mi.sig v
          let pf ← walk (fuel := fuel) ctx { mi with alpha := β } (kb'.instantiate1 v3).headBeta
          mkLambdaFVars #[v] pf
        let lem := if mi.isPartial then ``pkeeps_get_bind_cpl else ``keeps_get_bind_cpl
        return mkAppN (mkConst lem) #[mi.eps, mi.sig, β, k', pk]
    -- a CPL guard (`get >>= f`, f reading CPL) that fails at CPL 3: the continuation is dead
    if let some dead ← tryDeadGuard mi xa then
      let px ← walk (fuel := fuel) ctx { mi with alpha := α } xa
      if mi.isPartial then
        return mkAppN (mkConst ``pkeeps_bind_dead) #[mi.eps, mi.sig, α, β, xa, k, px, dead.1, dead.2.1, dead.2.2]
      else
        return mkAppN (mkConst ``keeps_bind_dead) #[mi.eps, mi.sig, α, β, xa, k, px, dead.1, dead.2.2]
    let px ← walk (fuel := fuel) ctx { mi with alpha := α } xa
    let k := if k.isLambda then k else .lam `v α (mkApp k (.bvar 0)) .default
    let .lam kn kt kb _ := k | unreachable!
    let pk ← withLocalDecl kn .default kt fun v => do
      let pf ← walk (fuel := fuel) ctx { mi with alpha := β } (kb.instantiate1 v)
      mkLambdaFVars #[v] pf
    let lem := if mi.isPartial then ``pkeeps_bind else ``keeps_bind
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, α, β, xa, k, px, pk]
  -- SeqRight
  if c == ``SeqRight.seqRight && args.size == 6 then
    let α := args[2]!
    let β := args[3]!
    let xa := args[4]!
    let y := args[5]!
    let px ← walk (fuel := fuel) ctx { mi with alpha := α } xa
    let py ← walk (fuel := fuel) ctx { mi with alpha := β } (mkApp y (mkConst ``Unit.unit)).headBeta
    let lem := if mi.isPartial then ``pkeeps_seqRight else ``keeps_seqRight
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, α, β, xa, y, px, py]
  -- SeqLeft
  if c == ``SeqLeft.seqLeft && args.size == 6 then
    let α := args[2]!
    let β := args[3]!
    let xa := args[4]!
    let y := args[5]!
    let px ← walk (fuel := fuel) ctx { mi with alpha := α } xa
    let py ← walk (fuel := fuel) ctx { mi with alpha := β } (mkApp y (mkConst ``Unit.unit)).headBeta
    let lem := if mi.isPartial then ``pkeeps_seqLeft else ``keeps_seqLeft
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, α, β, xa, y, px, py]
  -- Functor.map
  if c == ``Functor.map && args.size == 5 then
    let α := args[2]!
    let β := args[3]!
    let f := args[4]!
    throwError "unexpected 5-arg Functor.map"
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
    let hf ← proveCtlUViewUpdate mi.sig f
    let lem := if mi.isPartial then ``pkeeps_modify else ``keeps_modify
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, f, hf]
  if (c == ``modifyGet || c == ``MonadState.modifyGet || c == ``MonadStateOf.modifyGet) && args.size ≥ 1 then
    let f := args.back!
    let f2 := Expr.lam `s (stateType mi.sig)
      (mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) mi.alpha (stateType mi.sig) (mkApp f (.bvar 0))) .default
    let hf ← proveCtlUViewUpdate mi.sig f2
    let lem := if mi.isPartial then ``pkeeps_modifyGet else ``keeps_modifyGet
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, f, hf]
  -- LiftM
  if c == ``liftM || c == ``MonadLiftT.monadLift || c == ``MonadLift.monadLift then
    let inner := args.back!
    let innerTy ← whnfR (← inferType inner)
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
    if innerTy.isAppOfArity ``X86.Runtime.PartialResult 2 && mi.isPartial then
      return mkAppN (mkConst ``pkeeps_liftPartialResult) #[mi.eps, mi.sig, mi.alpha, inner]
    if let some pf ← tryConstLeaf mi x then return pf
    if let some x' ← unfoldDefinition? x then
      return ← walk (fuel := fuel) ctx mi x'.headBeta
  -- TryCatch
  if c == ``MonadExcept.tryCatch || c == ``MonadExceptOf.tryCatch || c == ``tryCatchThe then
    let body := args[args.size - 2]!
    let handler := args[args.size - 1]!
    let px ← walk (fuel := fuel) ctx mi body
    let handler := if handler.isLambda then handler
      else .lam `e (mkApp (mkConst ``X86.Runtime.Error) mi.eps) (mkApp handler (.bvar 0)) .default
    let .lam hn ht hb _ := handler | unreachable!
    let ph ← withLocalDecl hn .default ht fun e => do
      let pf ← walk (fuel := fuel) ctx mi (hb.instantiate1 e)
      mkLambdaFVars #[e] pf
    let lem := if mi.isPartial then ``pkeeps_tryCatch else ``keeps_tryCatch
    let sideC := if mi.isPartial then ``PPassesEnd else ``PassesEnd
    let hend ← proveSideByRefl sideC #[mi.eps, mi.sig, mi.alpha, handler]
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, body, handler, px, ph, hend]
  -- liftTotal
  if c == ``X86.Runtime.liftTotal && args.size == 4 then
    let px ← walk (fuel := fuel) ctx { mi with isPartial := false } args[3]!
    return mkAppN (mkConst ``pkeeps_liftTotal) #[mi.eps, mi.sig, mi.alpha, args[3]!, px]
  -- ExceptT.adapt
  if c == ``ExceptT.adapt && args.size == 7 then
    let some εin := errArg? args[0]! | throwError "adapt: source error type"
    let px ← walk (fuel := fuel) ctx { mi with eps := εin } args[6]!
    let lem := if mi.isPartial then ``pkeeps_adapt else ``keeps_adapt
    let hf ← proveSideByRefl ``AdaptsEnd #[εin, mi.eps, args[5]!]
    return mkAppN (mkConst lem) #[εin, mi.eps, mi.sig, mi.alpha, args[5]!, args[6]!, px, hf]
  -- ite
  if c == ``ite && args.size == 5 then
    let d ← whnfD (mkApp2 (mkConst ``Decidable.decide) args[1]! args[2]!)
    if d.isConstOf ``Bool.true then
      let pt ← walk (fuel := fuel) ctx mi args[3]!
      let hc := mkApp3 (mkConst ``of_decide_eq_true) args[1]! args[2]!
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      let lem := if mi.isPartial then ``pkeeps_ite_pos else ``keeps_ite_pos
      return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, args[1]!, args[2]!, hc, args[3]!, args[4]!, pt]
    if d.isConstOf ``Bool.false then
      let pe ← walk (fuel := fuel) ctx mi args[4]!
      let hc := mkApp3 (mkConst ``of_decide_eq_false) args[1]! args[2]!
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false))
      let lem := if mi.isPartial then ``pkeeps_ite_neg else ``keeps_ite_neg
      return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, args[1]!, args[2]!, hc, args[3]!, args[4]!, pe]
    let pt ← withLocalDecl `hc .default args[1]! fun h => do
      mkLambdaFVars #[h] (← walk (fuel := fuel) ctx mi args[3]!)
    let pe ← withLocalDecl `hc .default (mkNot args[1]!) fun h => do
      mkLambdaFVars #[h] (← walk (fuel := fuel) ctx mi args[4]!)
    let lem := if mi.isPartial then ``pkeeps_ite else ``keeps_ite
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, args[1]!, args[2]!, args[3]!, args[4]!, pt, pe]
  -- dite
  if c == ``dite && args.size == 5 then
    let pt ← do
      let .lam n ty b bi := args[3]! | throwError "dite then branch"
      withLocalDecl n bi ty fun h => do
        let pf ← walk (fuel := fuel) ctx mi (b.instantiate1 h)
        mkLambdaFVars #[h] pf
    let pe ← do
      let .lam n ty b bi := args[4]! | throwError "dite else branch"
      withLocalDecl n bi ty fun h => do
        let pf ← walk (fuel := fuel) ctx mi (b.instantiate1 h)
        mkLambdaFVars #[h] pf
    let lem := if mi.isPartial then ``pkeeps_dite else ``keeps_dite
    return mkAppN (mkConst lem) #[mi.eps, mi.sig, mi.alpha, args[1]!, args[2]!, args[3]!, args[4]!, pt, pe]
  -- cond
  if c == ``cond && args.size == 4 then
    let pt ← walk (fuel := fuel) ctx mi args[2]!
    let pe ← walk (fuel := fuel) ctx mi args[3]!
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

def walkMatcher (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := walkFuel) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkMatcher: fuel exhausted"
  let some app ← matchMatcherApp? x | throwError "not a matcher app"
  unless app.remaining.isEmpty do throwError "matcher with extra arguments"
  if app.toMatcherInfo.overlaps.isEmpty && app.discrInfos.all (·.hName?.isNone) then
    return ← walkCasesOn (fuel := fuel) ctx mi x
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
      for mv in mvs do
        if !(← mv.mvarId!.isAssigned) then
          let mty ← inferType mv
          let mut done := false
          for z in zs do
            if !done && (← isDefEq (← inferType z) mty) then
              mv.mvarId!.assign z
              done := true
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
  if (← failCache.get).contains c then throwError "failed earlier: {c}"
  try ensureKeepsCore (fuel := fuel) c
  catch e =>
    failCache.modify (·.insert c)
    throw e
termination_by structural fuel

def ensureKeepsCore (c : Name) (fuel : Nat := walkFuel) : MetaM LemInfo := do
  let fuel + 1 := fuel | throwError "ensureKeepsCore: fuel exhausted"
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
  let (thmTy, thmVal, nParams, hookSpec) ← forallTelescope dinfo.type fun xs res => do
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
      let ctx : Ctx := { hooks := hooks }
      let body := (dinfo.value.beta xs).headBeta
      let pf ← walk (fuel := fuel) ctx mi body
      let allVars := xs ++ hvars
      let goal := keepsType mi (mkAppN (mkConst c (dinfo.levelParams.map Level.param)) xs)
      return (← mkForallFVars allVars goal, ← mkLambdaFVars allVars pf, xs.size, hookMap)
  addDecl <| .thmDecl {
    name := name
    levelParams := dinfo.levelParams
    type := thmTy
    value := thmVal
  }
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


elab "#keeps_ctlu " id:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let info ← ensureKeeps c
    logInfo m!"proved {info.name}"

/-- Tactic that proves a `Keeps m` or `PKeeps m` goal by walking `m`, picking up any
local `Keeps`/`PKeeps` hypotheses (including fixpoint induction hypotheses and hook laws). -/
elab "keeps_ctlu" : tactic => Lean.Elab.Tactic.withMainContext do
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
      throwError "keeps_ctlu: expected Keeps or PKeeps goal, got {← ppExpr tgt}"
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

end ProvableZdr.Gate.Proof.Census.KeepsCtlU.Walk
