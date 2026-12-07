import LinuxUserProofs.Generated.Manual
import LinuxUserProofs.Generated.Hooks
import LinuxUserProofs.Generated.FrameRules
import LinuxUserProofs.Generated.XFrameRules
import ProvableZdr.Gate.Proof.Sub.GenModel.TrapRules
import ProvableZdr.Gate.Proof.Sub.GenModel.StoreRules
import ProvableZdr.Gate.Proof.Sub.GenModel.CtxRules
import Lean

/-!
# Proving `SRel` for generated definitions

`#gmpair c` proves, for a generated definition `c` whose result is a computation on
`X86.State σ`, the theorem `LinuxUserProofs.Generated.Pair.c`:

  `∀ params (E : σ → σ → Prop) (hooks), SRel E r t (c params)` (or `PRel` for partial code)

where `hooks` relate every stateful instance argument of `c` (the bindings, address translation
and event delivery). The proof term follows the elaborated term of `c` and applies one rule of
`Rules.lean` per node; callees get their own theorems first. The kernel checks every read and
update side condition by `rfl`, so nothing here is trusted.
-/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CtxWalk


open Lean Meta Elab Command
open LinuxUserProofs.Generated

/-- The generator of a matcher's splitter and equations: the private `go` of
`Lean.Meta.Match.getEquationsForImpl`. -/
elab "ctxMatchEqnsGo%" : term =>
  return mkConst
    (mkPrivateNameCore `Lean.Meta.Match.MatchEqs `Lean.Meta.Match.getEquationsForImpl.go)

/-- Frame mode (`#gmpair_frame`): the parameter constant and the theorem family. -/
initialize frameRef : IO.Ref (Option (Name × Name)) ← IO.mkRef none

def frameName (c : Name) : Name :=
  c.replacePrefix `LinuxUserProofs.Generated `LinuxUserProofs.Generated.Ctx

theorem sbind_assoc {ε S α β γ : Type} (x : X86.Runtime.SpecM ε S α)
    (f : α → X86.Runtime.SpecM ε S β) (g : β → X86.Runtime.SpecM ε S γ) :
    (x >>= f >>= g) = (x >>= fun a => f a >>= g) :=
  bind_assoc (m := ExceptT (X86.Runtime.Error ε) (StateM S)) x f g

theorem pbind_assoc {ε S α β γ : Type} (x : X86.Runtime.PartialSpecM ε S α)
    (f : α → X86.Runtime.PartialSpecM ε S β) (g : β → X86.Runtime.PartialSpecM ε S γ) :
    (x >>= f >>= g) = (x >>= fun a => f a >>= g) :=
  bind_assoc (m := ExceptT (X86.Runtime.Error ε) (StateT S Option)) x f g

theorem site_bind {ε S α β : Type} {c : Prop} [inst : Decidable c] (x y : X86.Runtime.SpecM ε S α)
    (k : α → X86.Runtime.SpecM ε S β) :
    ((if c then x else y) >>= k) = (if c then x >>= k else y >>= k) := by
  split <;> rfl

theorem pite_bind {ε S α β : Type} {c : Prop} [inst : Decidable c] (x y : X86.Runtime.PartialSpecM ε S α)
    (k : α → X86.Runtime.PartialSpecM ε S β) :
    ((if c then x else y) >>= k) = (if c then x >>= k else y >>= k) := by
  split <;> rfl

theorem spure_bind {ε S α β : Type} (a : α) (k : α → X86.Runtime.SpecM ε S β) :
    (pure a >>= k) = k a := rfl

theorem ppure_bind {ε S α β : Type} (a : α) (k : α → X86.Runtime.PartialSpecM ε S β) :
    (pure a >>= k) = k a := rfl

/-- A computation that returns `v` from every state without changing it. -/
theorem sconst_bind {ε S α β : Type} (x : X86.Runtime.SpecM ε S α) (v : α)
    (h : ∀ a, x a = (Except.ok v, a)) (k : α → X86.Runtime.SpecM ε S β) : (x >>= k) = k v := by
  funext a
  show (ExceptT.bind x k) a = _
  simp only [ExceptT.bind, ExceptT.mk, ExceptT.bindCont, bind, StateT.bind, h]
  all_goals rfl

theorem pconst_bind {ε S α β : Type} (x : X86.Runtime.PartialSpecM ε S α) (v : α)
    (h : ∀ a, x a = some (Except.ok v, a)) (k : α → X86.Runtime.PartialSpecM ε S β) :
    (x >>= k) = k v := by
  funext a
  show (ExceptT.bind x k) a = _
  simp only [ExceptT.bind, ExceptT.mk, ExceptT.bindCont, bind, StateT.bind, h]
  all_goals rfl

/-- External-frame mode (`#gmpair_xframe`): the parameter slot holds this marker. -/
def xframeMarker : Name := `xframe

def xframeName (c : Name) : Name :=
  c.replacePrefix `LinuxUserProofs.Generated `LinuxUserProofs.Generated.XFrame

/-- Trap-frame mode (`#gmpair_trap`): an external-frame mode whose predicate marks the current
task as trapped (`TrapRules.lean`). -/
def trapMarker : Name := `trap

def trapName (c : Name) : Name :=
  c.replacePrefix `LinuxUserProofs.Generated `LinuxUserProofs.Generated.Trap

/-- Store-frame mode (`#gmpair_store`): an external-frame mode whose predicate is the `I` of a
`Store.Param`, with the store laws of `StoreRules.lean` in place of the law of the physical store. -/
def storeMarker : Name := `store

/-- The marker is one of the external-predicate modes. -/
def isExtMarker (p : Name) : Bool := p == xframeMarker || p == trapMarker || p == storeMarker


/-! ## Flags at the meta level -/

structure FL where
  nip : Bool
  cr2 : Bool
  user : Bool
  deriving BEq, Inhabited, Repr

def FL.none : FL := ⟨false, false, false⟩
/-- Requirements combine by union. -/
def FL.union (a b : FL) : FL := ⟨a.nip || b.nip, a.cr2 || b.cr2, a.user || b.user⟩
/-- Establishments in sequence. -/
def FL.seq (a b : FL) : FL := ⟨a.nip || b.nip, a.cr2 || b.cr2, a.user || b.user⟩
/-- What either branch establishes. -/
def FL.join (a b : FL) : FL := ⟨a.nip && b.nip, a.cr2 && b.cr2, a.user || b.user⟩
def FL.tryJoin (a b : FL) : FL := ⟨a.nip && b.nip, a.cr2 && b.cr2, true⟩
def FL.loop (t : FL) : FL := ⟨false, false, t.user⟩
def FL.top : FL := ⟨true, true, false⟩

def boolE (b : Bool) : Expr := if b then mkConst ``Bool.true else mkConst ``Bool.false
def FL.toExpr (f : FL) : Expr := mkApp3 (mkConst ``Flags.mk) (boolE f.nip) (boolE f.cr2) (boolE f.user)

def trueRefl : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- The flags `bind` needs before `x`, given what `x` needs, what `k` needs and what `x` does. -/
def bindReq (r1 r2 t1 : FL) : Except String FL := do
  if r2.user && t1.user then throw "user mode is needed after a computation that may change CPL"
  return r1.union ⟨r2.nip && !t1.nip, r2.cr2 && !t1.cr2, r2.user⟩

/-! ## Monad shapes -/

structure MInfo where
  isPartial : Bool
  eps : Expr
  sig : Expr
  alpha : Expr
  /-- Frame mode (`#gmpair_frame` or `#gmpair_xframe`). -/
  frame : Bool := false
  /-- External-frame mode (`#gmpair_xframe` or `#gmpair_trap`). -/
  xf : Bool := false
  /-- Trap-frame mode (`#gmpair_trap`). -/
  tr : Bool := false

/-- Ctx-frame mode: the frame mode of this walker, whose rules are those of `CtxRules.lean`. -/
def MInfo.cx (mi : MInfo) : Bool := mi.frame && !mi.xf

def stateArg? (S : Expr) : Option Expr :=
  if S.isAppOfArity ``X86.State 1 then some S.appArg! else none

def errArg? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``X86.Runtime.Error 1 then some e.appArg! else none

def monadInfoCore? (ty : Expr) (fuel : Nat := 1000000) : MetaM (Option MInfo) := do
  let fuel + 1 := fuel | throwError "monadInfoCore?: fuel exhausted"
  let ty := (← instantiateMVars ty).consumeMData
  -- the state type may be an abbreviation of `X86.State σ` (`LinuxUser.KernelState`)
  let direct (p : Bool) (args : Array Expr) : MetaM (Option MInfo) := do
    let some σ := stateArg? args[1]! <|> stateArg? (← whnfR args[1]!) | return none
    return some ⟨p, args[0]!, σ, args[2]!, false, false, false⟩
  if ty.isAppOfArity ``X86.Runtime.SpecM 3 then return ← direct false ty.getAppArgs
  if ty.isAppOfArity ``X86.Runtime.PartialSpecM 3 then return ← direct true ty.getAppArgs
  if ty.isAppOfArity ``LinuxUserProofs.Generated.M 3 then
    let a := ty.getAppArgs
    return some ⟨false, a[0]!, a[1]!, a[2]!, false, false, false⟩
  if ty.isAppOfArity ``LinuxUserProofs.Generated.PM 3 then
    let a := ty.getAppArgs
    return some ⟨true, a[0]!, a[1]!, a[2]!, false, false, false⟩
  if ty.isAppOfArity ``ExceptT 3 then
    let a := ty.getAppArgs
    let some ε := errArg? a[0]! | return none
    let m := a[1]!
    if m.isAppOfArity ``StateT 2 then
      let some σ := stateArg? (m.getArg! 0) | return none
      let inner := m.getArg! 1
      if inner.isConstOf ``Id then return some ⟨false, ε, σ, a[2]!, false, false, false⟩
      if inner.isConstOf ``Option then return some ⟨true, ε, σ, a[2]!, false, false, false⟩
      return none
    if m.isAppOfArity ``StateM 1 then
      let some σ := stateArg? m.appArg! | return none
      return some ⟨false, ε, σ, a[2]!, false, false, false⟩
    return none
  let ty' ← whnfR ty
  if ty' == ty then return none
  monadInfoCore? (fuel := fuel) ty'
termination_by structural fuel

def monadInfo? (ty : Expr) : MetaM (Option MInfo) := do
  let mode ← frameRef.get
  let f := mode.isSome
  let x := mode.any (isExtMarker ·.1)
  let t := mode.any (·.1 == trapMarker)
  return (← monadInfoCore? ty).map fun m => { m with frame := f, xf := x, tr := t }

/-! ## Frame mode

With `#gmpair_frame P fam`, the walker proves frames (`Frame.SRel P`, `Frame.PRel P`) instead of
relations: the rules of `FrameRules.lean` replace those of `Rules.lean` (same names under `Frame`),
the parameter is the constant `P` rather than a hypothesis, and theorems are named `fam ++ c`. -/

/-! ## Building applications by binder name -/

def appNamed (c : Name) (lvls : List Level) (args : List (Name × Expr)) : MetaM Expr := do
  let c ← do
    match ← frameRef.get with
    | some (p, _) =>
      let c' := if p == xframeMarker || p == storeMarker then xframeName c
        else if p == trapMarker then trapName c else frameName c
      if (← getEnv).contains c' then pure c' else pure c
    | none => pure c
  let info ← getConstInfo c
  let mut ty := info.type
  let mut out := #[]
  while ty.isForall do
    let .forallE n _ b _ := ty | unreachable!
    match args.lookup n with
    | some v => out := out.push v
    | none => throwError "appNamed {c}: no argument for {n}"
    ty := b
  return mkAppN (mkConst c lvls) out

def relName (p : Bool) (s : Name) (ps : Name) : Name := if p then ps else s

def relConst (mi : MInfo) : Name :=
  if mi.tr then (if mi.isPartial then ``Trap.PRel else ``Trap.SRel)
  else if mi.xf then (if mi.isPartial then ``XFrame.PRel else ``XFrame.SRel)
  else if mi.frame then (if mi.isPartial then ``Ctx.PRel else ``Ctx.SRel)
  else if mi.isPartial then ``PRel else ``SRel

/-- `e` without metadata around its binders and conclusion (a `have` may leave some). -/
def stripForallMData (e : Expr) : Expr :=
  match e with
  | .mdata _ e => stripForallMData e
  | .forallE n t b bi => .forallE n t (stripForallMData b) bi
  | e' => e'
termination_by structural e

def isRelApp (e : Expr) : Bool :=
  e.isAppOf ``SRel || e.isAppOf ``PRel || e.isAppOf ``Frame.SRel || e.isAppOf ``Frame.PRel ||
    e.isAppOf ``XFrame.SRel || e.isAppOf ``XFrame.PRel || e.isAppOf ``Trap.SRel || e.isAppOf ``Trap.PRel ||
    e.isAppOf ``Ctx.SRel || e.isAppOf ``Ctx.PRel

def isPRelApp (e : Expr) : Bool :=
  e.isAppOf ``PRel || e.isAppOf ``Frame.PRel || e.isAppOf ``XFrame.PRel || e.isAppOf ``Trap.PRel ||
    e.isAppOf ``Ctx.PRel

def relTypeE (mi : MInfo) (E : Expr) (r t : Expr) (x : Expr) : Expr :=
  mkAppN (mkConst (relConst mi)) #[mi.sig, mi.eps, mi.alpha, E, r, t, x]

def relType (mi : MInfo) (E : Expr) (r : FL) (t : FL) (x : Expr) : Expr :=
  relTypeE mi E r.toExpr t.toExpr x

def monadType (mi : MInfo) : Expr :=
  let st := mkApp (mkConst ``X86.State) mi.sig
  mkApp3 (mkConst (if mi.isPartial then ``X86.Runtime.PartialSpecM else ``X86.Runtime.SpecM)) mi.eps st mi.alpha

def stateType (σ : Expr) : Expr := mkApp (mkConst ``X86.State) σ

/-- `e` mentions the free variable `fv`; linear in the term's DAG (`Expr.containsFVar` is not, and
evaluated computations share heavily). -/
def mentionsFVar (e : Expr) (fv : FVarId) : Bool :=
  e.hasFVar && (e.find? fun t => t.isFVar && t.fvarId! == fv).isSome

/-! ## Walker state -/

structure HookHyp where
  proj : Name
  hyp : Expr

structure JP where
  proof : Expr
  r : FL
  t : FL

structure LemInfo where
  name : Name
  r : FL
  t : FL
  numParams : Nat
  /-- For each instance parameter position, the projections that have hypotheses. -/
  hooks : Array (Nat × Array Name)
  deriving Inhabited

structure Ctx where
  E : Expr
  hooks : Std.HashMap FVarId (Array HookHyp) := {}
  jps : Std.HashMap FVarId JP := {}
  owner : Name
  /-- Known `vector ≠ PF_Exception` facts: the vector and the proof. -/
  facts : Array (Expr × Expr) := #[]
  /-- Read `CPL = 3` and no pending event from the processor, requiring user mode. -/
  subst : Bool := false
  /-- Prove the companion theorems `PairD.*`, which never require user mode. -/
  diag : Bool := false
  /-- A proof that `E` forces equal external states, if it does. -/
  extEq : Option Expr := none
  /-- Proofs `∀ xs, SRel E r t (c ...)` for computations the walker does not follow. -/
  extras : Array Expr := #[]
  /-- Join points whose shared proof failed: walked at each use, so a use in a dead branch
  costs nothing. -/
  lazyJps : Std.HashMap FVarId Expr := {}
  /-- Frame mode: calls walked in place because the callee's own theorem fails (bounded). -/
  inlineDepth : Nat := 0
  /-- Ctx frames: processors read in user mode, with the proofs (`Ctx.User s`). -/
  clean : Array (Expr × Expr) := #[]
  /-- Ctx frames: proofs `(f.vector == 14) = false` for the raise a handler is walked on. -/
  npf : Array Expr := #[]

initialize lemmaCache : IO.Ref (Std.HashMap Name LemInfo) ← IO.mkRef {}
initialize failures : IO.Ref (Std.HashMap Name String) ← IO.mkRef {}
initialize lemmaCacheD : IO.Ref (Std.HashMap Name LemInfo) ← IO.mkRef {}

structure Res where
  r : FL
  t : FL
  pf : Expr
  deriving Inhabited

def lemmaName (c : Name) : Name := `LinuxUserProofs.Generated.Pair ++ c

/-- The companion theorem without the user-mode requirement. -/
def lemmaNameD (c : Name) : Name := `LinuxUserProofs.Generated.PairD ++ c

/-- The theorem name of `c` in the current mode. -/
def famName (c : Name) : MetaM Name := do
  match ← frameRef.get with
  | some (_, fam) => pure (fam ++ c)
  | none => pure (lemmaName c)

def famNameD (c : Name) : MetaM Name := do
  match ← frameRef.get with
  | some (_, fam) => pure (fam.appendAfter "D" ++ c)
  | none => pure (lemmaNameD c)

/-- Run `k` with the relation: a hypothesis, or in frame mode the frame parameter. -/
def withE {α : Type} (σ : Expr) (k : Expr → MetaM α) : MetaM α := do
  match ← frameRef.get with
  | some (p, _) =>
    if p == storeMarker then
      -- the predicate is the `I` of a parameter record
      withLocalDecl `P .default (mkApp (mkConst ``Store.Param) σ) fun P =>
        k (mkApp2 (mkConst ``Store.Param.I) σ P)
    else if isExtMarker p then withLocalDecl `E .default (← mkArrow σ (mkSort Level.zero)) k
    else k (mkConst p)
  | none => withLocalDecl `E .default (← mkArrow σ (← mkArrow σ (mkSort Level.zero))) k

/-- The relation as a theorem argument: none in frame mode, the parameter record in store mode. -/
def eArgs (E : Expr) : MetaM (Array Expr) := do
  match ← frameRef.get with
  | some (p, _) =>
    if p == storeMarker then pure #[E.appArg!] else if isExtMarker p then pure #[E] else pure #[]
  | none => pure #[E]

/-- The current mode is the store-frame mode. -/
def storeMode : MetaM Bool := return (← frameRef.get).any (·.1 == storeMarker)

/-- The names of the hypotheses for one field of a stateful instance, in the order `hookHypTypes`
returns them. In store mode the physical store has only the store law, and the translation, the
unimplemented-feature marker and the port read have a second law. -/
def hookNames (proj : Name) (reader : Bool) : MetaM (Array Name) := do
  let mode ← frameRef.get
  if reader then return if mode.isSome then #[] else #[proj ++ `_r1, proj ++ `_r2]
  if mode.any (·.1 == storeMarker) then
    if proj == ``X86.Helpers.Physical_Mem_Write.Binding.call then return #[proj ++ `_write]
    if proj == ``X86.Helpers.Translate_Linear_To_Physical.Semantics.call then
      return #[proj, proj ++ `_grant]
    if proj == ``X86.Helpers.Unimplemented_Feature.Binding.call ||
        proj == ``X86.Helpers.IO_Read.Binding.call then
      return #[proj, proj ++ `_stays]
  return #[proj]

/-- Classes whose instances the generated code calls with state: every field returns a
computation on `X86.State σ`. -/
def readerState? (ty : Expr) : Option Expr :=
  if ty.isAppOfArity ``ReaderT 3 then stateArg? (ty.getArg! 0) else none

/-- The stateful fields of an instance: computations on `X86.State σ` (`false`), or read-only
choices that receive the processor (`ReaderT (X86.State σ)`, `true`). -/
def hookFields (inst : Expr) : MetaM (Array (Name × Expr × Bool)) := do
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
    let kind ← forallTelescope pty fun _ res => do
      if (← monadInfo? res).isSome then return some false
      if (readerState? res.consumeMData).isSome then return some true
      return none
    if let some k := kind then out := out.push (proj, projE, k)
  return out

/-- The hypotheses for one field of a stateful instance, with their names. -/
def hookHypTypes (E : Expr) (proj : Name) (projE : Expr) (reader : Bool) :
    MetaM (Array (Name × Expr)) := do
  let pty ← inferType projE
  if reader && (← frameRef.get).isSome then return #[]
  forallTelescope pty fun xs res => do
    if reader then
      let res := res.consumeMData
      let some σ := readerState? res | throwError "reader hook"
      let mTy := mkApp (res.getArg! 1) (res.getArg! 2)
      let call := mkAppN projE xs
      let st := stateType σ
      let unitSt := stateType (mkConst ``Unit)
      let eqT (l r : Expr) := mkApp3 (mkConst ``Eq [Level.one]) mTy l r
      let t1 ← withLocalDecl `s .default st fun s => do
        let m := mkApp3 (mkConst ``merge) σ (mkApp2 (mkConst ``norm) σ s) (mkApp2 (mkConst ``X86.State.external) σ s)
        mkForallFVars (xs.push s) (eqT (mkApp call s) (mkApp call m))
      let t2 ← withLocalDecl `p .default unitSt fun p => withLocalDecl `e1 .default σ fun e1 =>
        withLocalDecl `e2 .default σ fun e2 => do
          mkForallFVars (xs ++ #[p, e1, e2])
            (eqT (mkApp call (mkApp3 (mkConst ``merge) σ p e1)) (mkApp call (mkApp3 (mkConst ``merge) σ p e2)))
      return #[(proj ++ `_r1, t1), (proj ++ `_r2, t2)]
    let some mi ← monadInfo? res | throwError "hookHypType: not a computation {proj}"
    let x := mkAppN projE xs
    -- ctx frames: a translation may raise a fault, so it needs user mode; a delivery writes RFLAGS
    let cx := (← frameRef.get).any (fun m => !isExtMarker m.1)
    let trapM := (← frameRef.get).any (·.1 == trapMarker)
    let rE := if cx && !trapM && proj == ``X86.Helpers.Handle_Vectored_Event.Semantics.call then
        (⟨false, false, true⟩ : FL).toExpr
      else if proj == ``X86.Helpers.Handle_Vectored_Event.Semantics.call then
        mkApp2 (mkConst ``deliverReq) xs[0]! xs[1]!
      else if cx && proj == ``X86.Helpers.Translate_Linear_To_Physical.Semantics.call then
        (⟨false, false, true⟩ : FL).toExpr
      else FL.none.toExpr
    let trap := (← frameRef.get).any (·.1 == trapMarker)
    let tE := if proj == ``X86.Helpers.Unimplemented_Feature.Binding.call then
        mkApp (mkConst ``unimplSet) xs[1]!
      else if trap && proj == ``X86.Helpers.Handle_Vectored_Event.Semantics.call then
        mkApp2 (mkConst `LinuxUserProofs.Generated.Ctx.trapDeliverT) xs[0]! xs[1]!
      else FL.none.toExpr
    let ty := mkAppN (mkConst (relConst mi)) #[mi.sig, mi.eps, mi.alpha, E, rE, tE, x]
    let std := (proj, ← mkForallFVars xs ty)
    if ← storeMode then
      let P := E.appArg!
      let inst := projE.appArg!
      if proj == ``X86.Helpers.Physical_Mem_Write.Binding.call then
        return #[(proj ++ `_write, mkApp3 (mkConst ``Store.WriteLaw) mi.sig P inst)]
      if proj == ``X86.Helpers.Translate_Linear_To_Physical.Semantics.call then
        return #[std, (proj ++ `_grant, mkApp3 (mkConst ``Store.GrantLaw) mi.sig P inst)]
      if proj == ``X86.Helpers.Unimplemented_Feature.Binding.call then
        return #[std, (proj ++ `_stays, mkApp2 (mkConst ``Store.UnimplementedStays) mi.sig inst)]
      if proj == ``X86.Helpers.IO_Read.Binding.call then
        return #[std, (proj ++ `_stays, mkApp2 (mkConst ``Store.PortReadStays) mi.sig inst)]
    return #[std]

/-! ## Recognizers -/

def isGetConst (n : Name) : Bool :=
  n == ``MonadState.get || n == ``MonadStateOf.get || n == ``getThe || n == ``get

def isGet (x : Expr) : Bool :=
  match x.consumeMData.getAppFn.constName? with
  | some n => isGetConst n
  | none => false

def readsField (st : Expr) (field : Name) (body : Expr) : Bool :=
  (body.find? fun e =>
    (e.isAppOfArity (``X86.State ++ field) 2 && e.appArg! == st)).isSome

def fieldIndex (field : Name) : MetaM Nat := do
  let some info := getStructureInfo? (← getEnv) ``X86.State | throwError "no State"
  let some i := info.fieldNames.findIdx? (· == field) | throwError "no field {field}"
  return i

/-- Whether the update `f` overwrites `field` (as opposed to copying it). -/
def writesField (f : Expr) (field : Name) : MetaM Bool := do
  let i ← fieldIndex field
  lambdaTelescope f fun xs body => do
    let some s := xs[0]? | throwError "writesField: not a lambda"
    let mut b := body.consumeMData
    unless b.isAppOf ``X86.State.mk do b ← whnfR b
    unless b.isAppOf ``X86.State.mk do b ← whnfD b
    unless b.isAppOf ``X86.State.mk do throwError "update is not a structure literal: {← ppExpr body}"
    let arg := b.getArg! (i + 1)
    let copy := arg.isAppOfArity (``X86.State ++ field) 2 && arg.appArg! == s
    return !copy

/-- Setters with a symbolic value whose effect on the concurrent-exception invariant depends
on the value, and wrappers whose flag needs depend on their arguments: unfolded at each call. -/
def alwaysUnfold : List Name :=
  [``X86.Concurrent_Exception.setvalid, ``X86.Helpers.Handle_Vectored_Event.interpreted,
   ``X86.Helpers.Take_Interrupt, ``X86.Helpers.Unimplemented_Feature,
   -- interrupt-shadow setters: walked at their argument, so that clearing a shadow keeps user mode
   ``X86.Event_Blocked.setMOVSS_BLOCKING, ``X86.Event_Blocked.setSTI_BLOCKING]

/-- Restatements of generated definitions split for proofs (`StepSplit`, `HeSplit`): walked like
the generated definitions they restate. -/
def splitPrefixes : List Name :=
  [`LinuxUserProofs.Generated.StepSplit, `LinuxUserProofs.Generated.HeSplit]

def isGeneratedDef (c : Name) : MetaM (Option Nat) := do
  unless (`X86).isPrefixOf c || splitPrefixes.any (·.isPrefixOf c) do return none
  if (← isProjectionFn c) then return none
  if alwaysUnfold.contains c then return none
  let some (.defnInfo d) := (← getEnv).find? c | return none
  forallTelescope d.type fun xs res => do
    let some mi ← monadInfo? res | return none
    unless mi.sig.isFVar && xs.contains mi.sig do return none
    return some xs.size


def evalFlags? (e : Expr) : MetaM (Option FL) := do
  let e ← whnfD e
  unless e.isAppOfArity ``Flags.mk 3 do return none
  let n ← whnfD (e.getArg! 0)
  let c ← whnfD (e.getArg! 1)
  let u ← whnfD (e.getArg! 2)
  let lit (b : Expr) := b.isConstOf ``Bool.true || b.isConstOf ``Bool.false
  unless lit n && lit c && lit u do return none
  return some ⟨n.isConstOf ``Bool.true, c.isConstOf ``Bool.true, u.isConstOf ``Bool.true⟩

/-- First-order matching of `p` (with metavariables) against `e`, without unfolding. -/
def foMatch (p e : Expr) (fuel : Nat := 1000000) : MetaM Bool := do
  let fuel + 1 := fuel | throwError "foMatch: fuel exhausted"
  let p ← instantiateMVars p
  let p := p.consumeMData
  let e := e.consumeMData
  if let .mvar m := p then
    if !(← m.isAssigned) then
      m.assign e
      return true
  if p == e then return true
  match p, e with
  | .app .., .app .. =>
    let pf := p.getAppFn
    let ef := e.getAppFn
    let pa := p.getAppArgs
    let ea := e.getAppArgs
    if pa.size != ea.size then return false
    unless ← foMatch (fuel := fuel) pf ef do return false
    for i in [:pa.size] do
      unless ← foMatch (fuel := fuel) pa[i]! ea[i]! do return false
    return true
  | .const n ls, .const n' ls' =>
    if n != n' then return false
    if ls.length != ls'.length then return false
    for (a, b) in ls.zip ls' do
      unless ← isLevelDefEq a b do return false
    return true
  | _, _ => isDefEq p e
termination_by structural fuel

/-- Every subterm of `e` satisfying `p`, outermost first, without repetition. -/
def collectSub (p : Expr → Bool) (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc := if p e && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => collectSub p a (collectSub p f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectSub p b (collectSub p t acc)
  | .letE _ t v b _ => collectSub p b (collectSub p v (collectSub p t acc))
  | .mdata _ b | .proj _ _ b => collectSub p b acc
  | _ => acc
termination_by structural e

/-- Reader-binding calls on the read processor `s`: the call, and its two hypotheses. -/
def findReaderCalls (ctx : Ctx) (s body : Expr) : Array (Expr × Expr × Expr) := Id.run do
  let isCall (e : Expr) : Bool :=
    e.isApp && e.appArg! == s &&
      match e.getAppFn with
      | .const c _ => e.getAppArgs.any fun a => match a with
          | .fvar fv => (ctx.hooks[fv]?.map fun hs => hs.any (·.proj == c ++ `_r1)).getD false
          | _ => false
      | _ => false
  let calls := collectSub isCall body
  let mut out : Array (Expr × Expr × Expr) := #[]
  for e in calls do
    let c := e.getAppFn.constName!
    for a in e.getAppArgs do
      if let .fvar fv := a then
        if let some hs := ctx.hooks[fv]? then
          if let some h1 := hs.find? (·.proj == c ++ `_r1) then
            if let some h2 := hs.find? (·.proj == c ++ `_r2) then
              out := out.push (e, h1.hyp, h2.hyp)
  return out

/-- The arguments of a reader-binding call after its instance, without the processor. -/
def readerOwnArgs (ctx : Ctx) (call : Expr) : Array Expr := Id.run do
  let args := call.getAppArgs.pop
  for i in [:args.size] do
    if let .fvar fv := args[i]! then
      if ctx.hooks.contains fv then return args.extract (i + 1) args.size
  return #[]

def isLiftOf (e : Expr) (c : Name) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.isAppOf ``X86.Runtime.liftTotal then
    let inner := e.appArg!.consumeMData
    if inner.isAppOf c then some inner.getAppArgs else none
  else none

/-- `s.Concurrent_Exception.vector` for the processor `s`. -/
def isCEVector (s e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``X86.Helpers.Concurrent_Exception_Record.vector 1 &&
    (let r := e.appArg!.consumeMData
     r.isAppOfArity ``X86.State.Concurrent_Exception 2 && r.appArg! == s)

def isCEValid (s e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``X86.Helpers.Concurrent_Exception_Record.valid 1 &&
    (let r := e.appArg!.consumeMData
     r.isAppOfArity ``X86.State.Concurrent_Exception 2 && r.appArg! == s)

/-! ## The walker -/

initialize readerMemo : IO.Ref (Std.HashMap Name Bool) ← IO.mkRef {}

/-- Frame-mode features: lazy join points, reader inlining (`#gmpair_features`). -/
initialize featLazy : IO.Ref Bool ← IO.mkRef true
initialize featReader : IO.Ref Bool ← IO.mkRef true
initialize featDebug : IO.Ref Bool ← IO.mkRef false

/-- Append a line to the file named by `GENPAIR_PROGRESS`, if set (command messages are only
printed when the command ends). -/
def progressLog (msg : String) : IO Unit := do
  let some path ← IO.getEnv "GENPAIR_PROGRESS" | return
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn msg
  h.flush

/-- The module whose matcher equations the walk reuses (`#gmpair_matchers_of`): a walk that this
module imports has generated the same splitters and equations under its own private names. -/
initialize matcherDonor : IO.Ref (Option Name) ← IO.mkRef none

/-- The splitter and the equations of a matcher (`Match.getEquationsFor`), generated in the caller's
context unless an imported walk has them.

`Match.getEquationsFor` generates them in the realization context of the matcher. For an imported
matcher that context has the options of the compiler's command line, whatever the file sets. The
equations of the opcode matchers of the generated decoder need more than the default heartbeats, and
lean-x86-proofs builds its walk with the limit lifted on the command line. Generating them here, under
the limits of the walk, needs no command-line option. The kernel checks the generated declarations
as it does those of a realization. -/
def matchEqnsFor (matcherName : Name) (numAlts : Nat) : MetaM (Name × Array Name) := do
  -- the splitter and equations an imported walk generated (`#gmpair_matchers_of`)
  if let some donor ← matcherDonor.get then
    let base := mkPrivateNameCore donor matcherName
    let names := (Array.range numAlts).map fun i => (Name.str base "eq").appendIndexAfter (i + 1)
    let env ← getEnv
    if env.contains (base ++ `splitter) && names.all env.contains then
      return (base ++ `splitter, names)
  let baseName := mkPrivateName (← getEnv) matcherName
  let splitterName := baseName ++ `splitter
  unless (← getEnv).containsOnBranch splitterName do
    let t0 ← IO.monoMsNow
    -- A fresh `MetaM` run, as a realization has: the generator's tactics scan the local context,
    -- and the walk's is large.
    let act : MetaM Unit := withoutExporting do
      (ctxMatchEqnsGo% : Name → Name → Name → MetaM Unit) matcherName baseName splitterName
    (act.run' {} {} : CoreM Unit)
    progressLog s!"matcher equations {matcherName}: {(← IO.monoMsNow) - t0} ms"
  let eqns ← Match.getEquationsFor matcherName
  return (eqns.splitterName, eqns.eqnNames)

/-- Lazy join points whose walk failed at a use: they fail at once at the next. -/
initialize lazyFailed : IO.Ref (Std.HashMap FVarId String) ← IO.mkRef {}

/-- Walk a lazy join point at a use, remembering a failure. -/
def lazyUse {α : Type} (fv : FVarId) (k : MetaM α) : MetaM α := do
  if (← IO.getEnv "GENPAIR_TRACE").isSome then
    progressLog s!"    lazy use {fv.name}: failed {(← lazyFailed.get).contains fv}"
  if let some msg := (← lazyFailed.get)[fv]? then throwError "join point failed earlier: {msg}"
  try k catch e =>
    if (← IO.getEnv "GENPAIR_TRACE").isSome then progressLog s!"    lazy fail {fv.name}"
    lazyFailed.modify (·.insert fv ((← e.toMessageData.toString).take 200).toString)
    throw e

/-- `c` only reads the processor: its body and every generated callee write nothing and call no
instance method, and it is small enough to inline. -/
def isPureReader (c : Name) (fuel : Nat := 1000000) : MetaM Bool := do
  let fuel + 1 := fuel | throwError "isPureReader: fuel exhausted"
  if let some b := (← readerMemo.get)[c]? then return b
  readerMemo.modify (·.insert c false)
  let some (.defnInfo d) := (← getEnv).find? c | return false
  if d.value.approxDepth.toNat > 200 || d.value.sizeWithoutSharing > 4000 then return false
  let bad := [``modify, ``MonadStateOf.set, ``MonadState.set, ``set, ``StateT.set,
    ``MonadStateOf.modifyGet, ``MonadState.modifyGet, ``modifyGet, ``modifyThe]
  let mut ok := true
  if d.value.approxDepth.toNat > 200 || d.value.sizeWithoutSharing > 4000 then
    if (← featDebug.get) then logInfo m!"reader {c}: too large"
  for k in d.value.getUsedConstants do
    if bad.contains k then
      if (← featDebug.get) then logInfo m!"reader {c}: writes via {k}"
      ok := false; break
    if (← isProjectionFn k) && (`X86).isPrefixOf k && !(`X86.State).isPrefixOf k then
      -- an instance method of a binding or semantics class: a hook
      if let some info ← getProjectionFnInfo? k then
        let cls := info.ctorName.getPrefix.getString!
        if info.fromClass && (cls == "Binding" || cls == "Semantics") then
          if (← featDebug.get) then logInfo m!"reader {c}: hook {k}"
          ok := false; break
    if (`X86).isPrefixOf k && k != c then
      if (← isGeneratedDef k).isSome then
        unless ← isPureReader (fuel := fuel) k do
          if (← featDebug.get) then logInfo m!"reader {c}: callee {k}"
          ok := false; break
  readerMemo.modify (·.insert c ok)
  return ok
termination_by structural fuel

/-- `e` (after `let`s, and reads of the processor or of reader helpers) branches on the bound
variable `i`. -/
def guardAt (e : Expr) (i : Nat) (fuel : Nat := 1000000) : MetaM Bool := do
  let fuel + 1 := fuel | throwError "guardAt: fuel exhausted"
  let e := e.consumeMData
  match e with
  | .letE _ _ _ b _ => guardAt (fuel := fuel) b (i + 1)
  | _ =>
    if e.isAppOfArity ``Bind.bind 6 then
      let xa := (e.getArg! 4).headBeta
      if let .lam _ _ b _ := (e.getArg! 5).consumeMData then
        let reads ← if isGet xa then pure true else
          match xa.getAppFn.constName? with
          | some c => if (`X86).isPrefixOf c && !xa.hasLooseBVars then isPureReader c else pure false
          | none => pure false
        if reads then return ← guardAt (fuel := fuel) b (i + 1)
    if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then return (e.getArg! 1).hasLooseBVar i
    if let some c := e.getAppFn.constName? then
      if isMatcherCore (← getEnv) c then return e.getAppArgs.any (·.hasLooseBVar i)
    return false
termination_by structural fuel

/-- `t = (fixC E x).F` for a field `F` that `fixC` fixes: the value `E.c.F` and the equation
`t = E.c.F`. The equation is a lemma over variables `E`, `x` applied to the actual ones, so the
kernel checks it without evaluating the controls (a definitional comparison of `fixC P1 a` with
`P1.c`, both under the same projection, would evaluate the whole control state). -/
def fixCField? (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let some c := t.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? c | return none
  unless t.getAppNumArgs == info.numParams + 1 do return none
  let s := t.appArg!
  unless s.isAppOfArity ``Frame.fixC 3 && !t.hasLooseBVars do return none
  let E := s.getArg! 1
  let x := s.getArg! 2
  let Ety ← inferType E
  let xty ← inferType x
  withLocalDeclD `E Ety fun e => withLocalDeclD `a xty fun a => do
    let s' := mkApp3 s.getAppFn (s.getArg! 0) e a
    let some u ← unfoldDefinition? s' | return none
    let u ← whnfCore u
    unless u.isAppOf info.ctorName do return none
    let fld := u.getArg! (info.numParams + info.i)
    if mentionsFVar fld a.fvarId! || fld.hasLooseBVars then return none
    let pf ← mkExpectedTypeHint (← mkEqRefl fld) (← mkEq (mkApp t.appFn! s') fld)
    let lem ← mkLambdaFVars #[e, a] pf
    return some (fld.replaceFVar e E, mkApp2 lem E x)

/-- The distinct subterms of `e` that project a field out of `fixC E x` (no loose bound variables). -/
def fixCProjs (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (v, a) => (v.insert e, a)
  if e.isApp && e.appArg!.isAppOfArity ``Frame.fixC 3 && !e.hasLooseBVars then
    modify fun (v, a) => (v, a.push e)
  match e with
  | .app f a => fixCProjs f; fixCProjs a
  | .lam _ t b _ | .forallE _ t b _ => fixCProjs t; fixCProjs b
  | .letE _ t v b _ => fixCProjs t; fixCProjs v; fixCProjs b
  | .mdata _ b | .proj _ _ b => fixCProjs b
  | _ => pure ()
termination_by structural e

/-- `p` with every projection `(fixC E x).F` of a fixed control field replaced by its value `E.c.F`
(`fixCField?`), and a proof of `p = p'` (none when nothing is replaced). Guards over the fixed
controls become closed: `Nat` literal arithmetic (in `whnf` and in the kernel) refuses terms with
free variables, so the open form does not evaluate. -/
def substFixCEq (p : Expr) : MetaM (Expr × Option Expr) := do
  let ((), (_, cands)) := (fixCProjs p).run ({}, #[])
  let mut pairs : Array (Expr × Expr × Expr) := #[]
  for t in cands do
    if let some (v, h) ← fixCField? t then pairs := pairs.push (t, v, h)
  if pairs.isEmpty then return (p, none)
  let rep (f : Nat → Expr) : Expr := p.replace fun s => (pairs.findIdx? (·.1 == s)).map f
  let p' := rep fun i => pairs[i]!.2.1
  let decls ← pairs.mapIdxM fun i (t, _, _) => do return (Name.mkSimple s!"z{i}", ← inferType t)
  let M ← withLocalDeclsDND decls fun zs => mkLambdaFVars zs (rep fun i => zs[i]!)
  let mut h ← mkEqRefl M
  for (_, _, e) in pairs do h ← mkCongr h e
  return (p', some (← mkExpectedTypeHint h (← mkEq p p')))

/-- The continuation is an immediate guard: after `let`s (join points) it branches on its argument.
Only there does inlining a reader pay. -/
def branchesOnArg (k : Expr) : MetaM Bool := do
  let .lam _ _ b _ := k.consumeMData | return false
  guardAt b 0

/-- `(y >>= g) >>= k = y >>= fun a => g a >>= k` in the computation's own monad. -/
def assocEq (y g k : Expr) : MetaM Expr := do
  let some mi ← monadInfoCore? (← inferType y) | throwError "assoc: not a computation"
  mkAppM (if mi.isPartial then ``pbind_assoc else ``sbind_assoc) #[y, g, k]

/-- `y >>= K` with the monad and instance of the bind application `proto`. -/
def mkBindLike (proto y K : Expr) : MetaM Expr := do
  let args := proto.getAppArgs
  let α := (← whnfR (← inferType y)).appArg!
  let β := (← inferType K).bindingBody!.appArg!
  return mkAppN proto.getAppFn #[args[0]!, args[1]!, α, β, y, K]

/-- The Bool atoms (free variables, or projections of them) a stuck term `d` mentions, first
occurrences first. -/
def boolAtoms (d : Expr) : MetaM (Array Expr) := do
  let rec isAtom (e : Expr) : Bool := match e with
    | .fvar _ => true
    | .proj _ _ b => isAtom b
    | .app f a => (f.getAppFn.isConst && isAtom a)
    | _ => false
  let mut out : Array Expr := #[]
  let mut todo : List Expr := [d]
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty && out.size < 4 do
    let e := todo.head!
    todo := todo.tail!
    if seen.contains e || e.hasLooseBVars then continue
    seen := seen.insert e
    if isAtom e then
      if (← whnfR (← inferType e)).isConstOf ``Bool then
        out := out.push e
        continue
    match e with
    | .app f a => todo := todo ++ [f, a]
    | .mdata _ b | .proj _ _ b => todo := todo ++ [b]
    | _ => pure ()
  return out

/-- `D = b` by evaluation, splitting on the Bool atoms `atoms` where evaluation is stuck. -/
def decideBySplit (D : Expr) (atoms : List Expr) (fuel : Nat := 1000000) : MetaM (Option (Bool × Expr)) := do
  let fuel + 1 := fuel | throwError "decideBySplit: fuel exhausted"
  let d ← whnfD D
  let lit := if d.isConstOf ``Bool.true then some true
    else if d.isConstOf ``Bool.false then some false else none
  if let some b := lit then
    let bE := mkConst (if b then ``Bool.true else ``Bool.false)
    let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) bE
    return some (b, ← mkExpectedTypeHint refl (← mkEq D bE))
  match atoms with
  | [] => return none
  | t :: rest =>
    let Dabs ← kabstract D t
    unless Dabs.hasLooseBVars do return ← decideBySplit (fuel := fuel) D rest
    let some (bf, pf) ← decideBySplit (fuel := fuel) (Dabs.instantiate1 (mkConst ``Bool.false)) rest | return none
    let some (bt, pt) ← decideBySplit (fuel := fuel) (Dabs.instantiate1 (mkConst ``Bool.true)) rest | return none
    unless bf == bt do return none
    let bE := mkConst (if bf then ``Bool.true else ``Bool.false)
    let motive := Expr.lam `x (mkConst ``Bool)
      (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) Dabs bE) .default
    let pf' := mkApp4 (mkConst ``Bool.rec [Level.zero]) motive pf pt t
    return some (bf, ← mkExpectedTypeHint pf' (← mkEq D bE))
termination_by structural fuel

/-- The guard `c` (decided by `inst`) evaluates, with the fixed controls substituted in frame mode
(`substFixCEq`) and, where evaluation is stuck on free Bool atoms, by cases on them (both cases
giving the same value): its value `b` and a proof of `decide c = b`. -/
def decideGuard? (frame : Bool) (c inst : Expr) : MetaM (Option (Bool × Expr)) := do
  let D := mkApp2 (mkConst ``Decidable.decide) c inst
  let (D', hD) ← if frame then substFixCEq D else pure (D, none)
  let d ← whnfD D'
  let lit := if d.isConstOf ``Bool.true then some true
    else if d.isConstOf ``Bool.false then some false else none
  let res ← match lit with
    | some b =>
      let bE := mkConst (if b then ``Bool.true else ``Bool.false)
      let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) bE
      pure (some (b, ← mkExpectedTypeHint refl (← mkEq D' bE)))
    | none =>
      let atoms ← boolAtoms d
      if atoms.isEmpty then pure none else decideBySplit D' atoms.toList
  let some (b, pf) := res | return none
  match hD with
  | none => return some (b, pf)
  | some hD => return some (b, ← mkEqTrans hD pf)

/-- For `normReader`: the guard would evaluate once the walker fixes the controls of the states it
reads (each state variable `s` becomes `fixC E s`, as `walkGet` does). Only a heuristic for moving
the continuation; the walker decides the guard itself, with proof. -/
def guardWouldDecide (frameE : Option Expr) (c inst : Expr) : MetaM Bool := do
  let some E := frameE | return (← decideGuard? false c inst).isSome
  let mut c := c
  let mut inst := inst
  for fv in (Lean.collectFVars (Lean.collectFVars {} c) inst).fvarIds do
    let ty ← instantiateMVars (← fv.getType)
    if ty.isAppOfArity ``X86.State 1 then
      let r := mkApp3 (mkConst ``Frame.fixC) ty.appArg! E (.fvar fv)
      c := c.replaceFVarId fv r
      inst := inst.replaceFVarId fv r
  return (← decideGuard? true c inst).isSome

/-- `e` fails at once: a `throw`, or a `Report_*` helper (possibly lifted), possibly after one
computation of its argument (`Std.Bits.Zero 32 >>= fun z => liftM (Report_GP z)`) or followed by
anything. Only a gate for `tryAlwaysFails`, which evaluates; kept shallow so that a long block that
merely ends in a `throw` is not evaluated. -/
def isFailLeaf (e : Expr) (depth : Nat := 2) : Bool :=
  let isReport (e : Expr) : Bool := match e.getAppFn.constName? with
    | some c => (`X86.Helpers).isPrefixOf c && (c.toString.splitOn ".Report_").length > 1
    | none => false
  let e := e.headBeta.consumeMData
  match e.getAppFn.constName? with
  | some c => c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``throwThe ||
      isReport e || (c == ``liftM && e.getAppNumArgs > 0 && isReport e.appArg!) ||
      (match depth with
        | 0 => false
        | depth + 1 => c == ``Bind.bind && e.getAppNumArgs == 6 &&
          (isFailLeaf (e.getArg! 4) depth ||
            (!(e.getArg! 4).isAppOf ``Bind.bind && match (e.getArg! 5).consumeMData with
              | .lam _ _ b _ => isFailLeaf b 0
              | _ => false)))
  | none => false
termination_by depth

/-- `x >>= k` (built like `proto`) with the reads of reader helpers in `x` floated out: an equal
computation and the equation. Readers are inlined only inside `x`; `k` is applied at the leaves. -/
def normReader (proto x k : Expr) (fuel : Nat) (frameE : Option Expr := none) :
    MetaM (Expr × Expr) := do
  let x := x.headBeta.consumeMData
  let lhs ← mkBindLike proto x k
  let stop : MetaM (Expr × Expr) := do return (lhs, ← mkEqRefl lhs)
  let fuel' + 1 := fuel | return ← stop
  if (← IO.getEnv "GENPAIR_TRACE").isSome then
    progressLog s!"    normReader {fuel}: {x.getAppFn.constName?.getD `other} {x.getAppNumArgs}"
  if x.isAppOfArity ``Pure.pure 4 then
    let rhs := (mkApp k (x.getArg! 3)).headBeta
    -- by the `pure_bind` lemma, not by `rfl` at the instance: the kernel would compare the two
    -- sides by unfolding the continuation
    let some mi ← monadInfoCore? (← inferType x) | return ← stop
    let e ← mkAppOptM (if mi.isPartial then ``ppure_bind else ``spure_bind)
      #[none, none, none, none, some (x.getArg! 3), some k]
    let e ← mkExpectedTypeHint e (← mkEq lhs rhs)
    -- the continuation at the value may now normalize further (a guard on the value)
    if rhs.isAppOfArity ``Bind.bind 6 && fuel > 1 then
      let (rhs2, e2) ← normReader proto (rhs.getArg! 4) (rhs.getArg! 5) fuel' frameE
      return (rhs2, ← mkEqTrans e (← mkExpectedTypeHint e2 (← mkEq rhs rhs2)))
    return (rhs, e)
  if x.isAppOfArity ``Bind.bind 6 then
    let y := x.getArg! 4
    let g := x.getArg! 5
    let e1 ← assocEq y g k
    let K := (← inferType e1).appArg!.appArg!
    let .lam an aty _ _ := K | return ← stop
    let (K', eK) ← withLocalDecl an .default aty fun a => do
      let (r, e) ← normReader proto (mkApp g a).headBeta k fuel' frameE
      return (← mkLambdaFVars #[a] r, ← mkLambdaFVars #[a] e)
    let fn := (← mkBindLike proto y K').appFn!
    let e2 ← mkCongrArg fn (← mkFunExt eK)
    if isGet y then
      return (← mkBindLike proto y K', ← mkEqTrans e1 e2)
    let (rhs, e3) ← normReader proto y K' fuel' frameE
    return (rhs, ← mkEqTrans e1 (← mkEqTrans e2 e3))
  if x.isAppOfArity ``ite 5 then
    let some mi ← monadInfoCore? (← inferType x) | return ← stop
    -- `k` moves into the branches only when that does not copy it: the guard evaluates (the walker
    -- keeps one branch) or a branch fails at once.
    let push := isFailLeaf (x.getArg! 3).headBeta || isFailLeaf (x.getArg! 4).headBeta ||
        (← guardWouldDecide frameE (x.getArg! 1) (x.getArg! 2))
    if (← IO.getEnv "GENPAIR_TRACE").isSome then
      progressLog s!"    normReader ite push {push}: {(toString (← ppExpr (x.getArg! 1))).take 100} | then {(toString (← ppExpr (x.getArg! 3))).take 120}"
    unless push do
      return ← stop
    let e1 ← mkAppOptM (if mi.isPartial then ``pite_bind else ``site_bind)
      #[none, none, none, none, some (x.getArg! 1), some (x.getArg! 2), some (x.getArg! 3),
        some (x.getArg! 4), some k]
    let I := (← inferType e1).appArg!
    -- normalize the branches that do not fail at once (a check's later checks live there)
    let norm (b : Expr) : MetaM (Expr × Expr) := do
      if isFailLeaf b.headBeta then
        let l ← mkBindLike proto b k
        return (l, ← mkEqRefl l)
      normReader proto b k fuel' frameE
    let (rx, ex) ← norm (x.getArg! 3)
    let (ry, ey) ← norm (x.getArg! 4)
    let head := mkAppN I.getAppFn (I.getAppArgs.extract 0 3)
    let e2 ← mkCongr (← mkCongrArg head ex) ey
    return (mkApp2 head rx ry, ← mkEqTrans e1 e2)
  let some c := x.getAppFn.constName? | return ← stop
  if c == ``X86.Runtime.assert then
    let some body ← unfoldDefinition? x | return ← stop
    let (rhs, e) ← normReader proto body k fuel' frameE
    return (rhs, ← mkExpectedTypeHint e (← mkEq lhs rhs))
  unless (`X86).isPrefixOf c do return ← stop
  unless (← isGeneratedDef c).isSome do return ← stop
  unless ← isPureReader c do return ← stop
  let some body ← unfoldDefinition? x | return ← stop
  let body ← zetaReduce body
  let (rhs, e) ← normReader proto body k fuel' frameE
  return (rhs, ← mkExpectedTypeHint e (← mkEq lhs rhs))
termination_by structural fuel

/-- `x` (a computation in the monad `mi`) returns a value `v` that does not depend on the state,
from every state, without changing it: `v` and `∀ a, x a = (ok v, a)` (or `some (ok v, a)`). -/
def constValue? (x : Expr) : MetaM (Option (Expr × Expr)) := do
  let some mi ← monadInfoCore? (← inferType x) | return none
  withLocalDeclD `a (stateType mi.sig) fun a => do
    let r ← whnfD (mkApp x a)
    let some p ← (if mi.isPartial then
        (if r.isAppOfArity ``Option.some 2 then some <$> whnfD r.appArg! else pure none)
      else pure (some r)) | return none
    unless p.isAppOfArity ``Prod.mk 4 && p.getArg! 3 == a do return none
    let res ← whnfD (p.getArg! 2)
    unless res.isAppOfArity ``Except.ok 3 do return none
    let v := res.appArg!
    if mentionsFVar v a.fvarId! then return none
    let rhs ← if mi.isPartial then mkAppM ``Option.some #[← mkAppM ``Prod.mk #[res, a]]
      else mkAppM ``Prod.mk #[res, a]
    let h ← mkLambdaFVars #[a] (← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq (mkApp x a) rhs))
    return some (v, h)

initialize statelessMemo : IO.Ref (Std.HashMap Name Bool) ← IO.mkRef {}

/-- `c` is a pure reader that does not even read the processor (`Bit`, `Std.Bits.Zero`, ...): its
value depends on its arguments only, so inlining it keeps the value visible to the continuation. -/
def isStateless (c : Name) (fuel : Nat := 1000000) : MetaM Bool := do
  let fuel + 1 := fuel | throwError "isStateless: fuel exhausted"
  if let some b := (← statelessMemo.get)[c]? then return b
  statelessMemo.modify (·.insert c false)
  unless ← isPureReader c do return false
  let some (.defnInfo d) := (← getEnv).find? c | return false
  let gets := [``MonadState.get, ``MonadStateOf.get, ``get, ``getThe, ``StateT.get, ``modifyGet,
    ``MonadStateOf.modifyGet, ``MonadState.modifyGet]
  let mut ok := true
  for k in d.value.getUsedConstants do
    if gets.contains k then ok := false; break
    if (← isGeneratedDef k).isSome && k != c then
      unless ← isStateless (fuel := fuel) k do ok := false; break
  statelessMemo.modify (·.insert c ok)
  return ok
termination_by structural fuel

/-- `xa` calls a small generated check: a `Unit` computation that can fail at once (it uses a
`throw` or a `Report_*` helper). Inlined in frame mode so that a check that fails in user mode
(`CPL ≠ 0 → #GP`) kills the continuation. -/
def isChecker (xa : Expr) : MetaM Bool := do
  let xa := xa.headBeta.consumeMData
  let some c := xa.getAppFn.constName? | return false
  unless (`X86).isPrefixOf c do return false
  let some n ← isGeneratedDef c | return false
  unless xa.getAppNumArgs == n do return false
  let some (.defnInfo d) := (← getEnv).find? c | return false
  if d.value.sizeWithoutSharing > 3000 then return false
  let some mi ← monadInfoCore? (← inferType xa) | return false
  let α ← whnfR mi.alpha
  unless α.isConstOf ``Unit || α.isAppOf ``PUnit do return false
  return d.value.getUsedConstants.any fun k =>
    k == ``MonadExcept.throw || k == ``MonadExceptOf.throw || k == ``throwThe ||
      ((`X86.Helpers).isPrefixOf k && (k.toString.splitOn ".Report_").length > 1)

/-- `xa >>= k` at a guard, normalized when `xa` is a reader, a `pure` (so `k` sees the value), or
(in frame mode) an `ite` whose guard evaluates (so the continuation moves into the branches); with
`checker`, `xa` is a check (`isChecker`) unfolded in place. -/
def readerBind? (proto xa k : Expr) (frameE : Option Expr := none) (checker := false) :
    MetaM (Option (Expr × Expr)) := do
  let xa := xa.headBeta.consumeMData
  if xa.isAppOfArity ``Pure.pure 4 then
    return some (← normReader proto xa k 1 frameE)
  if frameE.isSome && xa.isAppOfArity ``ite 5 then
    if (← decideGuard? true (xa.getArg! 1) (xa.getArg! 2)).isSome then
      return some (← normReader proto xa k 1 frameE)
    return none
  -- the rest of an inlined reader (after a guard was decided)
  if frameE.isSome && xa.isAppOfArity ``Bind.bind 6 then
    let (rhs, eq) ← normReader proto xa k 64 frameE
    if rhs == (← mkBindLike proto xa k) then return none
    return some (rhs, eq)
  let some c := xa.getAppFn.constName? | return none
  unless (`X86).isPrefixOf c && (← isGeneratedDef c).isSome do return none
  if checker then
    let some body ← unfoldDefinition? xa | return none
    let (rhs, eq) ← normReader proto (← zetaReduce body) k 64 frameE
    return some (rhs, ← mkExpectedTypeHint eq (← mkEq (← mkBindLike proto xa k) rhs))
  unless ← isPureReader c do return none
  let (rhs, eq) ← normReader proto xa k 64 frameE
  return some (rhs, eq)

/-! ## Ctx frames -/

def ctxN (n : Name) : Name := `LinuxUserProofs.Generated.Ctx ++ n

/-- The type of the binder `hn` of `c`, after the earlier binders are given by name. -/
def binderTypeNamed (c : Name) (args : List (Name × Expr)) (hn : Name) : MetaM Expr := do
  let info ← getConstInfo c
  let mut ty := info.type
  while ty.isForall do
    let .forallE n d b _ := ty | unreachable!
    if n == hn then return d
    match args.lookup n with
    | some v => ty := b.instantiate1 v
    | none => throwError "binderTypeNamed {c}: no argument for {n}"
  throwError "binderTypeNamed {c}: no binder {hn}"

/-- Ctx frames: a proof that the error `e` is not a raised page fault (`¬ IsPFErr e`): a raise of a
record whose vector evaluates to another one, or is the vector of a known fact (`ctx.npf`). -/
def ctxNotPF? (ctx : Ctx) (e : Expr) : MetaM (Option Expr) := do
  let e' ← whnfD e
  unless e'.isAppOfArity ``X86.Runtime.Error.raised 2 do return none
  let v ← whnfD e'.appArg!
  unless v.isAppOfArity ``X86.Exception.Exception_Info 1 do return none
  let f := v.appArg!
  let lem := ctxN `not_isPFErr
  let hvTy ← binderTypeNamed lem [(`f, f)] `hv
  let some (_, lhs, _) := hvTy.eq? | return none
  let hv? ← do
    if (← whnfD lhs).isConstOf ``Bool.false then
      pure (some (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)))
    else
      let mut found := none
      for hp in ctx.npf do
        if ← withNewMCtxDepth (isDefEq (← inferType hp) hvTy) then
          found := some hp
          break
      pure found
  let some hv := hv? | return none
  return some (mkApp2 (mkConst lem) f hv)

/-- `x a` evaluates to `(.error e, a)` (or `some` of it) with `e` not depending on `a`: `e`. -/
def errOf? (mi : MInfo) (x : Expr) : MetaM (Option Expr) := do
  let st := stateType mi.sig
  withLocalDecl `a .default st fun a => do
    let mut xa := mkApp x a
    for _ in [:64] do
      xa ← whnfCore xa
      let isPair := xa.isAppOfArity ``Prod.mk 4
      let isSomePair := xa.isAppOfArity ``Option.some 2 && xa.appArg!.isAppOfArity ``Prod.mk 4
      if isPair || isSomePair then break
      match ← unfoldDefinition? xa with
      | some e => xa := e
      | none => break
    let pr := if xa.isAppOfArity ``Option.some 2 then xa.appArg! else xa
    unless pr.isAppOfArity ``Prod.mk 4 do return none
    let r ← whnfD (pr.getArg! 2)
    unless r.isAppOfArity ``Except.error 3 && (pr.getArg! 3) == a do return none
    let e := r.appArg!
    if mentionsFVar e a.fvarId! then return none
    return some e


/-- Ctx frames: an always-failing leaf needs user mode unless its error is not raised. -/
def ctxErrLeaf (ctx : Ctx) (mi : MInfo) (x e h : Expr) : MetaM (FL × FL × Expr) := do
  let top : FL := FL.top
  let base := [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`t, top.toExpr),
    (`e, e), (`h, h)]
  let rb ← whnfD (mkApp2 (mkConst (ctxN `isRaised)) mi.eps e)
  if rb.isConstOf ``Bool.false then
    let he := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
    let pf ← appNamed (relName mi.isPartial `LinuxUserProofs.Generated.err_rel_nr
      `LinuxUserProofs.Generated.perr_rel_nr) [] (base ++ [(`he, he)])
    return (FL.none, top, pf)
  -- a raise of another vector is not a page fault
  if mi.eps.isConstOf ``X86.Exception then
    if let some he ← ctxNotPF? ctx e then
      let pf ← appNamed (ctxN (if mi.isPartial then `perr_rel_npf else `err_rel_npf)) []
        (base ++ [(`he, he)])
      return (FL.none, top, pf)
  let pf ← appNamed (relName mi.isPartial ``err_rel ``perr_rel) [] base
  return (⟨false, false, true⟩, top, pf)

/-- Ctx frames: a proof that the total leaf `x` never raises, `∀ a, raisedR (x a).1 = false`. -/
def ctxConstNr (mi : MInfo) (x : Expr) : MetaM (Option Expr) := do
  let st := stateType mi.sig
  let falseRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
  withLocalDecl `a .default st fun a => do
    let r := mkApp3 (mkConst ``Prod.fst [0, 0])
      (mkApp2 (mkConst ``Except [0, 0]) (mkApp (mkConst ``X86.Runtime.Error) mi.eps) mi.alpha)
      st (mkApp x a)
    if mi.eps.isConstOf ``Empty then
      return some (← mkLambdaFVars #[a] (mkApp2 (mkConst (ctxN `raisedR_empty)) mi.alpha r))
    let lhs := mkApp3 (mkConst (ctxN `raisedR)) mi.eps mi.alpha r
    if ← withNewMCtxDepth (isDefEq lhs (mkConst ``Bool.false)) then
      return some (← mkLambdaFVars #[a] falseRefl)
    -- a widened result of a computation without source exceptions
    let m ← mkFreshExprMVar (mkApp2 (mkConst ``Except [0, 0])
      (mkApp (mkConst ``X86.Runtime.Error) (mkConst ``Empty)) mi.alpha)
    let w ← mkAppM ``Except.mapError #[mkApp (mkConst ``X86.Runtime.Error.widen) mi.eps, m]
    if ← isDefEq r w then
      let m ← instantiateMVars m
      unless m.hasMVar do
        return some (← mkLambdaFVars #[a] (mkApp3 (mkConst (ctxN `raisedR_widen)) mi.eps mi.alpha m))
    return none

/-- Ctx frames: `u.clean` for a processor read in user mode. -/
def ctxCleanOf (σ s u : Expr) : Expr := mkApp3 (mkConst (ctxN `User.clean)) σ s u

/-- Unfold `e` (beta, projections, lets, then definitions) until its head is `stop`. -/
def unfoldToHead (e : Expr) (stop : Name) (fuel : Nat := 8) : MetaM (Option Expr) := do
  let e ← whnfCore (← zetaReduce (← instantiateMVars e))
  if e.isAppOf stop then return some e
  let fuel' + 1 := fuel | return none
  let some e' ← unfoldDefinition? e | return none
  unfoldToHead e' stop fuel'
termination_by structural fuel

/-- Ctx frames: whether the value `v` is the field `fld` of a processor read in user mode. -/
def ctxCleanRead? (ctx : Ctx) (σ : Expr) (fld : Expr → Expr) (v : Expr) : MetaM (Option Expr) := do
  for (s, u) in ctx.clean do
    if ← withNewMCtxDepth (isDefEq v (fld s)) then return some u
  let _ := σ
  return none

/-- Ctx frames: a proof that TF (`k = 8`) or RF (`k = 16`) stays clear from `a.RFLAGS` to `v`,
`P a.RFLAGS → P v`. -/
def ctxFlagKeep (ctx : Ctx) (σ a : Expr) (k : Nat) (v : Expr) (fuel : Nat := 1000000) : MetaM (Option Expr) := do
  let fuel + 1 := fuel | throwError "ctxFlagKeep: fuel exhausted"
  let P := mkConst (if k == 8 then ``Prelude.RFLAGS.TrapFlagClear else ``Prelude.RFLAGS.ResumeFlagClear)
  let aR := mkApp2 (mkConst ``X86.State.RFLAGS) σ a
  let idP (w : Expr) : MetaM Expr := withLocalDecl `h .default (mkApp P aR) fun h => do
    let _ := w
    mkLambdaFVars #[h] h
  let v ← whnfCore (← zetaReduce (← instantiateMVars v))
  if ← withReducible (isDefEq v aR) then return some (← idP v)
  if let some v' ← unfoldToHead v ``X86.Runtime.setSlice then
    if v'.getAppNumArgs == 5 then
      let x := v'.getArg! 1
      let lo ← whnfD (v'.getArg! 2)
      let w ← whnfD (v'.getArg! 3)
      let val := v'.getArg! 4
      if let (some lo', some w') := (lo.rawNatLit? <|> lo.nat?, w.rawNatLit? <|> w.nat?) then
        if k < lo' || lo' + w' ≤ k then
          if let some inner ← ctxFlagKeep (fuel := fuel) ctx σ a k x then
            let lemma := ctxN (if k == 8 then `tf_setSlice else `rf_setSlice)
            -- the side condition `decide (k < lo ∨ lo + w ≤ k) = true` is checked by the kernel
            let hc := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
            return some (← withLocalDecl `h .default (mkApp P aR) fun h => do
              let ih := mkApp inner h
              mkLambdaFVars #[h] (mkAppN (mkConst lemma) #[x, lo, w, val, hc, ih]))
  if let some u ← ctxCleanRead? ctx σ (fun s => mkApp2 (mkConst ``X86.State.RFLAGS) σ s) v then
    let s := (← inferType u).appArg!
    let pf := mkApp3 (mkConst (ctxN (if k == 8 then `Clean.tf else `Clean.rf))) σ s (ctxCleanOf σ s u)
    return some (← withLocalDecl `h .default (mkApp P aR) fun h => mkLambdaFVars #[h] pf)
  return none
termination_by structural fuel

/-- Ctx frames: a proof of `P (a.f) → P (b.f)` for a Boolean field that must stay `false`
(`P x := x = false`), given by its projection `fld`. -/
def ctxBoolKeep (ctx : Ctx) (σ a b : Expr) (fld : Expr → Expr) (cleanProj : Name) :
    MetaM (Option Expr) := do
  let bf := mkConst ``Bool.false
  let eqF (x : Expr) := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) x bf
  let va := fld a
  let vb ← whnfCore (fld b)
  withLocalDecl `h .default (eqF va) fun h => do
    if ← withReducible (isDefEq vb va) then return some (← mkLambdaFVars #[h] h)
    let vb' ← whnfD vb
    if vb'.isConstOf ``Bool.false then
      return some (← mkLambdaFVars #[h] (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) bf))
    -- a field of a nested record that the update rebuilds around it (`{s.Event_Blocked with …}`)
    if ← isDefEq vb' (← whnfD va) then return some (← mkLambdaFVars #[h] h)
    if let some u ← ctxCleanRead? ctx σ fld vb then
      let s := (← inferType u).appArg!
      return some (← mkLambdaFVars #[h] (mkApp3 (mkConst (ctxN cleanProj)) σ s (ctxCleanOf σ s u)))
    return none

/-- Ctx frames: whether the update `f` keeps user mode with a clean context, and the `Keeps`
proof. -/
def ctxKeeps (ctx : Ctx) (σ f : Expr) : MetaM (Bool × Expr) := do
  let st := stateType σ
  let pf? ← withLocalDecl `a .default st fun a => do
    let userA := mkApp2 (mkConst (ctxN `User)) σ a
    withLocalDecl `u .default userA fun u => do
      let b0 ← whnfCore (mkApp f a).headBeta
      let b ← if b0.isAppOf ``X86.State.mk then pure b0 else whnfD b0
      let proj (fld : Name) (x : Expr) := mkApp2 (mkConst (``X86.State ++ fld)) σ x
      let eb (fld : Name) (x : Expr) :=
        mkApp (mkConst (``X86.Helpers.Event_Blocked_Record ++ fld)) (proj `Event_Blocked x)
      -- CPL and the pending event
      let int := mkConst ``Int
      let three := toExpr (3 : Int)
      let cplA := proj `CPL a
      let cplPf? ← withLocalDecl `h .default (mkApp3 (mkConst ``Eq [Level.one]) int cplA three) fun h => do
        if ← withReducible (isDefEq (← whnfCore (proj `CPL b)) cplA) then return some (← mkLambdaFVars #[h] h)
        return none
      let evTy := mkConst ``X86.Helpers.Asynchronous_Event_Type
      let noEv := mkConst ``X86.Helpers.Asynchronous_Event_Type.No_Event
      let evA := proj `Current_Event a
      let evPf? ← withLocalDecl `h .default (mkApp3 (mkConst ``Eq [Level.one]) evTy evA noEv) fun h => do
        let vb ← whnfCore (proj `Current_Event b)
        if ← withReducible (isDefEq vb evA) then return some (← mkLambdaFVars #[h] h)
        if (← whnfD vb).isConstOf ``X86.Helpers.Asynchronous_Event_Type.No_Event then
          return some (← mkLambdaFVars #[h] (mkApp2 (mkConst ``Eq.refl [Level.one]) evTy noEv))
        return none
      -- the code segment
      let flat := mkConst ``X86Proofs.FlatCode64
      let csA := proj `CS a
      let csPf? ← withLocalDecl `h .default (mkApp flat csA) fun h => do
        let vb ← whnfCore (proj `CS b)
        if ← withReducible (isDefEq vb csA) then return some (← mkLambdaFVars #[h] h)
        if let some u' ← ctxCleanRead? ctx σ (proj `CS) vb then
          let s := (← inferType u').appArg!
          return some (← mkLambdaFVars #[h] (mkApp3 (mkConst (ctxN `Clean.cs)) σ s (ctxCleanOf σ s u')))
        return none
      let rfl8? ← ctxFlagKeep ctx σ a 8 (proj `RFLAGS b)
      let sti? ← ctxBoolKeep ctx σ a b (eb `STI_BLOCKING) `Clean.sti
      let movss? ← ctxBoolKeep ctx σ a b (eb `MOVSS_BLOCKING) `Clean.movss
      let l1? ← ctxBoolKeep ctx σ a b (proj `Debug_Single_Step_Trap_Detected) `Clean.singleStep
      let l2? ← ctxBoolKeep ctx σ a b (proj `Debug_Task_Switch_Trap_Detected) `Clean.taskSwitch
      let l3? ← ctxBoolKeep ctx σ a b (proj `Debug_Breakpoint_Trap_Detected) `Clean.breakpoint
      let l4? ← ctxBoolKeep ctx σ a b (proj `Debug_Bus_Lock_Trap_Detected) `Clean.busLock
      let parts := #[cplPf?, evPf?, csPf?, rfl8?, sti?, movss?, l1?, l2?, l3?, l4?]
      if parts.any (·.isNone) then
        if (← IO.getEnv "GENPAIR_TRACE").isSome then
          progressLog s!"  ctx: the update loses user mode (parts {parts.map (·.isSome)})"
        return none
      let pf := mkAppN (mkConst (ctxN `User.of_parts)) (#[σ, a, b, u] ++ parts.map (·.get!))
      return some (← mkLambdaFVars #[a, u] pf)
  match pf? with
  | some h => return (false, mkApp3 (mkConst (ctxN `Keeps.keep)) σ f h)
  | none => return (true, mkApp2 (mkConst (ctxN `Keeps.change)) σ f)

/-- Ctx frames: `rethrows_of`/`prethrows_of` for a handler, each case by `rfl`. -/
def proveRethrows (mi : MInfo) (handler : Expr) : MetaM Expr := do
  let c := ctxN (if mi.isPartial then `prethrows_of else `rethrows_of)
  let f := mkAppN (mkConst c) #[mi.sig, mi.alpha, handler]
  let mut pf := f
  let mut ty ← inferType f
  for _ in [:8] do
    let .forallE _ hty b _ := ty | throwError "ctx try: rethrows"
    let p ← forallTelescope hty fun xs eq => do
      let lhs := eq.appFn!.appArg!
      let rhs := eq.appArg!
      unless ← isDefEq lhs rhs do
        throwError "ctx try: the handler does not rethrow{indentExpr lhs}"
      mkLambdaFVars xs (← mkEqRefl lhs)
    pf := mkApp pf p
    ty := b.instantiate1 p
  return pf

/-- The body of a handler applied to a constructor: beta, then the matcher. -/
def reduceHandlerApp (e : Expr) : MetaM Expr := do
  let e := e.headBeta
  match ← reduceMatcher? e with
  | .reduced e' => return e'.headBeta
  | _ => return e

mutual

def walk (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := 1000000) : MetaM Res := do
  let fuel + 1 := fuel | throwError "walk: fuel exhausted"
  let x := x.consumeMData
  match x with
  | .letE n ty v b _ => walkLet (fuel := fuel) ctx mi n ty v b
  | .app .. => walkApp (fuel := fuel) ctx mi x
  | .const .. => walkApp (fuel := fuel) ctx mi x
  | .proj .. => walkApp (fuel := fuel) ctx mi x
  | .fvar fv =>
    match ctx.jps[fv]? with
    | some jp => return ⟨jp.r, jp.t, jp.proof⟩
    | none =>
      if let some v := ctx.lazyJps[fv]? then return ← lazyUse fv (walk (fuel := fuel) ctx mi v)
      throwError "free computation {x}"
  | _ => throwError "unsupported computation node: {← ppExpr x}"
termination_by structural fuel

def walkLet (ctx : Ctx) (mi : MInfo) (n : Name) (ty v b : Expr) (fuel : Nat := 1000000) : MetaM Res := do
  let fuel + 1 := fuel | throwError "walkLet: fuel exhausted"
  let isComp ← forallTelescope ty fun _ res => do return (← monadInfo? res)
  withLetDecl n ty v fun fv => do
    match isComp with
    | none =>
      let res ← walk (fuel := fuel) ctx mi (b.instantiate1 fv)
      return { res with pf := ← mkLetFVars #[fv] res.pf }
    | some _ =>
      -- A join point: prove it once for all arguments.
      let shared ← try
          some <$> lambdaTelescope v fun ys body => do
            let some bmi ← monadInfo? (← inferType body) | throwError "join point type"
            let res ← walk (fuel := fuel) ctx bmi body
            let hTy ← mkForallFVars ys (relType bmi ctx.E res.r res.t (mkAppN fv ys))
            let hPf ← mkLambdaFVars ys res.pf
            return (res.r, res.t, hTy, hPf)
        catch e =>
          if (← IO.getEnv "GENPAIR_TRACE").isSome then progressLog s!"    eager fail {fv.fvarId!.name}"
          if mi.frame && (← featLazy.get) then
            if (← IO.getEnv "GENPAIR_TRACE").isSome then
              progressLog s!"    poisoned {fv.fvarId!.name}: {((← e.toMessageData.toString).take 6000)}"
            -- poisoned: a live use fails with this error; a dead use is never walked
            lazyFailed.modify (·.insert fv.fvarId! ((← e.toMessageData.toString).take 200).toString)
            pure none
          else throw e
      let some (jr, jt, hTy, hPf) := shared | do
        -- frame mode: walk the join point where it is used
        let ctx' := { ctx with lazyJps := ctx.lazyJps.insert fv.fvarId! v }
        let res ← walk (fuel := fuel) ctx' mi (b.instantiate1 fv)
        return { res with pf := ← mkLetFVars #[fv] res.pf }
      withLetDecl (n.appendAfter "_rel") hTy hPf fun hv => do
        let ctx' := { ctx with jps := ctx.jps.insert fv.fvarId! ⟨hv, jr, jt⟩ }
        let res ← walk (fuel := fuel) ctx' mi (b.instantiate1 fv)
        return { res with pf := ← mkLetFVars #[fv, hv] res.pf }
termination_by structural fuel

def walkApp (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := 1000000) : MetaM Res := do
  let fuel + 1 := fuel | throwError "walkApp: fuel exhausted"
  unless (← featDebug.get) && (← IO.getEnv "GENPAIR_TRACE").isSome do return ← walkApp' (fuel := fuel) ctx mi x
  let hd := match x.getAppFn with
    | .const c _ => toString c | .fvar _ => "fvar" | .lam .. => "lam" | _ => "other"
  progressLog s!"    walk {ctx.owner}: {hd} {x.getAppNumArgs}"
  let t0 ← IO.monoMsNow
  let r ← try walkApp' (fuel := fuel) ctx mi x catch e =>
    progressLog s!"    fail {hd} in {(← IO.monoMsNow) - t0} ms"
    throw e
  progressLog s!"    done {hd} in {(← IO.monoMsNow) - t0} ms"
  return r
termination_by structural fuel

def walkApp' (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := 1000000) : MetaM Res := do
  let fuel + 1 := fuel | throwError "walkApp': fuel exhausted"
  let fn := x.getAppFn
  let args := x.getAppArgs
  match fn with
  | .lam .. => walk (fuel := fuel) ctx mi x.headBeta
  | .mdata _ f => walk (fuel := fuel) ctx mi (mkAppN f args)
  | .fvar fv =>
    match ctx.jps[fv]? with
    | some jp => return ⟨jp.r, jp.t, mkAppN jp.proof args⟩
    | none =>
      match ctx.lazyJps[fv]? with
      | some v => lazyUse fv (walk (fuel := fuel) ctx mi (v.beta args))
      | none => throwError "unknown local computation {fn}"
  | .const c lvls => walkConst (fuel := fuel) ctx mi x c lvls args
  | .proj _ i s =>
    match ← unfoldProjInst? x with
    | some x' => walk (fuel := fuel) ctx mi x'
    | none =>
      -- an instance defined as a constant: its field, read off the unfolded structure
      match ← projectCore? (← whnf s) i with
      | some f => walk (fuel := fuel) ctx mi (mkAppN f args).headBeta
      | none => throwError "projection: {← ppExpr x}"
  | _ => throwError "unsupported head: {← ppExpr x}"
termination_by structural fuel

/-- Ctx frames: `xa >>= k` where `xa` has a value lemma `famK ++ c` (`#gmctx_const`): walk only
`k v` (`bind_const`). -/
def tryCtxConstBind (ctx : Ctx) (mi : MInfo) (xa k α β : Expr) (fuel : Nat := 1000000) : MetaM (Option Res) := do
  let fuel + 1 := fuel | throwError "tryCtxConstBind: fuel exhausted"
  let xh := xa.headBeta
  let some c := xh.getAppFn.constName? | return none
  let some (_, fam) ← frameRef.get | return none
  let lem := fam.appendAfter "K" ++ c
  let some info := (← getEnv).find? lem | return none
  let lvls := xh.getAppFn.constLevels!
  let ty := info.type.instantiateLevelParams info.levelParams lvls
  let args := xh.getAppArgs
  let ty ← instantiateForall ty args
  let some v ← forallTelescope ty (fun _ body => do
      let some (_, _, rhs) := body.eq? | return none
      unless rhs.isAppOfArity ``Prod.mk 4 do return none
      let fst := rhs.getArg! 2
      unless fst.isAppOfArity ``Except.ok 3 do return none
      return some (fst.getArg! 2)) | return none
  if v.hasLooseBVars then return none
  let hx := mkAppN (mkConst lem lvls) args
  let rhs := (mkApp k v).headBeta
  if (← featDebug.get) || (← IO.getEnv "GENPAIR_TRACE").isSome then
    progressLog s!"  ctx: value of {c} fixed by {lem}"
  let res ← walk (fuel := fuel) ctx { mi with alpha := β } rhs
  let pf ← appNamed ``LinuxUserProofs.Generated.Ctx.bind_const []
    [(`σ, mi.sig), (`ε, mi.eps), (`E, ctx.E), (`α, α), (`β, β), (`r, res.r.toExpr),
      (`t, res.t.toExpr), (`x, xa), (`k, k), (`v, v), (`hx, hx), (`hk, res.pf)]
  return some ⟨res.r, res.t, pf⟩
termination_by structural fuel

def walkConst (ctx : Ctx) (mi : MInfo) (x : Expr) (c : Name) (lvls : List Level)
    (args : Array Expr) (fuel : Nat := 1000000) : MetaM Res := do
  let fuel + 1 := fuel | throwError "walkConst: fuel exhausted"
  let env ← getEnv
  let E := ctx.E
  let σ := mi.sig
  let base := [(`σ, σ), (`ε, mi.eps), (`E, E)]
  if c == ``Bind.bind && args.size == 6 then
    let xa := args[4]!
    let k := args[5]!
    let α := args[2]!
    let β := args[3]!
    if isGet xa then return ← walkGet (fuel := fuel) ctx mi β k
    if mi.cx && !mi.isPartial then
      if let some res ← tryCtxConstBind (fuel := fuel) ctx mi xa k α β then return res
    if !mi.frame then
      if let some res ← trySetvectorValid (fuel := fuel) ctx mi xa k β then return res
    else
      if let some res ← tryAlwaysFails ctx mi x xa then return res
      if (← featDebug.get) then
        let hd := xa.headBeta.getAppFn.constName?.getD `none
        if (`X86.Helpers.Is_End_Branch_Enabled).isPrefixOf hd || hd == ``Bind.bind then
          let g ← branchesOnArg k
          let r ← if (`X86).isPrefixOf hd then isPureReader hd else pure false
          logInfo m!"bind in {ctx.owner}: head {hd}, guard {g}, reader {r}, k = {← ppExpr k}"
      if (← featReader.get) && !mi.xf then
        let hd := xa.headBeta.getAppFn.constName?.getD .anonymous
        if hd == ``liftM || hd == ``MonadLiftT.monadLift || hd == ``MonadLift.monadLift then
          if let some (v, h) ← constValue? xa then
            let e ← mkAppOptM (if mi.isPartial then ``pconst_bind else ``sconst_bind)
              #[none, none, none, none, some xa, some v, some h, some k]
            let rhs := (mkApp k v).headBeta
            let e ← mkExpectedTypeHint e (← mkEq x rhs)
            let res ← walk (fuel := fuel) ctx mi rhs
            let motive ← withLocalDecl `z .default (← inferType x) fun z =>
              mkLambdaFVars #[z] (relType mi ctx.E res.r res.t z)
            return ⟨res.r, res.t, ← mkEqMPR (← mkCongrArg motive e) res.pf⟩
      -- a computation a local hypothesis covers is not inlined
      let covered ← ctx.extras.anyM fun h => do
        forallTelescope (stripForallMData (← instantiateMVars (← inferType h))) fun _ c =>
          pure (isRelApp c && c.appArg!.getAppFn.constName? == xa.headBeta.getAppFn.constName?)
      let guard ← if covered then pure false else branchesOnArg k
      let stateless ← if guard || covered || !(← featReader.get) || mi.xf then pure false else
        match xa.headBeta.getAppFn.constName? with
        | some c => if (`X86).isPrefixOf c then isStateless c else pure false
        | none => pure false
      let guard := guard || stateless
      let chk ← if guard || covered || !(← featReader.get) || mi.xf then pure false else isChecker xa
      if (← featReader.get) && (guard || chk) then
        if let some (rhs, eq) ← readerBind? x xa k (if mi.xf then none else some ctx.E) chk then
          if (← featDebug.get) then
            progressLog s!"  reader bind in {ctx.owner}: {xa.headBeta.getAppFn.constName?.getD `none}, rhs size {rhs.approxDepth}"
          let res ← walk (fuel := fuel) ctx mi rhs
          let motive ← withLocalDecl `z .default (← inferType x) fun z =>
            mkLambdaFVars #[z] (relType mi ctx.E res.r res.t z)
          let h ← mkCongrArg motive eq
          return ⟨res.r, res.t, ← mkEqMPR h res.pf⟩
    let mx := { mi with alpha := α }
    let rx ← walk (fuel := fuel) ctx mx xa
    let k := if k.isLambda then k else .lam `v α (mkApp k (.bvar 0)) .default
    let .lam kn kt kb _ := k | unreachable!
    let (rk, kpf) ← withLocalDecl kn .default kt fun v => do
      let rk ← walk (fuel := fuel) ctx { mi with alpha := β } (kb.instantiate1 v)
      return (rk, ← mkLambdaFVars #[v] rk.pf)
    let r ← match bindReq rx.r rk.r rx.t with
      | .ok r => pure r
      | .error e =>
        if (← IO.getEnv "GENPAIR_TRACE").isSome then
          progressLog s!"  bind fails in {ctx.owner}: first {(toString (← ppExpr xa)).take 300}\n    then {(toString (← ppExpr kb)).take 300}"
        throwError "bind: {e}"
    let pf ← appNamed (relName mi.isPartial ``bind_rel ``pbind_rel) []
      (base ++ [(`α, α), (`β, β), (`r1, rx.r.toExpr), (`r2, rk.r.toExpr), (`r, r.toExpr),
        (`t1, rx.t.toExpr), (`t2, rk.t.toExpr), (`x, xa), (`k, k), (`hx, rx.pf), (`hk, kpf),
        (`h1, trueRefl), (`h2, trueRefl)])
    return ⟨r, rx.t.seq rk.t, pf⟩
  if c == ``Pure.pure || c == ``MonadExcept.throw || c == ``MonadExceptOf.throw ||
      c == ``throwThe || c == ``liftM || c == ``MonadLiftT.monadLift || c == ``MonadLift.monadLift then
    return ← constLeaf ctx mi x
  if (c == ``MonadExcept.tryCatch || c == ``MonadExceptOf.tryCatch || c == ``tryCatchThe) then
    return ← walkTry (fuel := fuel) ctx mi x args
  if c == ``modify && args.size == 4 then
    return ← walkModify ctx mi args[3]!
  if c == ``ite && args.size == 5 then
    -- In frame mode the guard is decided with the fixed controls substituted (`decideGuard?`).
    let t0 ← IO.monoMsNow
    let decided ← decideGuard? (mi.frame && !mi.xf) args[1]! args[2]!
    if (← featDebug.get) then
      progressLog s!"  ite in {ctx.owner}: decided {decided.map (·.1)} in {(← IO.monoMsNow) - t0} ms, cond {(toString (← ppExpr args[1]!)).take 160}"
    if (← featDebug.get) && mi.frame && decided.isNone then
      let d ← whnfD (mkApp2 (mkConst ``Decidable.decide) args[1]! args[2]!)
      logInfo m!"unfolded ite in {ctx.owner}: {← ppExpr args[1]!}\n  whnf: {← ppExpr d}"
    if let some (pos, hdec) := decided then
      let branch := if pos then args[3]! else args[4]!
      let rb ← walk (fuel := fuel) ctx mi branch
      let hc := mkApp3 (mkConst (if pos then ``of_decide_eq_true else ``of_decide_eq_false))
        args[1]! args[2]! hdec
      let name := match pos, mi.isPartial with
        | true, false => ``ite_pos_rel | false, false => ``ite_neg_rel
        | true, true => ``pite_pos_rel | false, true => ``pite_neg_rel
      let pf ← appNamed name []
        (base ++ [(`α, mi.alpha), (`c, args[1]!), (`inst, args[2]!), (`hc, hc), (`r, rb.r.toExpr),
          (`t, rb.t.toExpr), (`x, args[3]!), (`y, args[4]!), (if pos then (`hx, rb.pf) else (`hy, rb.pf))])
      return ⟨rb.r, rb.t, pf⟩
    let rx ← walk (fuel := fuel) ctx mi args[3]!
    let ry ← walk (fuel := fuel) ctx mi args[4]!
    let (r, t, px, py) ← joinTwo E mi rx ry args[3]! args[4]!
    let pf ← appNamed (relName mi.isPartial ``ite_rel ``pite_rel) []
      (base ++ [(`α, mi.alpha), (`c, args[1]!), (`inst, args[2]!), (`r, r.toExpr), (`t, t.toExpr),
        (`x, args[3]!), (`y, args[4]!), (`hx, px), (`hy, py)])
    return ⟨r, t, pf⟩
  if c == ``dite && args.size == 5 then
    let (rx, fx) ← walkUnder (fuel := fuel) ctx mi args[3]!
    let (ry, fy) ← walkUnder (fuel := fuel) ctx mi args[4]!
    let r := rx.r.union ry.r
    let t := rx.t.join ry.t
    let px ← weakenUnder E mi args[3]! fx rx r t
    let py ← weakenUnder E mi args[4]! fy ry r t
    let pf ← appNamed (relName mi.isPartial ``dite_rel ``pdite_rel) []
      (base ++ [(`α, mi.alpha), (`c, args[1]!), (`inst, args[2]!), (`r, r.toExpr), (`t, t.toExpr),
        (`x, args[3]!), (`y, args[4]!), (`hx, px), (`hy, py)])
    return ⟨r, t, pf⟩
  if c == ``ForIn.forIn && args.size ≥ 3 then
    let xs := args[args.size - 3]!
    let init := args[args.size - 2]!
    let f := args[args.size - 1]!
    let xsTy ← whnfR (← inferType xs)
    if xsTy.isConstOf ``X86.Runtime.PartialLoop && mi.isPartial then
      let β ← inferType init
      let mb := { mi with alpha := mkApp (mkConst ``ForInStep [Level.zero]) β }
      let f ← if f.isLambda then pure f else etaExpand f
      let .lam n1 t1 b1 _ := f | throwError "loop body"
      -- prove `∀ b, PRel (f () b)` with the unit argument fixed
      let (res, hb) ← withLocalDecl n1 .default t1 fun _ => do
        let g := b1.instantiate1 (mkConst ``Unit.unit)
        let g ← if g.isLambda then pure g else etaExpand g
        let .lam n2 t2 b2 _ := g | throwError "loop body"
        withLocalDecl n2 .default t2 fun b => do
          let res ← walk (fuel := fuel) ctx mb (b2.instantiate1 b)
          return (res, ← mkLambdaFVars #[b] res.pf)
      if res.r.user && res.t.user then throwError "loop body needs user mode and may change CPL"
      let pf ← appNamed ``ploop_rel []
        [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, E), (`r, res.r.toExpr), (`t, res.t.toExpr),
          (`init, init), (`body, f), (`hb, hb), (`hn, trueRefl)]
      return ⟨res.r, res.t.loop, pf⟩
    if xsTy.isConstOf ``Std.Legacy.Range then
      let β ← inferType init
      let mb := { mi with alpha := mkApp (mkConst ``ForInStep [Level.zero]) β }
      let f ← if f.isLambda then pure f else etaExpand f
      let .lam n1 t1 b1 _ := f | throwError "forIn body"
      let (res, hf) ← withLocalDecl n1 .default t1 fun a => do
        let g := b1.instantiate1 a
        let g ← if g.isLambda then pure g else etaExpand g
        let .lam n2 t2 b2 _ := g | throwError "forIn body"
        withLocalDecl n2 .default t2 fun b => do
          let res ← walk (fuel := fuel) ctx mb (b2.instantiate1 b)
          return (res, ← mkLambdaFVars #[a, b] res.pf)
      if res.r.user && res.t.user then throwError "loop body needs user mode and may change CPL"
      let pf ← appNamed (relName mi.isPartial ``forIn_range_rel ``pforIn_range_rel) []
        [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, E), (`r, res.r.toExpr), (`t, res.t.toExpr),
          (`rg, xs), (`init, init), (`f, f), (`hf, hf), (`hn, trueRefl)]
      return ⟨res.r, res.t.loop, pf⟩
    if xsTy.isAppOfArity ``List 1 then
      let γ := xsTy.appArg!
      let β ← inferType init
      let mb := { mi with alpha := mkApp (mkConst ``ForInStep [Level.zero]) β }
      let f ← if f.isLambda then pure f else etaExpand f
      let .lam n1 t1 b1 _ := f | throwError "forIn body"
      let (res, hf) ← withLocalDecl n1 .default t1 fun a => do
        let g := b1.instantiate1 a
        let g ← if g.isLambda then pure g else etaExpand g
        let .lam n2 t2 b2 _ := g | throwError "forIn body"
        withLocalDecl n2 .default t2 fun b => do
          let res ← walk (fuel := fuel) ctx mb (b2.instantiate1 b)
          return (res, ← mkLambdaFVars #[a, b] res.pf)
      if res.r.user && res.t.user then throwError "loop body needs user mode and may change CPL"
      let pf ← appNamed (relName mi.isPartial ``forIn_rel ``pforIn_rel) []
        [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, E), (`γ, γ), (`r, res.r.toExpr), (`t, res.t.toExpr),
          (`xs, xs), (`init, init), (`f, f), (`hf, hf), (`hn, trueRefl)]
      return ⟨res.r, res.t.loop, pf⟩
  if c == ``X86.Runtime.liftTotal && args.size == 4 then
    let rx ← walk (fuel := fuel) ctx { mi with isPartial := false } args[3]!
    let pf ← appNamed ``liftTotal_rel []
      (base ++ [(`α, mi.alpha), (`r, rx.r.toExpr), (`t, rx.t.toExpr), (`x, args[3]!), (`hx, rx.pf)])
    return ⟨rx.r, rx.t, pf⟩
  if c == ``ExceptT.adapt && args.size == 7 then
    let some εin := errArg? args[0]! | throwError "adapt: source error type"
    let rx ← walk (fuel := fuel) ctx { mi with eps := εin } args[6]!
    let hf ← if mi.cx then
        if args[5]!.isAppOf ``X86.Runtime.Error.widen then
          pure (mkApp (mkConst (ctxN `widen_pf)) mi.eps)
        else throwError "ctx: an error map other than Error.widen:{indentExpr args[5]!}"
      else pure (mkConst ``True.intro)
    let pf ← appNamed (relName mi.isPartial ``adapt_rel ``padapt_rel) []
      [(`σ, σ), (`ε, εin), (`ε', mi.eps), (`E, E), (`α, mi.alpha), (`r, rx.r.toExpr),
        (`t, rx.t.toExpr), (`x, args[6]!), (`f, args[5]!), (`hf, hf), (`hx, rx.pf)]
    return ⟨rx.r, rx.t, pf⟩
  if c == ``X86.accelerated && args.size ≥ 3 then
    -- `accelerated f` is `f` by the instance's proof.
    let f := args[1]!
    let inst := args[2]!
    let rest := args.extract 3 args.size
    let rx ← walk (fuel := fuel) ctx mi (mkAppN f rest)
    let α := args[0]!
    let g ← mkFreshUserName `g
    let motive := Expr.lam g α (relType mi E rx.r rx.t (mkAppN (.bvar 0) rest)) .default
    let eq := mkApp3 (mkConst ``X86.Accelerate.fast_eq) α f inst
    let lvl ← getLevel α
    -- congrArg motive eq : motive (fast f) = motive f
    let cong := mkApp6 (mkConst ``congrArg [lvl, Level.one]) α (mkSort Level.zero)
      (mkApp3 (mkConst ``X86.Accelerate.fast) α f inst) f motive eq
    let pf := mkApp4 (mkConst ``Eq.mpr [Level.zero]) (relType mi E rx.r rx.t x)
      (relType mi E rx.r rx.t (mkAppN f rest)) cong rx.pf
    return ⟨rx.r, rx.t, pf⟩
  if c == ``Eq.ndrec && args.size == 6 then
    let rx ← walk (fuel := fuel) ctx mi args[3]!
    let pf ← appNamed (relName mi.isPartial ``ndrec_rel ``pndrec_rel) [lvls.head!]
      (base ++ [(`α, mi.alpha), (`γ, args[0]!), (`u, args[1]!), (`v, args[4]!), (`h, args[5]!),
        (`r, rx.r.toExpr), (`t, rx.t.toExpr), (`x, args[3]!), (`hx, rx.pf)])
    return ⟨rx.r, rx.t, pf⟩
  if isMatcherCore env c then
    if let ReduceMatcherResult.reduced e ← Meta.reduceMatcher? x then
      return ← walk (fuel := fuel) ctx mi e.headBeta
    -- Frame mode: discriminants over the fixed controls (see `substFixCEq`).
    if mi.frame && !mi.xf then
      let (x', hx) ← substFixCEq x
      if let some hx := hx then
        if let ReduceMatcherResult.reduced e ← Meta.reduceMatcher? x' then
          let res ← walk (fuel := fuel) ctx mi e.headBeta
          -- `Rel x'` from `Rel e` by reducing the matcher on the closed discriminants, then `Rel x`
          let pf' ← mkExpectedTypeHint res.pf (relType mi ctx.E res.r res.t x')
          let motive ← withLocalDeclD `z (← inferType x) fun z =>
            do mkLambdaFVars #[z] (relType mi ctx.E res.r res.t z)
          return { res with pf := ← mkEqMPR (← mkCongrArg motive hx) pf' }
    return ← walkMatcher (fuel := fuel) ctx mi x
  if isCasesOnRecursor env c then
    let x' ← whnfCore x
    if x' != x && !(x'.getAppFn.constName?.map (isCasesOnRecursor env)).getD false then
      return ← walk (fuel := fuel) ctx mi x'
    return ← walkCasesOn (fuel := fuel) ctx mi x
  -- Calls through a stateful instance.
  for i in [:args.size] do
    if let .fvar fv := args[i]! then
      if let some hs := ctx.hooks[fv]? then
        if let some h := hs.find? (·.proj == c) then
          return ← useHook ctx mi x h (args.extract (i + 1) args.size)
  -- Computations proved outside the walker.
  for h in ctx.extras do
    if let some res ← tryExtra ctx mi x h then return res
  -- Generated definitions get their own theorems.
  if alwaysUnfold.contains c then
    match ← unfoldDefinition? x with
    | some x' => return ← walk (fuel := fuel) ctx mi x'.headBeta
    | none => throwError "cannot unfold {c}"
  -- A hook's own definitions (`X86.Machine`'s bindings) are walked in place, with its laws.
  if let some n ← isGeneratedDef c then
    if args.size == n && !(ctx.owner == `hook && (`X86.Machine).isPrefixOf c) then
      if (mi.cx || mi.tr) && ctx.inlineDepth < 3 then
        try return ← callLemma (fuel := fuel) ctx mi x c lvls args
        catch e =>
          -- the callee's theorem fails for all arguments (a control write that depends on them):
          -- walk its body with these arguments
          let some x' ← unfoldDefinition? x | throw e
          if (← featDebug.get) then progressLog s!"  inline {c} in {ctx.owner}"
          return ← walk (fuel := fuel) { ctx with inlineDepth := ctx.inlineDepth + 1 } mi x'.headBeta
      return ← callLemma (fuel := fuel) ctx mi x c lvls args
  -- Anything else is unfolded.
  match ← unfoldDefinition? x with
  | some x' => walk (fuel := fuel) ctx mi x'.headBeta
  | none => throwError "cannot walk {c}: {← ppExpr x}"
termination_by structural fuel

def walkUnder (ctx : Ctx) (mi : MInfo) (f : Expr) (fuel : Nat := 1000000) : MetaM (Res × Expr) := do
  let fuel + 1 := fuel | throwError "walkUnder: fuel exhausted"
  match f with
  | .lam n ty b bi =>
    withLocalDecl n bi ty fun v => do
      let res ← walk (fuel := fuel) ctx mi (b.instantiate1 v)
      return (res, ← mkLambdaFVars #[v] res.pf)
  | _ => throwError "expected a branch function"
termination_by structural fuel

def weakenTo (E : Expr) (mi : MInfo) (res : Res) (x : Expr) (r : FL) (t : FL) : MetaM Expr := do
  if res.r == r && res.t == t then return res.pf
  appNamed (relName mi.isPartial ``SRel.weaken ``PRel.weaken) []
    [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, E), (`r, res.r.toExpr), (`r', r.toExpr),
      (`t, res.t.toExpr), (`t', t.toExpr), (`x, x), (`h, res.pf), (`hr, trueRefl), (`ht, trueRefl)]

/-- Weaken a branch proof `fun v => pf` about `branch v`. -/
def weakenUnder (E : Expr) (mi : MInfo) (branch f : Expr) (res : Res) (r : FL) (t : FL) :
    MetaM Expr := do
  if res.r == r && res.t == t then return f
  let .lam n ty _ bi := f | throwError "weakenUnder"
  withLocalDecl n bi ty fun v => do
    let pf ← weakenTo E mi { res with pf := f.beta #[v] } (branch.beta #[v]) r t
    mkLambdaFVars #[v] pf

def joinTwo (E : Expr) (mi : MInfo) (rx ry : Res) (x y : Expr) : MetaM (FL × FL × Expr × Expr) := do
  let r := rx.r.union ry.r
  let t := rx.t.join ry.t
  return (r, t, ← weakenTo E mi rx x r t, ← weakenTo E mi ry y r t)

def constLeaf (ctx : Ctx) (mi : MInfo) (x : Expr) : MetaM Res := do
  let st := stateType mi.sig
  let writes := [``set, ``MonadStateOf.set, ``MonadState.set, ``StateT.set, ``modify, ``modifyGet,
    ``MonadStateOf.modifyGet, ``MonadState.modifyGet, ``modifyThe]
  if (x.find? fun e => e.isConst && writes.contains e.constName!).isSome then
    throwError "a leaf computation writes the processor state: {← ppExpr x}"
  -- a computation that always fails: it may claim every flag on success
  let err? ← withLocalDecl `a .default st fun a => do
    let mut xa := mkApp x a
    for _ in [:64] do
      xa ← whnfCore xa
      let isPair := xa.isAppOfArity ``Prod.mk 4
      let isSomePair := xa.isAppOfArity ``Option.some 2 && xa.appArg!.isAppOfArity ``Prod.mk 4
      if isPair || isSomePair then break
      match ← unfoldDefinition? xa with
      | some e => xa := e
      | none => break
    let pr := if xa.isAppOfArity ``Option.some 2 then xa.appArg! else xa
    unless pr.isAppOfArity ``Prod.mk 4 do return none
    let r ← whnfD (pr.getArg! 2)
    unless r.isAppOfArity ``Except.error 3 && (pr.getArg! 3) == a do return none
    let e := r.appArg!
    if mentionsFVar e a.fvarId! then return none
    return some e
  if let some e := err? then
    let h ← withLocalDecl `a .default st fun a => do mkLambdaFVars #[a] (← mkEqRefl (mkApp x a))
    let top : FL := FL.top
    if mi.cx then
      let (r, t, pf) ← ctxErrLeaf ctx mi x e h
      return ⟨r, t, pf⟩
    let pf ← appNamed (relName mi.isPartial ``err_rel ``perr_rel) []
      [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`t, top.toExpr), (`e, e), (`h, h)]
    return ⟨FL.none, top, pf⟩
  if mi.cx then
    -- a leaf that returns a value without changing the state raises nothing
    let ok? ← withLocalDecl `a .default st fun a => do
      let r ← whnfD (mkApp x a)
      let p? := if mi.isPartial then
          (if r.isAppOfArity ``Option.some 2 then some r.appArg! else none)
        else some r
      let some p := p? | return none
      let p ← whnfD p
      unless p.isAppOfArity ``Prod.mk 4 && (p.getArg! 3) == a do return none
      let e ← whnfD (p.getArg! 2)
      unless e.isAppOfArity ``Except.ok 3 do return none
      let v := e.appArg!
      if mentionsFVar v a.fvarId! then return none
      return some v
    if let some v := ok? then
      let h ← withLocalDecl `a .default st fun a => do mkLambdaFVars #[a] (← mkEqRefl (mkApp x a))
      let pf ← appNamed (ctxN (if mi.isPartial then `pconst_ok_rel else `const_ok_rel)) []
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`v, v), (`h, h)]
      return ⟨FL.none, FL.none, pf⟩
  if mi.isPartial then
    let o? ← withLocalDecl `a .default st fun a => do
      let mut xa := mkApp x a
      for _ in [:64] do
        xa ← whnfCore xa
        if xa.isAppOfArity ``Option.map 4 then break
        match ← unfoldDefinition? xa with
        | some e => xa := e
        | none => break
      if xa.isAppOfArity ``Option.map 4 then
        let o := xa.appArg!
        if mentionsFVar o a.fvarId! then return none
        return some o
      return none
    if let some o := o? then
      let h ← withLocalDecl `a .default st fun a => do mkLambdaFVars #[a] (← mkEqRefl (mkApp x a))
      if mi.cx then
        -- a leaf of a computation without source exceptions raises nothing; others need user mode
        if mi.eps.isConstOf ``Empty then
          let hn ← withLocalDecl `r .default (← inferType o).appArg! fun r => do
            withLocalDecl `h .default (← mkEq o (← mkAppM ``Option.some #[r])) fun hh => do
              let _ := hh
              mkLambdaFVars #[r, hh] (mkApp2 (mkConst (ctxN `raisedR_empty)) mi.alpha r)
          let pf ← appNamed `LinuxUserProofs.Generated.pconst_rel3_nr []
            [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`o, o), (`h, h), (`hn, hn)]
          return ⟨FL.none, FL.none, pf⟩
        let pf ← appNamed ``pconst_rel3 []
          [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`o, o), (`h, h)]
        return ⟨⟨false, false, true⟩, FL.none, pf⟩
      let pf ← appNamed ``pconst_rel3 []
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`o, o), (`h, h)]
      return ⟨FL.none, FL.none, pf⟩
  -- h : ∀ a b, x a = ((x b).1, a)   (total)   or   x a = (x b).map (fun p => (p.1, a))
  let h ← withLocalDecl `a .default st fun a => withLocalDecl `b .default st fun b => do
    mkLambdaFVars #[a, b] (← mkEqRefl (mkApp x a))
  if mi.cx then
    if !mi.isPartial then
      if let some hn ← ctxConstNr mi x then
        let pf ← appNamed `LinuxUserProofs.Generated.const_rel2_nr []
          [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`h, h), (`hn, hn)]
        return ⟨FL.none, FL.none, pf⟩
    else if mi.eps.isConstOf ``Empty then
      let st' := stateType mi.sig
      let pTy := mkApp2 (mkConst ``Prod [0, 0])
        (mkApp2 (mkConst ``Except [0, 0]) (mkApp (mkConst ``X86.Runtime.Error) mi.eps) mi.alpha) st'
      let hn ← withLocalDecl `a .default st' fun a => withLocalDecl `p .default pTy fun p => do
        withLocalDecl `h .default (← mkEq (mkApp x a) (← mkAppM ``Option.some #[p])) fun hh => do
          let r := mkApp3 (mkConst ``Prod.fst [0, 0]) (mkApp2 (mkConst ``Except [0, 0])
            (mkApp (mkConst ``X86.Runtime.Error) mi.eps) mi.alpha) st' p
          mkLambdaFVars #[a, p, hh] (mkApp2 (mkConst (ctxN `raisedR_empty)) mi.alpha r)
      let pf ← appNamed `LinuxUserProofs.Generated.pconst_rel2_nr []
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`h, h), (`hn, hn)]
      return ⟨FL.none, FL.none, pf⟩
    let pf ← appNamed (relName mi.isPartial ``const_rel2 ``pconst_rel2) []
      [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`h, h)]
    return ⟨⟨false, false, true⟩, FL.none, pf⟩
  let pf ← appNamed (relName mi.isPartial ``const_rel2 ``pconst_rel2) []
    [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`h, h)]
  return ⟨FL.none, FL.none, pf⟩

/-- `x` fails from every state without changing it, because its first computation `xa` does:
its continuation is dead. Tried for failing leaves only. -/
def tryAlwaysFails (ctx : Ctx) (mi : MInfo) (x xa : Expr) : MetaM (Option Res) := do
  unless isFailLeaf xa do return none
  let st := stateType mi.sig
  withLocalDecl `a .default st fun a => do
    let r ← whnfD (mkApp x a)
    let some p ← (if mi.isPartial then
        (if r.isAppOfArity ``Option.some 2 then some <$> whnfD r.appArg! else pure none)
      else pure (some r)) | return none
    unless p.isAppOfArity ``Prod.mk 4 do return none
    let res ← whnfD (p.getArg! 2)
    unless res.isAppOfArity ``Except.error 3 do return none
    unless ← isDefEq (p.getArg! 3) a do return none
    let e := res.getArg! 2
    if mentionsFVar e a.fvarId! then return none
    let h ← mkLambdaFVars #[a] (← mkEqRefl (mkApp x a))
    if mi.cx then
      let (r, t, pf) ← ctxErrLeaf ctx mi x e h
      return some ⟨r, t, pf⟩
    let pf ← appNamed (relName mi.isPartial ``err_rel ``perr_rel) []
      [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`t, FL.top.toExpr), (`e, e),
        (`x, x), (`h, h)]
    return some ⟨FL.none, FL.top, pf⟩

def walkGet (ctx : Ctx) (mi : MInfo) (β : Expr) (k : Expr) (fuel : Nat := 1000000) : MetaM Res := do
  let fuel + 1 := fuel | throwError "walkGet: fuel exhausted"
  let σ := mi.sig
  let st := stateType σ
  let k := if k.isLambda then k else .lam `s st (mkApp k (.bvar 0)) .default
  let .lam kn _ kb _ := k | unreachable!
  let mb := { mi with alpha := β }
  withLocalDecl kn .default st fun s => do
    let body := kb.instantiate1 s
    if mi.frame then
      -- the continuation sees the controls at the frame's constants
      if ctx.subst && readsField s `CPL body then
        return ← walkGetUser (fuel := fuel) ctx mi β k s body
      let fixed := if mi.tr then mkApp2 (mkConst ``Trap.fixEv) σ s
        else if mi.xf then s else mkApp3 (mkConst ``Frame.fixC) σ ctx.E s
      if mi.cx then
        -- ctx frames: the continuation may use that the processor read was in user mode
        let userS := mkApp2 (mkConst (ctxN `User)) σ s
        let (res, used) ← withLocalDecl `u .default userS fun u => do
            let ctx' := { ctx with clean := ctx.clean.push (s, u) }
            let kfix := (kb.instantiate1 fixed).headBeta
            let res ← walk (fuel := fuel) ctx' mb kfix
            let pfI ← instantiateMVars res.pf
            unless mentionsFVar pfI u.fvarId! do return ({ res with pf := pfI }, false)
            let r : FL := { res.r with user := true }
            let pfB ← weakenTo ctx.E mb { res with pf := pfI } kfix r res.t
            let hk ← mkLambdaFVars #[s, u] pfB
            let pf ← appNamed (if mi.isPartial then `LinuxUserProofs.Generated.pget_bind_u
                else `LinuxUserProofs.Generated.get_bind_u) []
              [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, r.toExpr), (`t, res.t.toExpr),
                (`k, k), (`hr, trueRefl), (`hk, hk)]
            return (⟨r, res.t, pf⟩, true)
        if used then return res
        let hk ← mkLambdaFVars #[s] res.pf
        let pf ← appNamed (if mi.isPartial then ``pget_bind else ``get_bind) []
          [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, res.r.toExpr), (`t, res.t.toExpr),
            (`k, k), (`hk, hk)]
        return ⟨res.r, res.t, pf⟩
      let res ← walk (fuel := fuel) ctx mb (kb.instantiate1 fixed).headBeta
      let hk ← mkLambdaFVars #[s] res.pf
      let pf ← appNamed (if mi.isPartial then ``pget_bind else ``get_bind) []
        [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, res.r.toExpr), (`t, res.t.toExpr),
          (`k, k), (`hk, hk)]
      return ⟨res.r, res.t, pf⟩
    if let some hEq := ctx.extEq then
      if readsField s `external body then
        let res ← walk (fuel := fuel) ctx mb body
        let hk ← mkLambdaFVars #[s] res.pf
        let mty := monadType mb
        let h1 := Expr.lam `a st (mkApp2 (mkConst ``Eq.refl [Level.one]) mty (mkApp k (.bvar 0))) .default
        let pf ← appNamed (if mi.isPartial then ``pget_bind_exteq else ``get_bind_exteq) []
          [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, res.r.toExpr), (`t, res.t.toExpr), (`k, k),
            (`hEq, hEq), (`h1, h1), (`hk, hk)]
        return ⟨res.r, res.t, pf⟩
    if ctx.subst && (readsField s `CPL body || readsField s `Current_Event body) then
      return ← walkGetUser (fuel := fuel) ctx mi β k s body
    if let some res ← tryCEPatterns (fuel := fuel) ctx mi β s body then return res
    let readers := findReaderCalls ctx s body
    if !readers.isEmpty then
      return ← walkGetReader (fuel := fuel) ctx mi β k s body readers
    let rn := readsField s `Next_IP body
    let rc := readsField s `CR2 body
    let res ← walk (fuel := fuel) ctx mb body
    let r := res.r.union ⟨rn, rc, false⟩
    let pfBody ← weakenTo ctx.E mb res body r res.t
    let hk ← mkLambdaFVars #[s] pfBody
    let mty := monadType mb
    let refl (e : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) mty e
    let unitSt := stateType (mkConst ``Unit)
    let h1 := Expr.lam `a st (refl (mkApp k (.bvar 0))) .default
    let name := match rn, rc with
      | false, false => if mi.isPartial then ``pget_bind else ``get_bind
      | true, false => if mi.isPartial then ``pget_bind_nip else ``get_bind_nip
      | false, true => ``get_bind_cr2
      | true, true => ``get_bind_nc
    if mi.isPartial && rc then throwError "partial read of CR2"
    let bv64 := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
    let mergeE (p n c e : Expr) : Expr :=
      match rn, rc with
      | false, false => mkApp3 (mkConst ``merge) σ p e
      | true, false => mkApp4 (mkConst ``mergeN) σ p n e
      | false, true => mkApp4 (mkConst ``mergeC) σ p c e
      | true, true => mkApp5 (mkConst ``mergeNC) σ p n c e
    -- h2 : ∀ p [n] [c] e1 e2, k (merge p .. e1) = k (merge p .. e2)
    let h2 ← withLocalDecl `p .default unitSt fun p =>
      withLocalDecl `n .default bv64 fun n =>
      withLocalDecl `c .default bv64 fun c =>
      withLocalDecl `e1 .default σ fun e1 =>
      withLocalDecl `e2 .default σ fun e2 => do
        let lhs := mkApp k (mergeE p n c e1)
        let vars := #[p] ++ (if rn then #[n] else #[]) ++ (if rc then #[c] else #[]) ++ #[e1, e2]
        mkLambdaFVars vars (refl lhs)
    let extra := match rn, rc with
      | false, false => []
      | true, false => [(`hr, trueRefl)]
      | false, true => [(`hr, trueRefl)]
      | true, true => [(`hn, trueRefl), (`hc, trueRefl)]
    let pf ← appNamed name []
      ([(`σ, σ), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, r.toExpr), (`t, res.t.toExpr), (`k, k),
        (`h1, h1), (`h2, h2), (`hk, hk)] ++ extra)
    return ⟨r, res.t, pf⟩
termination_by structural fuel

/-- A computation proved by a supplied theorem `∀ xs, SRel E r t y` whose `y` matches. -/
def tryExtra (ctx : Ctx) (mi : MInfo) (x h : Expr) : MetaM (Option Res) := do
  let ty := stripForallMData (← instantiateMVars (← inferType h))
  let (mvs, _, concl) ← forallMetaTelescope ty
  let trace := (← IO.getEnv "GENPAIR_TRACE").isSome
  unless isRelApp concl do return none
  if isPRelApp concl != mi.isPartial then
    if trace && concl.appArg!.getAppFn == x.getAppFn then progressLog s!"  extra: partiality differs for {x.getAppFn}"
    return none
  let y := concl.appArg!
  unless y.getAppFn == x.getAppFn do return none
  if trace then progressLog s!"  extra: trying {x.getAppFn}"
  let saved ← getMCtx
  unless ← foMatch y x do
    -- the same computation through instance terms that differ only up to unfolding
    setMCtx saved
    unless ← isDefEq y x do
      if (← IO.getEnv "GENPAIR_TRACE").isSome then
        progressLog s!"  extra mismatch:\n    {← ppExpr y}\n    {← ppExpr x}"
        for (a, b) in y.getAppArgs.zip x.getAppArgs do
          unless ← isDefEq a b do progressLog s!"    arg: {← ppExpr a} vs {← ppExpr b}"
      setMCtx saved
      return none
  for mv in mvs do
    unless ← mv.mvarId!.isAssigned do return none
  let some r ← evalFlags? (← instantiateMVars (concl.getArg! 4)) | return none
  let some t ← evalFlags? (← instantiateMVars (concl.getArg! 5)) | return none
  let _ := ctx
  return some ⟨r, t, ← instantiateMVars (mkAppN h mvs)⟩

/-- A read in user mode: substitute `CPL = 3` and `No_Event` and read again. -/
def walkGetUser (ctx : Ctx) (mi : MInfo) (β k s body : Expr) (fuel : Nat := 1000000) : MetaM Res := do
  let fuel + 1 := fuel | throwError "walkGetUser: fuel exhausted"
  let σ := mi.sig
  let st := stateType σ
  let int := mkConst ``Int
  let evTy := mkConst ``X86.Helpers.Asynchronous_Event_Type
  let noEv := mkConst ``X86.Helpers.Asynchronous_Event_Type.No_Event
  let three := toExpr (3 : Int)
  let isProj (fld : Name) (e : Expr) := e.isAppOfArity (``X86.State ++ fld) 2 && e.appArg! == s
  -- K s c e: the body with the two reads abstracted
  let K ← withLocalDecl `c .default int fun c => withLocalDecl `e .default evTy fun e => do
    let b := body.replace fun x =>
      if isProj `CPL x then some c else if isProj `Current_Event x then some e else none
    mkLambdaFVars #[s, c, e] b
  let k' ← withLocalDecl `s .default st fun s' => mkLambdaFVars #[s'] (K.beta #[s', three, noEv])
  let mty := monadType { mi with alpha := β }
  let hk ← withLocalDecl `a .default st fun a => do
    let cplA := mkApp2 (mkConst ``X86.State.CPL) σ a
    let evA := mkApp2 (mkConst ``X86.State.Current_Event) σ a
    let h1Ty := mkApp3 (mkConst ``Eq [Level.one]) int cplA three
    let h2Ty := mkApp3 (mkConst ``Eq [Level.one]) evTy evA noEv
    withLocalDecl `h1 .default h1Ty fun h1 => withLocalDecl `h2 .default h2Ty fun h2 => do
      let f1 ← withLocalDecl `x .default int fun x => mkLambdaFVars #[x] (K.beta #[a, x, evA])
      let f2 ← withLocalDecl `x .default evTy fun x => mkLambdaFVars #[x] (K.beta #[a, three, x])
      let c1 := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) int mty cplA three f1 h1
      let c2 := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) evTy mty evA noEv f2 h2
      let tr := mkApp6 (mkConst ``Eq.trans [Level.one]) mty (K.beta #[a, cplA, evA]) (K.beta #[a, three, evA])
        (K.beta #[a, three, noEv]) c1 c2
      mkLambdaFVars #[a, h1, h2] tr
  -- walk the substituted read
  let inner ← walkGet (fuel := fuel) ctx mi β k'
  let r := inner.r.union ⟨false, false, true⟩
  let pin ← weakenTo ctx.E { mi with alpha := β } inner (← mkGetBind ctx.E mi β k') r inner.t
  let pf ← appNamed (if mi.isPartial then ``pget_bind_user else ``get_bind_user) []
    [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, r.toExpr), (`t, inner.t.toExpr), (`k, k), (`k', k'),
      (`hk, hk), (`hr, trueRefl), (`h, pin)]
  return ⟨r, inner.t, pf⟩
termination_by structural fuel

/-- `get >>= k` in the monad of `mi`, read off the conclusion of `get_bind`. -/
def mkGetBind (E : Expr) (mi : MInfo) (β k : Expr) : MetaM Expr := do
  let c := if mi.isPartial then ``pget_bind else ``get_bind
  let partial_ := mkAppN (mkConst c) #[mi.sig, mi.eps, β, E, FL.none.toExpr, FL.none.toExpr, k]
  let mut ty ← inferType partial_
  for _ in [:3] do
    ty := ty.bindingBody!
  return ty.appArg!

/-- `setvector v; setvalid true; k`. -/
def trySetvectorValid (ctx : Ctx) (mi : MInfo) (xa k β : Expr) (fuel : Nat := 1000000) : MetaM (Option Res) := do
  let fuel + 1 := fuel | throwError "trySetvectorValid: fuel exhausted"
  unless mi.isPartial do return none
  let some sv := isLiftOf xa ``X86.Concurrent_Exception.setvector | return none
  let .lam _ _ kb _ := k | return none
  let kb := kb.consumeMData
  unless kb.isAppOfArity ``Bind.bind 6 do return none
  let some vl := isLiftOf (kb.getArg! 4) ``X86.Concurrent_Exception.setvalid | return none
  unless (vl.back!.consumeMData.isConstOf ``Bool.true) do return none
  if kb.hasLooseBVars then return none
  let k2 := kb.getArg! 5
  let (rk, fk) ← walkUnder (fuel := fuel) ctx { mi with alpha := β } k2
  let pf ← appNamed ``psetvector_valid []
    [(`σ, mi.sig), (`β, β), (`E, ctx.E), (`r, rk.r.toExpr), (`t, rk.t.toExpr), (`v, sv.back!),
      (`k, k2), (`hk, fk)]
  return some ⟨rk.r, rk.t, pf⟩
termination_by structural fuel

/-- The two reads of the concurrent exception's vector in `Handle_Exception`. -/
def tryCEPatterns (ctx : Ctx) (mi : MInfo) (β s body : Expr) (fuel : Nat := 1000000) : MetaM (Option Res) := do
  let fuel + 1 := fuel | throwError "tryCEPatterns: fuel exhausted"
  unless mi.isPartial do return none
  let mb := { mi with alpha := β }
  -- the double-fault record takes the vector
  let b0 := body.consumeMData
  if b0.isAppOfArity ``Bind.bind 6 then
    if let some dfArgs := isLiftOf (b0.getArg! 4) ``X86.Double_Fault_Contributory_Exception.assign then
      if isCEVector s dfArgs.back! then
        let k := b0.getArg! 5
        if mentionsFVar k s.fvarId! then return none
        let (rk, fk) ← walkUnder (fuel := fuel) ctx mb k
        let pf ← appNamed ``pget_dfassign []
          [(`σ, mi.sig), (`β, β), (`E, ctx.E), (`r, rk.r.toExpr), (`t, rk.t.toExpr), (`k, k), (`hk, fk)]
        return some ⟨rk.r, rk.t, pf⟩
  -- a vector read guarded by `valid`
  let mut b := b0
  while b.isLet do
    b := (b.letBody!.instantiate1 b.letValue!).consumeMData
  unless b.isAppOfArity ``ite 5 do return none
  let cond := b.getArg! 1
  unless cond.isAppOfArity ``Eq 3 && isCEValid s (cond.getArg! 1) do return none
  let X := (b.getArg! 3).consumeMData
  let Y := b.getArg! 4
  unless X.isAppOfArity ``Bind.bind 6 && isGet (X.getArg! 4) do return none
  let .lam n' ty' xb _ := X.getArg! 5 | return none
  let rY ← walk (fuel := fuel) ctx mb Y
  let (rB, fB, B) ← withLocalDecl n' .default ty' fun s' => do
    let xb := xb.instantiate1 s'
    withLocalDecl `n .default (mkConst ``Int) fun n => do
      let body := xb.replace fun e => if isCEVector s' e then some n else none
      if body.containsFVar s'.fvarId! then throwError "guarded vector read uses the processor"
      let rB ← walk (fuel := fuel) ctx mb body
      return (rB, ← mkLambdaFVars #[n] rB.pf, ← mkLambdaFVars #[n] body)
  let r := rB.r.union rY.r
  let t := rB.t.join rY.t
  let pB ← weakenUnder ctx.E mb B fB rB r t
  let pY ← weakenTo ctx.E mb rY Y r t
  let pf ← appNamed ``pget_valid_guard []
    [(`σ, mi.sig), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, r.toExpr), (`t, t.toExpr), (`B, B), (`Y, Y),
      (`hB, pB), (`hY, pY)]
  return some ⟨r, t, pf⟩
termination_by structural fuel

/-- A read whose continuation hands the processor to a read-only choice binding. -/
def walkGetReader (ctx : Ctx) (mi : MInfo) (β : Expr) (k s body : Expr)
    (readers : Array (Expr × Expr × Expr)) (fuel : Nat := 1000000) : MetaM Res := do
  let fuel + 1 := fuel | throwError "walkGetReader: fuel exhausted"
  let σ := mi.sig
  let st := stateType σ
  let mb := { mi with alpha := β }
  unless readers.size == 1 do throwError "several reader bindings after one read"
  if readsField s `Next_IP body || readsField s `CR2 body then
    throwError "reader binding with a scratch read"
  let (call, r1, r2) := readers[0]!
  let res ← walk (fuel := fuel) ctx mb body
  let hk ← mkLambdaFVars #[s] res.pf
  let wTy ← inferType call
  -- K s w := body[call := w]
  let K ← withLocalDecl `w .default wTy fun w => do
    let body' := body.replace fun e => if e == call then some w else none
    mkLambdaFVars #[s, w] body'
  let callArgs := call.getAppArgs
  let fnArgs := callArgs.pop
  let mty := monadType mb
  let mergeE (p e : Expr) := mkApp3 (mkConst ``merge) σ p e
  -- h1 : ∀ a, k a = k (merge (norm a) a.external)
  let h1 ← withLocalDecl `a .default st fun a => do
    -- the hypothesis takes the field's own arguments (after the instance) and the state
    let ownArgs := readerOwnArgs ctx call
    let ownA := ownArgs.map fun e => e.replaceFVar s a
    let eq := mkAppN r1 (ownA.push a)
    let cong := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) wTy mty
      (call.replaceFVar s a)
      (mkApp (mkAppN call.getAppFn (fnArgs.map fun e => e.replaceFVar s a))
        (mergeE (mkApp2 (mkConst ``norm) σ a) (mkApp2 (mkConst ``X86.State.external) σ a)))
      (mkApp K a) eq
    mkLambdaFVars #[a] cong
  let unitSt := stateType (mkConst ``Unit)
  let h2 ← withLocalDecl `p .default unitSt fun p => withLocalDecl `e1 .default σ fun e1 =>
    withLocalDecl `e2 .default σ fun e2 => do
      let m1 := mergeE p e1
      let m2 := mergeE p e2
      let ownArgs := readerOwnArgs ctx call
      let own1 := ownArgs.map fun e => e.replaceFVar s m1
      let eq := mkAppN r2 (own1 ++ #[p, e1, e2])
      let fn1 := mkAppN call.getAppFn (fnArgs.map fun e => e.replaceFVar s m1)
      let cong := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) wTy mty
        (mkApp fn1 m1) (mkApp fn1 m2) (mkApp K m1) eq
      mkLambdaFVars #[p, e1, e2] cong
  let pf ← appNamed (if mi.isPartial then ``pget_bind else ``get_bind) []
    [(`σ, σ), (`ε, mi.eps), (`β, β), (`E, ctx.E), (`r, res.r.toExpr), (`t, res.t.toExpr), (`k, k),
      (`h1, h1), (`h2, h2), (`hk, hk)]
  return ⟨res.r, res.t, pf⟩
termination_by structural fuel

/-- Frame mode: the update `f` leaves every control that `fixC` fixes at its value, decided at walk
time (the kernel's `hctl` check would only fail when the whole theorem is checked), so a write
of a control fails here, where a dead branch's join point can absorb it. -/
def frameWriteCheck (E σ f : Expr) : MetaM Unit := do
  let some info := getStructureInfo? (← getEnv) ``X86.State | return
  withLocalDeclD `a (mkApp (mkConst ``X86.State) σ) fun a => do
    let s := mkApp3 (mkConst ``Frame.fixC) σ E a
    let u ← whnfCore (mkApp f s).headBeta
    unless u.isAppOf ``X86.State.mk do return
    let some fx ← unfoldDefinition? s | return
    let fx ← whnfCore fx
    unless fx.isAppOf ``X86.State.mk do return
    let withCE ← whnfD (mkApp (mkConst ``Frame.Param.withCE) E)
    for i in [:info.fieldNames.size] do
      let fname := info.fieldNames[i]!
      let v := fx.getArg! (1 + i)
      if mentionsFVar v a.fvarId! then continue
      if fname == `Concurrent_Exception && withCE.isConstOf ``Bool.false then continue
      let ui := u.getArg! (1 + i)
      if ui.isAppOfArity (``X86.State ++ fname) 2 && ui.appArg! == s then continue
      let (ui', _) ← substFixCEq ui
      unless ← withNewMCtxDepth (isDefEq ui' v) do
        if (← IO.getEnv "GENPAIR_TRACE").isSome then
          progressLog s!"  write check {fname}: {← ppExpr ui'}\n   fixed: {← ppExpr (← whnfD v)}"
        throwError "frame: the update writes the control {fname}:{indentExpr ui}"

def walkModify (ctx : Ctx) (mi : MInfo) (f : Expr) : MetaM Res := do
  let σ := mi.sig
  let st := stateType σ
  let f := if f.isLambda then f else .lam `s st (mkApp f (.bvar 0)) .default
  let wn ← writesField f `Next_IP
  let wc ← writesField f `CR2
  let wu ← userKill f
  let unitSt := stateType (mkConst ``Unit)
  let normE (s : Expr) := mkApp2 (mkConst ``norm) σ s
  let reflT (ty e : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) ty e
  let hu ← if wu then appNamed ``CPLMode.change [] [(`σ, σ), (`f, f)] else do
    let evTy := mkConst ``X86.Helpers.Asynchronous_Event_Type
    let noEv := mkConst ``X86.Helpers.Asynchronous_Event_Type.No_Event
    let evLit ← writesField f `Current_Event
    let h ← withLocalDecl `a .default st fun a => do
      let cplA := mkApp2 (mkConst ``X86.State.CPL) σ a
      let evA := mkApp2 (mkConst ``X86.State.Current_Event) σ a
      let h1Ty := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Int) cplA (toExpr (3 : Int))
      let h2Ty := mkApp3 (mkConst ``Eq [Level.one]) evTy evA noEv
      withLocalDecl `h1 .default h1Ty fun h1 => withLocalDecl `h2 .default h2Ty fun h2 => do
        let right := if evLit then reflT evTy noEv else h2
        let rightTy := if evLit then mkApp3 (mkConst ``Eq [Level.one]) evTy noEv noEv else h2Ty
        mkLambdaFVars #[a, h1, h2] (mkApp4 (mkConst ``And.intro) h1Ty rightTy h1 right)
    appNamed ``CPLMode.keep [] [(`σ, σ), (`f, f), (`h, h)]
  if mi.tr then
    -- the update leaves the external state alone and keeps no pending event; a privilege change
    -- needs the task untrapped
    let he := Expr.lam `a st (reflT σ (mkApp2 (mkConst ``X86.State.external) σ (.bvar 0))) .default
    let evTy := mkConst ``X86.Helpers.Asynchronous_Event_Type
    let noEv := mkConst ``X86.Helpers.Asynchronous_Event_Type.No_Event
    let hev ← withLocalDecl `a .default st fun a => do
      let evA := mkApp2 (mkConst ``X86.State.Current_Event) σ a
      let hTy := mkApp3 (mkConst ``Eq [Level.one]) evTy evA noEv
      withLocalDecl `h .default hTy fun h => do
        let ev ← whnfD (mkApp2 (mkConst ``X86.State.Current_Event) σ (mkApp f a))
        let pf ← if ev.isConstOf ``X86.Helpers.Asynchronous_Event_Type.No_Event then
            pure (reflT evTy noEv)
          else if ev == evA || (← isDefEq ev evA) then pure h
          else throwError "trap frame: the update writes Current_Event:{indentExpr ev}\nin{indentExpr f}"
        mkLambdaFVars #[a, h] pf
    let wcpl ← writesField f `CPL
    if wcpl then
      let pf ← appNamed (relName mi.isPartial `LinuxUserProofs.Generated.modify_cpl_rel
        `LinuxUserProofs.Generated.pmodify_cpl_rel) []
        [(`σ, σ), (`ε, mi.eps), (`E, ctx.E), (`f, f), (`wn, boolE wn), (`wc, boolE wc),
          (`he, he), (`hev, hev)]
      return ⟨⟨false, false, true⟩, ⟨wn, wc, false⟩, pf⟩
    let hcpl := Expr.lam `a st (reflT (mkConst ``Int) (mkApp2 (mkConst ``X86.State.CPL) σ (.bvar 0))) .default
    let pf ← appNamed (relName mi.isPartial ``modify_rel ``pmodify_rel) []
      [(`σ, σ), (`ε, mi.eps), (`E, ctx.E), (`f, f), (`wn, boolE wn), (`wc, boolE wc),
        (`he, he), (`hev, hev), (`hcpl, hcpl)]
    return ⟨FL.none, ⟨wn, wc, false⟩, pf⟩
  if mi.xf then
    -- the update leaves the external state alone (checked by the kernel)
    let he := Expr.lam `a st (reflT σ (mkApp2 (mkConst ``X86.State.external) σ (.bvar 0))) .default
    let pf ← appNamed (relName mi.isPartial ``modify_rel ``pmodify_rel) []
      [(`σ, σ), (`ε, mi.eps), (`E, ctx.E), (`f, f), (`wn, boolE wn), (`wc, boolE wc), (`wu, boolE wu),
        (`he, he), (`hu, hu)]
    return ⟨FL.none, ⟨wn, wc, wu⟩, pf⟩
  if mi.cx then
    frameWriteCheck ctx.E σ f
    -- the controls stay at the frame's constants (checked by the kernel); user mode with a clean
    -- context survives unless the update writes one of its parts
    let cE := mkApp (mkConst ``Frame.Param.c) ctx.E
    let hctl := Expr.lam `a st (reflT unitSt cE) .default
    let (wu', hu') ← ctxKeeps ctx σ f
    let pf ← appNamed (relName mi.isPartial ``modify_rel ``pmodify_rel) []
      [(`σ, σ), (`ε, mi.eps), (`E, ctx.E), (`f, f), (`wn, boolE wn), (`wc, boolE wc), (`wu, boolE wu'),
        (`hctl, hctl), (`hu, hu')]
    let _ := hu
    return ⟨FL.none, ⟨wn, wc, wu'⟩, pf⟩
  if mi.frame then
    frameWriteCheck ctx.E σ f
    -- the update leaves the controls at the frame's constants (checked by the kernel)
    let cE := mkApp (mkConst ``Frame.Param.c) ctx.E
    let hctl := Expr.lam `a st (reflT unitSt cE) .default
    let pf ← appNamed (relName mi.isPartial ``modify_rel ``pmodify_rel) []
      [(`σ, σ), (`ε, mi.eps), (`E, ctx.E), (`f, f), (`wn, boolE wn), (`wc, boolE wc), (`wu, boolE wu),
        (`hctl, hctl), (`hu, hu)]
    return ⟨FL.none, ⟨wn, wc, wu⟩, pf⟩
  let fa (a : Expr) := mkApp f a
  let hv := Expr.lam `a st (reflT unitSt (normE (fa (.bvar 0)))) .default
  let hv2 ← withLocalDecl `p .default unitSt fun p =>
    withLocalDecl `e1 .default σ fun e1 => withLocalDecl `e2 .default σ fun e2 =>
      mkLambdaFVars #[p, e1, e2] (reflT unitSt (normE (fa (mkApp3 (mkConst ``merge) σ p e1))))
  let he := Expr.lam `a st (reflT σ (mkApp2 (mkConst ``X86.State.external) σ (.bvar 0))) .default
  let bv64 := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let mode (w : Bool) (field : Name) : MetaM Expr := do
    let g := mkApp (mkConst (``X86.State ++ field)) σ
    if w then
      let h1 := Expr.lam `a st (reflT bv64 (mkApp g (fa (.bvar 0)))) .default
      let h2 ← withLocalDecl `p .default unitSt fun p =>
        withLocalDecl `e1 .default σ fun e1 => withLocalDecl `e2 .default σ fun e2 =>
          mkLambdaFVars #[p, e1, e2] (reflT bv64 (mkApp g (fa (mkApp3 (mkConst ``merge) σ p e1))))
      appNamed ``Mode.write [] [(`σ, σ), (`f, f), (`g, g), (`h1, h1), (`h2, h2)]
    else
      let h := Expr.lam `a st (reflT bv64 (mkApp g (.bvar 0))) .default
      appNamed ``Mode.keep [] [(`σ, σ), (`f, f), (`g, g), (`h, h)]
  let hn ← mode wn `Next_IP
  let hc ← mode wc `CR2
  let hce ← ceMode σ f
  let pf ← appNamed (relName mi.isPartial ``modify_rel ``pmodify_rel) []
    [(`σ, σ), (`ε, mi.eps), (`E, ctx.E), (`f, f), (`wn, boolE wn), (`wc, boolE wc), (`wu, boolE wu),
      (`hv, hv), (`hv2, hv2), (`he, he), (`hn, hn), (`hc, hc), (`hce, hce), (`hu, hu)]
  return ⟨FL.none, ⟨wn, wc, wu⟩, pf⟩

/-- Whether an update may leave user mode or raise an event: it writes `CPL`, or writes
`Current_Event` with anything but `No_Event`. -/
def userKill (f : Expr) : MetaM Bool := do
  if ← writesField f `CPL then return true
  unless ← writesField f `Current_Event do return false
  let i ← fieldIndex `Current_Event
  lambdaTelescope f fun _ body => do
    let mut b := body.consumeMData
    unless b.isAppOf ``X86.State.mk do b ← whnfR b
    unless b.isAppOf ``X86.State.mk do b ← whnfD b
    let arg ← whnfR (b.getArg! (i + 1))
    return !arg.isConstOf ``X86.Helpers.Asynchronous_Event_Type.No_Event

/-- How an update treats the concurrent exception: copies it, writes the vector, or clears `valid`. -/
def ceMode (σ f : Expr) : MetaM Expr := do
  let i ← fieldIndex `Concurrent_Exception
  let st := stateType σ
  let ceTy := mkConst ``X86.Helpers.Concurrent_Exception_Record
  let reflT (ty e : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) ty e
  let kind ← lambdaTelescope f fun xs body => do
    let s := xs[0]!
    let mut b := body.consumeMData
    unless b.isAppOf ``X86.State.mk do b ← whnfR b
    unless b.isAppOf ``X86.State.mk do b ← whnfD b
    let arg := (b.getArg! (i + 1)).consumeMData
    if arg.isAppOfArity ``X86.State.Concurrent_Exception 2 && arg.appArg! == s then return 0
    let arg ← whnfR arg
    unless arg.isAppOfArity ``X86.Helpers.Concurrent_Exception_Record.mk 2 do
      throwError "concurrent-exception update of unknown shape: {← ppExpr arg}"
    let valid := (arg.getArg! 1).consumeMData
    if isCEValid s valid then return 1
    if valid.isConstOf ``Bool.false then return 2
    throwError "update sets the concurrent exception valid: {← ppExpr arg}"
  match kind with
  | 0 =>
    let h := Expr.lam `a st (reflT ceTy (mkApp2 (mkConst ``X86.State.Concurrent_Exception) σ (.bvar 0))) .default
    appNamed ``CEMode.keep [] [(`σ, σ), (`f, f), (`h, h)]
  | 1 =>
    let vec (a : Expr) := mkApp (mkConst ``X86.Helpers.Concurrent_Exception_Record.vector)
      (mkApp2 (mkConst ``X86.State.Concurrent_Exception) σ (mkApp f a))
    let h1 := Expr.lam `a st (reflT (mkConst ``Int) (vec (.bvar 0))) .default
    let unitSt := stateType (mkConst ``Unit)
    let h2 ← withLocalDecl `p .default unitSt fun p =>
      withLocalDecl `e1 .default σ fun e1 => withLocalDecl `e2 .default σ fun e2 =>
        mkLambdaFVars #[p, e1, e2] (reflT (mkConst ``Int) (vec (mkApp3 (mkConst ``merge) σ p e1)))
    appNamed ``CEMode.vec [] [(`σ, σ), (`f, f), (`h1, h1), (`h2, h2)]
  | _ =>
    let h := Expr.lam `a st (reflT (mkConst ``Bool) (mkConst ``Bool.false)) .default
    appNamed ``CEMode.invalid [] [(`σ, σ), (`f, f), (`h, h)]

/-- Ctx frames: `x` fails from every state with the frame's controls, raising no page fault
(`FRel`/`PFRel`): a handler walked on a raise of another vector (`ctx.npf`). Its parts before the
failure must not need user mode. -/
def walkFail (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := 1000000) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "walkFail: fuel exhausted"
  let x := (← instantiateMVars x).headBeta.consumeMData
  if let .letE _ _ v b _ := x then return ← walkFail (fuel := fuel) ctx mi (b.instantiate1 v)
  let st := stateType mi.sig
  let pre := if mi.isPartial then "pfrel" else "frel"
  if let some e ← errOf? mi x then
    let some he ← ctxNotPF? ctx e |
      throwError "handler: a raise that may be a page fault:{indentExpr e}"
    let h ← withLocalDecl `a .default st fun a => do mkLambdaFVars #[a] (← mkEqRefl (mkApp x a))
    return ← appNamed (ctxN (Name.mkSimple (pre ++ "_err"))) []
      [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`x, x), (`e, e), (`he, he), (`h, h)]
  if x.isAppOfArity ``Bind.bind 6 then
    let α := x.getArg! 2
    let β := x.getArg! 3
    let xa := x.getArg! 4
    let k := x.getArg! 5
    let rx ← walk (fuel := fuel) ctx { mi with alpha := α } xa
    if rx.r.user then throwError "handler: a part needs user mode:{indentExpr xa}"
    let k := if k.isLambda then k else .lam `v α (mkApp k (.bvar 0)) .default
    let .lam kn kt kb _ := k | unreachable!
    let pk ← withLocalDecl kn .default kt fun v => do
      mkLambdaFVars #[v] (← walkFail (fuel := fuel) ctx { mi with alpha := β } (kb.instantiate1 v))
    let falseRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
    return ← appNamed (ctxN (Name.mkSimple (pre ++ "_bind"))) []
      [(`σ, mi.sig), (`ε, mi.eps), (`α, α), (`β, β), (`E, ctx.E), (`r, rx.r.toExpr),
        (`t, rx.t.toExpr), (`x, xa), (`k, k), (`hx, rx.pf), (`hr, falseRefl), (`hk, pk)]
  if x.isAppOfArity ``ite 5 then
    let px ← walkFail (fuel := fuel) ctx mi (x.getArg! 3)
    let py ← walkFail (fuel := fuel) ctx mi (x.getArg! 4)
    return ← appNamed (ctxN (Name.mkSimple (pre ++ "_ite"))) []
      [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`c, x.getArg! 1),
        (`inst, x.getArg! 2), (`x, x.getArg! 3), (`y, x.getArg! 4), (`hx, px), (`hy, py)]
  throwError "handler: not a failing shape:{indentExpr x}"
termination_by structural fuel

def walkTry (ctx : Ctx) (mi : MInfo) (x : Expr) (args : Array Expr) (fuel : Nat := 1000000) : MetaM Res := do
  let fuel + 1 := fuel | throwError "walkTry: fuel exhausted"
  let body := args[args.size - 2]!
  let handler := args[args.size - 1]!
  if mi.cx then
    -- ctx frames: the handler on a raised exception record starts in user mode, and rethrows
    -- every other error
    unless mi.eps.isConstOf ``X86.Exception do
      throwError "ctx try: the exception type is not X86.Exception:{indentExpr mi.eps}"
    let rx ← walk (fuel := fuel) ctx mi body
    let infoTy := mkConst ``X86.Helpers.Exception_Info
    let (rh, fh) ← withLocalDecl `f .default infoTy fun f => do
      let e := mkApp2 (mkConst ``X86.Runtime.Error.raised) mi.eps
        (mkApp (mkConst ``X86.Exception.Exception_Info) f)
      let hb ← reduceHandlerApp (mkApp handler e)
      let res ← walk (fuel := fuel) ctx mi hb
      return (res, ← mkLambdaFVars #[f] res.pf)
    -- on a raise of another vector, from anywhere, the handler fails; or else the body needs
    -- user mode and keeps it, so the handler starts in user mode on every raise
    let hf? ← try
        let hf ← withLocalDecl `f .default infoTy fun f => do
          let e := mkApp2 (mkConst ``X86.Runtime.Error.raised) mi.eps
            (mkApp (mkConst ``X86.Exception.Exception_Info) f)
          let hb ← reduceHandlerApp (mkApp handler e)
          let hvTy ← binderTypeNamed (ctxN `not_isPFErr) [(`f, f)] `hv
          withLocalDecl `hv .default hvTy fun hv => do
            let pf ← walkFail (fuel := fuel) { ctx with npf := ctx.npf.push hv } mi hb
            mkLambdaFVars #[f, hv] pf
        pure (Except.ok hf)
      catch ex =>
        if rx.t.user then throw ex
        progressLog s!"  ctx try in {ctx.owner}: handler in user mode ({(← ex.toMessageData.toString).take 200})"
        pure (Except.error ())
    let hn ← proveRethrows mi handler
    let tt : FL := ⟨rx.t.nip && rh.t.nip, rx.t.cr2 && rh.t.cr2, rx.t.user || rh.t.user⟩
    match hf? with
    | .ok hf =>
      let r := rx.r.union ⟨rh.r.nip, rh.r.cr2, false⟩
      let px ← weakenTo ctx.E mi rx body r rx.t
      let pf ← appNamed (relName mi.isPartial ``tryCatch_rel ``ptryCatch_rel) []
        [(`σ, mi.sig), (`α, mi.alpha), (`E, ctx.E), (`r1, r.toExpr), (`r2, rh.r.toExpr),
          (`t1, rx.t.toExpr), (`t2, rh.t.toExpr), (`x, body), (`h, handler), (`hx, px), (`hh, fh),
          (`hf, hf), (`hn, hn), (`h1, trueRefl)]
      let _ := x
      return ⟨r, tt, pf⟩
    | .error () =>
      let r0 := rx.r.union ⟨rh.r.nip, rh.r.cr2, false⟩
      let r : FL := ⟨r0.nip, r0.cr2, true⟩
      let px ← weakenTo ctx.E mi rx body r rx.t
      let pf ← appNamed (ctxN (if mi.isPartial then `ptryCatch_rel_u else `tryCatch_rel_u)) []
        [(`σ, mi.sig), (`α, mi.alpha), (`E, ctx.E), (`r1, r.toExpr), (`r2, rh.r.toExpr),
          (`t1, rx.t.toExpr), (`t2, rh.t.toExpr), (`x, body), (`h, handler), (`hx, px), (`hh, fh),
          (`hn, hn), (`h1, trueRefl), (`hu, trueRefl),
          (`hk, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false))]
      let _ := x
      return ⟨r, tt, pf⟩
  let rx ← walk (fuel := fuel) ctx mi body
  let (rh, fh) ← walkUnder (fuel := fuel) ctx mi handler
  if rh.r.user then throwError "a handler needs user mode"
  let r := rx.r.union rh.r
  let px ← weakenTo ctx.E mi rx body r rx.t
  let pf ← appNamed (relName mi.isPartial ``tryCatch_rel ``ptryCatch_rel) []
    [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`r1, r.toExpr), (`r2, rh.r.toExpr),
      (`t1, rx.t.toExpr), (`t2, rh.t.toExpr), (`x, body), (`h, handler), (`hx, px), (`hh, fh),
      (`h1, trueRefl)]
  let _ := x
  -- trap frames: a failure keeps its flags, so a `try` may trap only where its parts may
  let t := if mi.tr then ⟨rx.t.nip && rh.t.nip, rx.t.cr2 && rh.t.cr2, rx.t.user || rh.t.user⟩
    else rx.t.tryJoin rh.t
  return ⟨r, t, pf⟩
termination_by structural fuel

def useHook (ctx : Ctx) (mi : MInfo) (x : Expr) (h : HookHyp) (rest : Array Expr) :
    MetaM Res := do
  let pf := mkAppN h.hyp rest
  if h.proj == ``X86.Helpers.Handle_Vectored_Event.Semantics.call then
    -- ctx frames: delivery needs user mode and keeps it (RF aside)
    if mi.cx then return ⟨⟨false, false, true⟩, FL.none, pf⟩
    let req ← whnfD (mkApp2 (mkConst ``deliverReq) rest[0]! rest[1]!)
    let cr2 ← whnfD (req.getArg! 1)
    -- trap frames: delivery may trap the task with a page fault only where it may deliver one
    let tE := mkApp2 (mkConst (ctxN `trapDeliverT)) rest[0]! rest[1]!
    let dt : FL := if mi.tr then ⟨false, false, true⟩ else FL.none
    if cr2.isConstOf ``Bool.false then
      return ⟨FL.none, FL.none, pf⟩
    if let some (_, h) := ctx.facts.find? (·.1 == rest[1]!) then
      let ht := if mi.tr then mkApp3 (mkConst (ctxN `trapDeliverT_ne)) rest[0]! rest[1]! h
        else trueRefl
      let w ← appNamed ``SRel.weaken []
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E),
          (`r, mkApp2 (mkConst ``deliverReq) rest[0]! rest[1]!), (`r', FL.none.toExpr),
          (`t, if mi.tr then tE else FL.none.toExpr), (`t', FL.none.toExpr), (`x, x), (`h, pf),
          (`hr, mkApp3 (mkConst ``deliverReq_leb_ne) rest[0]! rest[1]! h), (`ht, ht)]
      return ⟨FL.none, FL.none, w⟩
    -- trap frames: an unknown delivery fails here, so that the caller inlines this callee with
    -- its arguments
    if mi.tr then
      throwError "trap frame: a delivery that may be a page fault:{indentExpr x}"
    -- needs CR2 when it may be a page fault
    let r : FL := ⟨false, true, false⟩
    let w ← appNamed ``SRel.weaken []
      [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E),
        (`r, mkApp2 (mkConst ``deliverReq) rest[0]! rest[1]!), (`r', r.toExpr),
        (`t, dt.toExpr), (`t', dt.toExpr), (`x, x), (`h, pf),
        (`hr, mkApp (mkConst ``Flags.leb_cr2) (req.getArg! 1)), (`ht, trueRefl)]
    return ⟨r, dt, w⟩
  if h.proj == ``X86.Helpers.Unimplemented_Feature.Binding.call then
    let some t ← evalFlags? (mkApp (mkConst ``unimplSet) rest[1]!) |
      return ⟨FL.none, FL.none, ← appNamed ``SRel.weaken []
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`r, FL.none.toExpr), (`r', FL.none.toExpr),
          (`t, mkApp (mkConst ``unimplSet) rest[1]!), (`t', FL.none.toExpr), (`x, x), (`h, pf),
          (`hr, trueRefl), (`ht, mkApp (mkConst ``Flags.leb_none) (mkApp (mkConst ``unimplSet) rest[1]!))]⟩
    return ⟨FL.none, t, pf⟩
  if mi.cx && h.proj == ``X86.Helpers.Translate_Linear_To_Physical.Semantics.call then
    return ⟨⟨false, false, true⟩, FL.none, pf⟩
  return ⟨FL.none, FL.none, pf⟩

def callLemma (ctx : Ctx) (mi : MInfo) (x : Expr) (c : Name) (lvls : List Level)
    (args : Array Expr) (fuel : Nat := 1000000) : MetaM Res := do
  let fuel + 1 := fuel | throwError "callLemma: fuel exhausted"
  let info ← if ctx.diag then ensureLemmaD (fuel := fuel) c else ensureLemma (fuel := fuel) c
  let mut hyps := #[]
  for (i, projs) in info.hooks do
    let arg := args[i]!
    let .fvar fv := arg | throwError "{c}: instance argument {i} is not a hypothesis-carrying instance: {← ppExpr arg}"
    let some hs := ctx.hooks[fv]? | throwError "{c}: no hooks for instance {← ppExpr arg}"
    for p in projs do
      let some h := hs.find? (·.proj == p) | throwError "{c}: missing hook {p}"
      hyps := hyps.push h.hyp
  let pf := mkAppN (mkConst info.name lvls) (args ++ (← eArgs ctx.E) ++ hyps)
  if info.t.user && mi.tr && (← IO.getEnv "GENPAIR_TRACE").isSome then
    progressLog s!"  callee may trap: {c} in {ctx.owner}"
  let _ := x
  let _ := mi
  return ⟨info.r, info.t, pf⟩
termination_by structural fuel

def walkMatcher (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := 1000000) : MetaM Res := do
  let fuel + 1 := fuel | throwError "walkMatcher: fuel exhausted"
  let some app ← matchMatcherApp? x | throwError "not a matcher app"
  unless app.remaining.isEmpty do throwError "matcher with extra arguments"
  if app.toMatcherInfo.overlaps.isEmpty && app.discrInfos.all (·.hName?.isNone) then
    return ← walkCasesOn (fuel := fuel) ctx mi x
  let (splitterName, eqnNames) ← matchEqnsFor app.matcherName app.alts.size
  let rM ← mkFreshExprMVar (mkConst ``Flags)
  let tM ← mkFreshExprMVar (mkConst ``Flags)
  -- motive' := fun discrs => Rel E ?r ?t (matcher params motive discrs alts)
  let motiveTy ← inferType app.motive
  let motive' ← forallTelescope motiveTy fun ds _ => do
    let inner := mkAppN (mkConst app.matcherName app.matcherLevels.toList)
      (app.params ++ #[app.motive] ++ ds ++ app.alts)
    mkLambdaFVars ds (relTypeE mi ctx.E rM tM inner)
  -- the splitter with the motive in Prop
  let lvls := match app.uElimPos? with
    | some pos => app.matcherLevels.toList.set pos Level.zero
    | none => app.matcherLevels.toList
  let sp := mkAppN (mkConst splitterName lvls) (app.params ++ #[motive'] ++ app.discrs)
  let spTy ← inferType sp
  let mut results : Array (FL × FL) := #[]
  let mut altProofs : Array Expr := #[]
  let mut altTy := spTy
  for i in [:app.alts.size] do
    let .forallE _ aty rest _ := altTy | throwError "splitter alternatives"
    let (rr, pfi) ← forallTelescope aty fun zs target => do
      let target ← whnfR (target.headBeta)
      -- target: Rel E ?r ?t (matcher params motive pats alts)
      let lhs := target.appArg!
      let eqThm ← mkConstWithFreshMVarLevels eqnNames[i]!
      let (mvs, _, eqTy) ← forallMetaTelescope (← inferType eqThm)
      let some (_, l, rhs) := eqTy.eq? | throwError "matcher equation"
      unless ← foMatch l lhs do
        throwError "matcher equation does not apply: {app.matcherName}\n eq lhs: {← ppExpr l}\n target: {← ppExpr lhs}"
      -- hypotheses of the equation come from the splitter alternative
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
      let rhs ← instantiateMVars rhs
      let rhs := rhs.headBeta
      let res ← walk (fuel := fuel) ctx mi rhs
      -- weaken to ?r ?t later: build with mvars
      let w ← appNamed (relName mi.isPartial ``SRel.weaken ``PRel.weaken) []
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`r, res.r.toExpr), (`r', rM),
          (`t, res.t.toExpr), (`t', tM), (`x, rhs), (`h, res.pf), (`hr, trueRefl), (`ht, trueRefl)]
      -- Eq.mpr (congrArg (Rel E ?r ?t) eq) w
      let relF := mkAppN (mkConst (relConst mi)) #[mi.sig, mi.eps, mi.alpha, ctx.E, rM, tM]
      let mty := monadType mi
      let cong := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) mty (mkSort Level.zero) lhs rhs relF eqPf
      let pf := mkApp4 (mkConst ``Eq.mpr [Level.zero]) (mkApp relF lhs) (mkApp relF rhs) cong w
      return ((res.r, res.t), ← mkLambdaFVars zs pf)
    results := results.push rr
    altProofs := altProofs.push pfi
    altTy := rest
  let r := results.foldl (fun a (r, _) => a.union r) FL.none
  let t := match results[0]? with
    | some (_, t0) => results.foldl (fun a (_, t) => a.join t) t0
    | none => FL.none
  rM.mvarId!.assign r.toExpr
  tM.mvarId!.assign t.toExpr
  let pf ← instantiateMVars (mkAppN sp altProofs)
  return ⟨r, t, pf⟩
termination_by structural fuel


def walkCasesOn (ctx : Ctx) (mi : MInfo) (x : Expr) (fuel : Nat := 1000000) : MetaM Res := do
  let fuel + 1 := fuel | throwError "walkCasesOn: fuel exhausted"
  let some app ← matchMatcherApp? x (alsoCasesOn := true) | throwError "not a casesOn or matcher app"
  unless app.remaining.isEmpty do throwError "casesOn with extra arguments"
  let rM ← mkFreshExprMVar (mkConst ``Flags)
  let tM ← mkFreshExprMVar (mkConst ``Flags)
  let motiveTy ← inferType app.motive
  let motive' ← forallTelescope motiveTy fun ds _ => do
    let inner := mkAppN (mkConst app.matcherName app.matcherLevels.toList)
      (app.params ++ #[app.motive] ++ ds ++ app.alts)
    mkLambdaFVars ds (relTypeE mi ctx.E rM tM inner)
  let lvls := match app.uElimPos? with
    | some pos => app.matcherLevels.toList.set pos Level.zero
    | none => app.matcherLevels.toList
  let head := mkAppN (mkConst app.matcherName lvls) (app.params ++ #[motive'] ++ app.discrs)
  let mut results : Array (FL × FL) := #[]
  let mut altProofs : Array Expr := #[]
  for i in [:app.alts.size] do
    let alt := app.alts[i]!
    let n := app.altNumParams[i]!
    let (rr, pfi) ← lambdaBoundedTelescope alt n fun zs body => do
      let res ← walk (fuel := fuel) ctx mi body
      let w ← appNamed (relName mi.isPartial ``SRel.weaken ``PRel.weaken) []
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, ctx.E), (`r, res.r.toExpr), (`r', rM),
          (`t, res.t.toExpr), (`t', tM), (`x, body), (`h, res.pf), (`hr, trueRefl), (`ht, trueRefl)]
      return ((res.r, res.t), ← mkLambdaFVars zs w)
    results := results.push rr
    altProofs := altProofs.push pfi
  let r := results.foldl (fun a (r, _) => a.union r) FL.none
  let t := match results[0]? with
    | some (_, t0) => results.foldl (fun a (_, t) => a.join t) t0
    | none => FL.none
  rM.mvarId!.assign r.toExpr
  tM.mvarId!.assign t.toExpr
  let pf ← instantiateMVars (mkAppN head altProofs)
  return ⟨r, t, pf⟩
termination_by structural fuel

/-- The theorem for generated definition `c`, proving it first if needed. -/
def ensureLemma (c : Name) (fuel : Nat := 1000000) : MetaM LemInfo := do
  let fuel + 1 := fuel | throwError "ensureLemma: fuel exhausted"
  let name ← famName c
  if let some info := (← lemmaCache.get)[name]? then return info
  if let some why := (← failures.get)[name]? then throwError "{c} failed earlier: {why}"
  -- A theorem from an imported module.
  if let some ci := (← getEnv).find? name then
    let info ← readLemma c name ci.type
    lemmaCache.modify (·.insert name info)
    return info
  try
    let info ← proveLemma (fuel := fuel) c
    lemmaCache.modify (·.insert name info)
    return info
  catch e =>
    let msg ← e.toMessageData.toString
    failures.modify (·.insert name msg)
    throw e
termination_by structural fuel

/-- The theorem for `c` that never requires user mode: `Pair.c` when it does not, else `PairD.c`. -/
def ensureLemmaD (c : Name) (fuel : Nat := 1000000) : MetaM LemInfo := do
  let fuel + 1 := fuel | throwError "ensureLemmaD: fuel exhausted"
  let nameD ← famNameD c
  if let some info := (← lemmaCacheD.get)[nameD]? then return info
  if let some ci := (← getEnv).find? nameD then
    let info ← readLemma c nameD ci.type
    lemmaCacheD.modify (·.insert nameD info)
    return info
  let base ← ensureLemma (fuel := fuel) c
  if !base.r.user then
    lemmaCacheD.modify (·.insert nameD base)
    return base
  let info ← proveLemma (fuel := fuel) c (diag := true)
  lemmaCacheD.modify (·.insert nameD info)
  return info
termination_by structural fuel

/-- Read flags and hook layout back from an existing theorem. -/
def readLemma (c name : Name) (ty : Expr) : MetaM LemInfo := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "readLemma {c}"
  forallTelescope d.type fun params _ => do
    let n := params.size
    let hooks ← hookLayout params
    forallTelescope ty fun _ concl => do
      let some r ← evalFlags? (concl.getArg! 4) | throwError "readLemma flags"
      let some t ← evalFlags? (concl.getArg! 5) | throwError "readLemma set flags"
      return ⟨name, r, t, n, hooks⟩

def hookLayout (params : Array Expr) : MetaM (Array (Nat × Array Name)) := do
  let mut out := #[]
  for i in [:params.size] do
    let p := params[i]!
    if (← p.fvarId!.getBinderInfo).isInstImplicit then
      let fs ← hookFields p
      unless fs.isEmpty do
        let mut names := #[]
        for (proj, _, r) in fs do
          names := names ++ (← hookNames proj r)
        out := out.push (i, names)
  return out

def proveLemma (c : Name) (diag : Bool := false) (fuel : Nat := 1000000) : MetaM LemInfo := do
  let fuel + 1 := fuel | throwError "proveLemma: fuel exhausted"
  let some (.defnInfo d) := (← getEnv).find? c | throwError "not a definition {c}"
  let lvls := d.levelParams.map mkLevelParam
  forallTelescope d.type fun params res => do
    let some mi ← monadInfo? res | throwError "not a computation {c}"
    let σ := mi.sig
    withE σ fun E => do
      -- hooks
      let mut hookDecls : Array (Name × Expr) := #[]
      let mut layout : Array (Nat × Array Name) := #[]
      let mut perInst : Array (FVarId × Array (Name × Nat)) := #[]
      for i in [:params.size] do
        let p := params[i]!
        if (← p.fvarId!.getBinderInfo).isInstImplicit then
          let fs ← hookFields p
          unless fs.isEmpty do
            let mut idxs := #[]
            let mut names := #[]
            for (proj, projE, reader) in fs do
              for (hn, ht) in ← hookHypTypes E proj projE reader do
                idxs := idxs.push (hn, hookDecls.size)
                names := names.push hn
                hookDecls := hookDecls.push (Name.mkSimple ("h_" ++ hn.toString.replace "." "_"), ht)
            layout := layout.push (i, names)
            perInst := perInst.push (p.fvarId!, idxs)
      withLocalDeclsDND hookDecls fun hyps => do
        let mut hooks : Std.HashMap FVarId (Array HookHyp) := {}
        for (fv, idxs) in perInst do
          hooks := hooks.insert fv (idxs.map fun (proj, j) => ⟨proj, hyps[j]!⟩)
        let ctx : Ctx := { E, hooks, owner := c, diag }
        let body := d.value.beta params
        -- First without user mode; if that leaves user mode, needs `CR2` or fails, try again
        -- reading user mode from the processor.
        let first ← try (pure (Except.ok (← walk (fuel := fuel) ctx mi body) : Except Exception Res)) catch e => pure (.error e)
        if (← IO.getEnv "GENPAIR_TRACE").isSome then progressLog s!"  first walk of {c} returned"
        let reads := (body.find? fun e => e.isAppOf ``X86.State.CPL || e.isAppOf ``X86.State.Current_Event).isSome
        if (← IO.getEnv "GENPAIR_TRACE").isSome then
          progressLog s!"  first walk of {c}: ok {match first with | .ok _ => true | .error _ => false}, reads {reads}"
        let good (r : Res) : Bool := !r.t.user && !r.r.cr2
        -- a store frame never requires user mode (the store sites' theorems do not establish it)
        let store ← storeMode
        let res ← match first with
          | .ok r =>
            if good r || !reads || diag || mi.tr || store then pure r else
              try
                let r2 ← walk (fuel := fuel) { ctx with subst := true } mi body
                pure (if good r2 then r2 else r)
              catch _ => pure r
          | .error e =>
            if (!reads && !mi.frame) || diag || mi.tr || store then throw e else
              try walk (fuel := fuel) { ctx with subst := true } mi body catch e2 =>
                throwError "{e.toMessageData}\n  in user mode: {e2.toMessageData}"
        let concl := relType mi E res.r res.t (mkAppN (mkConst c lvls) params)
        let stmt ← mkForallFVars (params ++ (← eArgs E) ++ hyps) concl
        let pf ← instantiateMVars (← mkLambdaFVars (params ++ (← eArgs E) ++ hyps) res.pf)
        let name ← if diag then famNameD c else famName c
        addDecl <| .thmDecl { name, levelParams := d.levelParams, type := stmt, value := pf }
        return ⟨name, res.r, res.t, params.size, layout⟩
termination_by structural fuel

end

/-- `c`'s theorem under the hypothesis `hnpf : ¬ v = PF_Exception` for its first `Int` parameter
`v`, named `fam ++ c ++ npf`: deliveries of vector `v` then deliver no page fault. -/
def proveNpf (c : Name) : MetaM Unit := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "not a definition {c}"
  let lvls := d.levelParams.map mkLevelParam
  forallTelescope d.type fun params res => do
    let some mi ← monadInfo? res | throwError "not a computation {c}"
    let some v ← params.findM? (fun p => do return (← inferType p).isConstOf ``Int)
      | throwError "{c}: no Int parameter"
    let σ := mi.sig
    withE σ fun E => do
      let mut hookDecls : Array (Name × Expr) := #[]
      let mut perInst : Array (FVarId × Array (Name × Nat)) := #[]
      for i in [:params.size] do
        let p := params[i]!
        if (← p.fvarId!.getBinderInfo).isInstImplicit then
          let fs ← hookFields p
          unless fs.isEmpty do
            let mut idxs := #[]
            for (proj, projE, reader) in fs do
              for (hn, ht) in ← hookHypTypes E proj projE reader do
                idxs := idxs.push (hn, hookDecls.size)
                hookDecls := hookDecls.push (Name.mkSimple ("h_" ++ hn.toString.replace "." "_"), ht)
            perInst := perInst.push (p.fvarId!, idxs)
      withLocalDeclsDND hookDecls fun hyps => do
        let mut hooks : Std.HashMap FVarId (Array HookHyp) := {}
        for (fv, idxs) in perInst do
          hooks := hooks.insert fv (idxs.map fun (proj, j) => ⟨proj, hyps[j]!⟩)
        let eqTy := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Int) v (mkConst ``X86.Helpers.PF_Exception)
        withLocalDecl `hnpf .default (mkNot eqTy) fun h => do
          let ctx : Ctx := { E, hooks, owner := c, facts := #[(v, h)] }
          let body := d.value.beta params
          let res ← walk ctx mi body
          let concl := relType mi E res.r res.t (mkAppN (mkConst c lvls) params)
          let bs := params ++ (← eArgs E) ++ hyps ++ #[h]
          let stmt ← mkForallFVars bs concl
          let pf ← instantiateMVars (← mkLambdaFVars bs res.pf)
          let name := (← famName c) ++ `npf
          addDecl <| .thmDecl { name, levelParams := d.levelParams, type := stmt, value := pf }
          logInfo m!"{name}: r {repr res.r}, t {repr res.t}"

/-- `#gmctx_npf c`: prove `c`'s theorem assuming its `Int` parameter is not the page-fault
vector (`proveNpf`). -/
syntax (name := genpairNpfCmd) "#gmctx_npf " ident : command

@[command_elab genpairNpfCmd]
def elabGenpairNpf : CommandElab := fun stx => do
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
    proveNpf c

/-! ## Commands -/

/-- `#gmpair_frame P fam`: prove frames at the parameter `P`, naming theorems `fam ++ c`. -/
syntax (name := genpairFrameCmd) "#gmctx_frame " ident ident : command

@[command_elab genpairFrameCmd]
def elabGenpairFrame : CommandElab := fun stx => do
  let p ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  frameRef.set (some (p, stx[2].getId))

/-- `#gmpair_xframe fam`: prove external frames (`XFrame.SRel E`), naming theorems `fam ++ c`. -/
syntax (name := genpairXFrameCmd) "#gmctx_xframe " ident : command

@[command_elab genpairXFrameCmd]
def elabGenpairXFrame : CommandElab := fun stx =>
  frameRef.set (some (xframeMarker, stx[1].getId))

/-- `#gmpair_trap fam`: prove trap frames (`Trap.SRel E`, `E` marking the current task trapped),
naming theorems `fam ++ c`. -/
syntax (name := genpairTrapCmd) "#gmctx_trap " ident : command

@[command_elab genpairTrapCmd]
def elabGenpairTrap : CommandElab := fun stx =>
  frameRef.set (some (trapMarker, stx[1].getId))

/-- `#gmpair_store fam`: prove store frames (`XFrame.SRel P.I` for a parameter `P : Store.Param σ`,
with the store laws of `StoreRules.lean` as hook hypotheses), naming theorems `fam ++ c`. -/
syntax (name := genpairStoreCmd) "#gmctx_store " ident : command

@[command_elab genpairStoreCmd]
def elabGenpairStore : CommandElab := fun stx =>
  frameRef.set (some (storeMarker, stx[1].getId))

/-- `#gmpair_matchers_of M`: use the matcher splitters and equations that the walk of the imported
module `M` generated, instead of generating them again. -/
syntax (name := genpairMatchersOfCmd) "#gmctx_matchers_of " ident : command

@[command_elab genpairMatchersOfCmd]
def elabGenpairMatchersOf : CommandElab := fun stx =>
  matcherDonor.set (some stx[1].getId)

syntax (name := genpairFeaturesCmd) "#gmctx_features " ident ident : command

@[command_elab genpairFeaturesCmd]
def elabGenpairFeatures : CommandElab := fun stx => do
  featLazy.set (stx[1].getId == `lazy)
  featReader.set (stx[2].getId == `reader || stx[2].getId == `readerdebug)
  featDebug.set (stx[2].getId == `readerdebug)

syntax (name := genpairFrameOffCmd) "#gmctx_frame_off" : command

@[command_elab genpairFrameOffCmd]
def elabGenpairFrameOff : CommandElab := fun _ => frameRef.set none

syntax (name := genpairCmd) "#gmctx " ident+ : command

@[command_elab genpairCmd]
def elabGenpair : CommandElab := fun stx => do
  let ids := stx[1].getArgs
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    for id in ids do
      let c ← realizeGlobalConstNoOverloadWithInfo id
      try
        discard <| ensureLemma c
      catch e =>
        logError m!"{c}: {e.toMessageData}"

/-- The generated definitions reachable from `root`, callees before callers. -/
def closureOf (root : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let visited ← IO.mkRef ({} : NameSet)
  let out ← IO.mkRef (#[] : Array Name)
  let rec go (n : Name) (fuel : Nat := 1000000) : MetaM Unit := do
    let fuel + 1 := fuel | throwError "closureOf.go: fuel exhausted"
    if (← visited.get).contains n then return
    visited.modify (·.insert n)
    let some (.defnInfo d) := env.find? n | return
    unless (`X86).isPrefixOf n do return
    for c in d.value.getUsedConstants do
      go c (fuel := fuel)
    if (← isGeneratedDef n).isSome then out.modify (·.push n)
  go root
  out.get

syntax (name := genpairClosureCmd) "#gmctxclosure " ident (num)? : command

@[command_elab genpairClosureCmd]
def elabGenpairClosure : CommandElab := fun stx => do
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    let root ← realizeGlobalConstNoOverloadWithInfo stx[1]
    let limit := (stx[2].getOptional?.map (·.isNatLit?.getD 0)).getD 0
    let all ← closureOf root
    let all := if limit == 0 then all else all.extract 0 limit
    let mut ok : Nat := 0
    let mut bad : Array (Name × String) := #[]
    let start ← IO.monoMsNow
    -- `GENPAIR_PROGRESS=<file>`: append each member and the elapsed time to `<file>` (command
    -- output is captured until the command ends, so a killed run would show nothing).
    let progress ← match ← IO.getEnv "GENPAIR_PROGRESS" with
      | some path => some <$> IO.FS.Handle.mk path .append
      | none => pure none
    for c in all do
      if let some h := progress then
        h.putStrLn s!"genpair: {c} at {(← IO.monoMsNow) - start} ms"
        h.flush
      try
        tryCatchRuntimeEx (do discard <| ensureLemma c) fun e => do
          let key ← famName c
          failures.modify (·.insert key "runtime")
          throw e
        ok := ok + 1
      catch e =>
        let msg ← e.toMessageData.toString
        let msg := (msg.splitOn "\n").head!
        bad := bad.push (c, (msg.take 300).toString)
    let stop ← IO.monoMsNow
    unless bad.isEmpty do
      logError m!"genpair closure of {root}: {all.size} definitions, {ok} proved, {bad.size} failed, {stop - start} ms"
      for (c, m) in bad do
        unless m.contains "failed earlier" do
          logError m!"{c}: {m}"
      let later := bad.filter (·.2.contains "failed earlier") |>.map (·.1)
      unless later.isEmpty do
        logError m!"failed through a callee: {later.toList}"

/-- `c` is a `partial_fixpoint` of three explicit arguments whose page-fault deliveries need
`CR2`: prove its theorem by fixpoint induction, walking the functional with the recursive call
as a join point, separately for a page-fault vector and any other vector. -/
def proveFix (c : Name) : MetaM LemInfo := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "not a definition {c}"
  let lvls := d.levelParams.map mkLevelParam
  let fixName := c ++ `fixpoint_induct
  let fixInfo ← getConstInfo fixName
  forallTelescope d.type fun params res => do
    let some mi ← monadInfo? res | throwError "not a computation {c}"
    unless mi.isPartial do throwError "{c} is not partial"
    let n := params.size
    let P0 := params.extract 0 (n - 3)
    let vs := params.extract (n - 3) n
    let σ := mi.sig
    withE σ fun E => do
      let mut hookDecls : Array (Name × Expr) := #[]
      let mut layout : Array (Nat × Array Name) := #[]
      let mut perInst : Array (FVarId × Array (Name × Nat)) := #[]
      for i in [:P0.size] do
        let p := P0[i]!
        if (← p.fvarId!.getBinderInfo).isInstImplicit then
          let fs ← hookFields p
          unless fs.isEmpty do
            let mut idxs := #[]
            let mut names := #[]
            for (proj, projE, reader) in fs do
              for (hn, ht) in ← hookHypTypes E proj projE reader do
                idxs := idxs.push (hn, hookDecls.size)
                names := names.push hn
                hookDecls := hookDecls.push (Name.mkSimple ("h_" ++ hn.toString.replace "." "_"), ht)
            layout := layout.push (i, names)
            perInst := perInst.push (p.fvarId!, idxs)
      withLocalDeclsDND hookDecls fun hyps => do
        let mut hooks : Std.HashMap FVarId (Array HookHyp) := {}
        for (fv, idxs) in perInst do
          hooks := hooks.insert fv (idxs.map fun (proj, j) => ⟨proj, hyps[j]!⟩)
        let gTy ← inferType (mkAppN (mkConst c lvls) P0)
        let tFix : FL := ⟨false, false, true⟩
        let motive ← withLocalDecl `g .default gTy fun g => do
          mkLambdaFVars #[g] (← mkForallFVars vs (relType mi E FL.none tFix (mkAppN g vs)))
        let tys ← vs.mapM inferType
        let adm ← appNamed ``admissible_rel3 []
          [(`σ, σ), (`β, mi.alpha), (`E, E), (`ε, mi.eps), (`γ1, tys[0]!), (`γ2, tys[1]!), (`γ3, tys[2]!),
            (`r, FL.none.toExpr), (`t, tFix.toExpr)]
        let fixTy ← instantiateForall fixInfo.type (P0 ++ #[motive, adm])
        let .forallE _ stepTy _ _ := fixTy | throwError "fixpoint_induct shape"
        let stepPf ← forallBoundedTelescope stepTy (some 2) fun gi target => do
          let target := (← whnfR target).headBeta
          forallTelescope target fun vs2 tgt => do
            let tgt ← whnfR tgt
            let X := tgt.appArg!
            let jps : Std.HashMap FVarId JP := ({} : Std.HashMap FVarId JP).insert gi[0]!.fvarId! ⟨gi[1]!, FL.none, tFix⟩
            let ctx : Ctx := { E := E, hooks := hooks, owner := c, jps := jps }
            let v := vs2[0]!
            let pfC := mkConst ``X86.Helpers.PF_Exception
            let int := mkConst ``Int
            let eqTy := mkApp3 (mkConst ``Eq [Level.one]) int v pfC
            -- a page fault: the vector is a literal
            let X1 := X.replaceFVar v pfC
            let r1 ← walk ctx mi X1
            unless r1.r == FL.none do throwError "page-fault branch needs flags {repr r1.r}"
            let p1 ← weakenTo E mi r1 X1 FL.none tFix
            let motiveV ← mkLambdaFVars #[v] (relType mi E FL.none tFix X)
            let b1 ← withLocalDecl `h .default eqTy fun h => do
              let symm := mkApp4 (mkConst ``Eq.symm [Level.one]) int v pfC h
              mkLambdaFVars #[h] (mkApp6 (mkConst ``Eq.ndrec [Level.zero, Level.one]) int pfC motiveV p1 v symm)
            let b2 ← withLocalDecl `h .default (mkNot eqTy) fun h => do
              let r2 ← walk { ctx with facts := #[(v, h)] } mi X
              unless r2.r == FL.none do throwError "other branch needs flags {repr r2.r}"
              let p2 ← weakenTo E mi r2 X FL.none tFix
              mkLambdaFVars #[h] p2
            let dec := mkApp2 (mkConst ``Int.decEq) v pfC
            let pf := mkApp5 (mkConst ``dite [Level.zero]) (relType mi E FL.none tFix X) eqTy dec b1 b2
            mkLambdaFVars (gi ++ vs2) pf
        let value := mkAppN (mkConst fixName lvls) (P0 ++ #[motive, adm, stepPf] ++ vs)
        let concl := relType mi E FL.none tFix (mkAppN (mkConst c lvls) params)
        let stmt ← mkForallFVars (params ++ (← eArgs E) ++ hyps) concl
        let pf ← instantiateMVars (← mkLambdaFVars (params ++ (← eArgs E) ++ hyps) value)
        let name ← famName c
        addDecl <| .thmDecl { name, levelParams := d.levelParams, type := stmt, value := pf }
        let info : LemInfo := ⟨name, FL.none, tFix, params.size, layout⟩
        lemmaCache.modify (·.insert name info)
        return info

/-- Close one hook goal of a generated theorem at concrete instances: an equation for a read-only
choice binding by `rfl`, a goal a local hypothesis states, or a relation by walking the instance's
method. Local hypotheses `∀ xs, SRel E r t y` are used for the computations they name, and
`∀ x y, E x y → x = y` lets the walker read the external state. -/
elab "gmctx_hook" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let lctx ← getLCtx
  let mut extras : Array Expr := #[]
  let mut extEq : Option Expr := none
  for d in lctx do
    if d.isImplementationDetail then continue
    let t := stripForallMData (← instantiateMVars d.type)
    let isRel ← forallTelescope t fun _ c => pure (isRelApp c)
    if isRel then extras := extras.push d.toExpr
    let isEq ← forallTelescope t fun xs c => pure (xs.size == 3 && c.isAppOf ``Eq)
    if isEq then extEq := some d.toExpr
  let pf ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    forallTelescope ty fun xs body => do
      if body.isAppOf ``Eq then
        let some (_, l, _) := body.eq? | throwError "equation"
        return ← mkLambdaFVars xs (← mkEqRefl l)
      unless isRelApp body do throwError "gmpair_hook: not a hook goal"
      -- a local hypothesis that states the goal (about the same computation)
      for h in extras do
        let hty := stripForallMData (← instantiateMVars (← inferType h))
        let (mvs, _, c) ← forallMetaTelescope hty
        unless c.appArg!.getAppFn == body.appArg!.getAppFn do continue
        if ← isDefEq c body then
          return ← mkLambdaFVars xs (← instantiateMVars (mkAppN h mvs))
      let x := body.appArg!
      let some mi ← monadInfo? (← inferType x) | throwError "gmpair_hook: not a computation"
      let E := body.getArg! 3
      let some r ← evalFlags? (body.getArg! 4) | throwError "gmpair_hook: requirement flags"
      let some t ← evalFlags? (body.getArg! 5) | throwError "gmpair_hook: established flags"
      let ctx : Ctx := { E, owner := `hook, extEq, extras }
      -- a generated computation is walked in place, so the local hypotheses reach its calls
      let x' ← match x.getAppFn.constName? with
        | some c => do
          if (← isGeneratedDef c).isSome && !extras.isEmpty then
            pure ((← unfoldDefinition? x).getD x).headBeta
          else pure x
        | none => pure x
      let res ← walk ctx mi x'
      mkLambdaFVars xs (← weakenTo E mi res x r t)
  g.assign (← instantiateMVars pf)
  Lean.Elab.Tactic.replaceMainGoal []

syntax (name := genpairDiagCmd) "#gmctx_diag " ident+ : command

@[command_elab genpairDiagCmd]
def elabGenpairDiag : CommandElab := fun stx => do
  let ids := stx[1].getArgs
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    for id in ids do
      let c ← realizeGlobalConstNoOverloadWithInfo id
      try
        discard <| ensureLemmaD c
      catch e =>
        logError m!"{c}: {e.toMessageData}"

syntax (name := genpairReqCmd) "#gmctx_requirements" : command

/-- List the proved definitions that need scratch flags at entry, and the instruction handlers
that do not establish `Next_IP` on success. -/
@[command_elab genpairReqCmd]
def elabGenpairReq : CommandElab := fun _ => do
  liftTermElabM do
    let cache ← lemmaCache.get
    for (c, info) in cache.toList do
      if info.r.nip || info.r.cr2 then
        logInfo m!"needs {repr info.r}: {c}"
    for (c, info) in cache.toList do
      if (`X86.Instructions).isPrefixOf c && !(`X86.Instructions.Operations).isPrefixOf c && !info.t.nip then
        logInfo m!"no Next_IP: {c}"
      if ((`X86.Helpers).isPrefixOf c && (c.toString.startsWith "X86.Helpers.Decode" ||
          c == ``X86.Helpers.Fetch_And_Execute)) && !info.t.nip then
        logInfo m!"decoder without Next_IP: {c}"

syntax (name := genpairFixCmd) "#gmctx_fix " ident : command

@[command_elab genpairFixCmd]
def elabGenpairFix : CommandElab := fun stx => do
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
    discard <| realizeGlobalConstNoOverloadWithInfo (mkIdent (c ++ `fixpoint_induct))
    discard <| proveFix c

/-- `c` reads a scratch field before a privilege check that faults in user mode: prove its
theorem from an equation `eq : ∀ params proc, proc.CPL = 3 → c params proc = y proc`, walking `y`,
and require user mode. -/
def proveUser (c eq : Name) : MetaM LemInfo := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "not a definition {c}"
  let lvls := d.levelParams.map mkLevelParam
  forallTelescope d.type fun params res => do
    let some mi ← monadInfo? res | throwError "not a computation {c}"
    let σ := mi.sig
    withE σ fun E => do
      let mut hookDecls : Array (Name × Expr) := #[]
      let mut layout : Array (Nat × Array Name) := #[]
      let mut perInst : Array (FVarId × Array (Name × Nat)) := #[]
      for i in [:params.size] do
        let p := params[i]!
        if (← p.fvarId!.getBinderInfo).isInstImplicit then
          let fs ← hookFields p
          unless fs.isEmpty do
            let mut idxs := #[]
            let mut names := #[]
            for (proj, projE, reader) in fs do
              for (hn, ht) in ← hookHypTypes E proj projE reader do
                idxs := idxs.push (hn, hookDecls.size)
                names := names.push hn
                hookDecls := hookDecls.push (Name.mkSimple ("h_" ++ hn.toString.replace "." "_"), ht)
            layout := layout.push (i, names)
            perInst := perInst.push (p.fvarId!, idxs)
      withLocalDeclsDND hookDecls fun hyps => do
        let mut hooks : Std.HashMap FVarId (Array HookHyp) := {}
        for (fv, idxs) in perInst do
          hooks := hooks.insert fv (idxs.map fun (proj, j) => ⟨proj, hyps[j]!⟩)
        let ctx : Ctx := { E := E, hooks := hooks, owner := c }
        let eqE := mkAppN (mkConst eq lvls) params
        let y ← forallTelescope (← inferType eqE) fun xs body => do
          let some (_, _, rhs) := body.eq? | throwError "equation shape"
          let rhs := rhs.consumeMData
          unless rhs.isApp && rhs.appArg! == xs[0]! do throwError "equation right side"
          return rhs.appFn!
        let resY ← walk ctx mi y
        let r := resY.r.union ⟨false, false, true⟩
        let pfY ← weakenTo E mi resY y r resY.t
        let x := mkAppN (mkConst c lvls) params
        let pf ← appNamed ``srel_of_user_eq []
          [(`σ, σ), (`ε, mi.eps), (`α, mi.alpha), (`E, E), (`x, x), (`y, y), (`r, r.toExpr),
            (`t, resY.t.toExpr), (`hr, trueRefl), (`h, eqE), (`hy, pfY)]
        let concl := relType mi E r resY.t x
        let stmt ← mkForallFVars (params ++ (← eArgs E) ++ hyps) concl
        let pf ← instantiateMVars (← mkLambdaFVars (params ++ (← eArgs E) ++ hyps) pf)
        let name ← famName c
        addDecl <| .thmDecl { name, levelParams := d.levelParams, type := stmt, value := pf }
        let info : LemInfo := ⟨name, r, resY.t, params.size, layout⟩
        lemmaCache.modify (·.insert name info)
        return info

syntax (name := genpairUserCmd) "#gmctx_user " ident ident : command

@[command_elab genpairUserCmd]
def elabGenpairUser : CommandElab := fun stx => do
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
    let eq ← realizeGlobalConstNoOverloadWithInfo stx[2]
    discard <| proveUser c eq

/-- `c`, a total helper returning `Unit` with no hook fields, is a no-op at every state with the
frame's controls (in frame mode only): prove its theorem from `srel_of_noop`, with the equation
`Eq.refl`, checked by the kernel only. The meta-level unifier cannot evaluate the frame's
controls, and the kernel does so quickly. -/
def proveNoop (c : Name) : MetaM LemInfo := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "not a definition {c}"
  unless (← frameRef.get).isSome do throwError "#gmctx_noop needs the frame mode"
  let lvls := d.levelParams.map mkLevelParam
  forallTelescope d.type fun params res => do
    let some mi ← monadInfo? res | throwError "not a computation {c}"
    if mi.isPartial then throwError "#gmctx_noop: {c} may diverge"
    unless ← isDefEq mi.alpha (mkConst ``Unit) do throwError "#gmctx_noop: {c} does not return Unit"
    for p in params do
      if (← p.fvarId!.getBinderInfo).isInstImplicit then
        unless (← hookFields p).isEmpty do throwError "#gmctx_noop: {c} has hook fields"
    withE mi.sig fun E => do
      let x := mkAppN (mkConst c lvls) params
      let thm := ``LinuxUserProofs.Generated.Ctx.srel_of_noop
      let v := mkConst ``Unit.unit
      let args : List (Name × Expr) :=
        [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`E, E), (`x, x), (`v, v)]
      let hTy ← binderTypeNamed thm args `h
      let h ← forallTelescope hTy fun as body => do
        let some (_, l, _) := body.eq? | throwError "#gmctx_noop: equation shape"
        mkLambdaFVars as (← mkEqRefl l)
      let pf := mkAppN (mkConst thm) #[mi.sig, mi.eps, mi.alpha, E, x, v, h]
      let some (.thmInfo ti) := (← getEnv).find? thm | throwError "no {thm}"
      unless ti.type.getForallBinderNames == [`σ, `ε, `α, `E, `x, `v, `h] do
        throwError "#gmctx_noop: unexpected binders of {thm}"
      let concl := relType mi E FL.none FL.none x
      let stmt ← mkForallFVars (params ++ (← eArgs E)) concl
      let pf ← instantiateMVars (← mkLambdaFVars (params ++ (← eArgs E)) pf)
      let name ← famName c
      addDecl <| .thmDecl { name, levelParams := d.levelParams, type := stmt, value := pf }
      let info : LemInfo := ⟨name, FL.none, FL.none, params.size, #[]⟩
      lemmaCache.modify (·.insert name info)
      return info

syntax (name := genpairNoopCmd) "#gmctx_noop " ident : command

@[command_elab genpairNoopCmd]
def elabGenpairNoop : CommandElab := fun stx => do
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
    discard <| proveNoop c

/-- `#gmctx_const c v`: in frame mode, `c` (fully applied) returns `v` and changes nothing at
every state with the frame's controls. Adds the value lemma `famK ++ c`
(`∀ params a, c params (fixC E a) = (.ok v, fixC E a)`, by `Eq.refl`, checked by the kernel only),
used at binds (`bind_const`), and the theorem `fam ++ c` (`srel_of_noop`) unless it exists. -/
def proveConst (c : Name) (vStx : Syntax) : TermElabM Unit := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "not a definition {c}"
  let some (_, fam) ← frameRef.get | throwError "#gmctx_const needs the frame mode"
  let lvls := d.levelParams.map mkLevelParam
  forallTelescope d.type fun params res => do
    let some mi ← monadInfo? res | throwError "not a computation {c}"
    if mi.isPartial then throwError "#gmctx_const: {c} may diverge"
    for p in params do
      if (← p.fvarId!.getBinderInfo).isInstImplicit then
        unless (← hookFields p).isEmpty do throwError "#gmctx_const: {c} has hook fields"
    let v ← Term.elabTermEnsuringType vStx mi.alpha
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "#gmctx_const: the value has metavariables"
    withE mi.sig fun E => do
      let x := mkAppN (mkConst c lvls) params
      let st := mkApp (mkConst ``X86.State) mi.sig
      let errTy := mkApp (mkConst ``X86.Runtime.Error) mi.eps
      let (kStmt, kPf) ← withLocalDeclD `a st fun a => do
        let s := mkApp3 (mkConst ``Frame.fixC) mi.sig E a
        let lhs := mkApp x s
        let okv ← mkAppOptM ``Except.ok #[some errTy, some mi.alpha, some v]
        let rhs ← mkAppM ``Prod.mk #[okv, s]
        let eq ← mkEq lhs rhs
        return (← mkForallFVars #[a] eq, ← mkLambdaFVars #[a] (← mkEqRefl lhs))
      let xs := params ++ (← eArgs E)
      let kName := fam.appendAfter "K" ++ c
      let kTy ← mkForallFVars xs kStmt
      let kVal ← instantiateMVars (← mkLambdaFVars xs kPf)
      addDecl <| .thmDecl { name := kName, levelParams := d.levelParams, type := kTy, value := kVal }
      let name ← famName c
      unless (← getEnv).contains name do
        let thm := ``LinuxUserProofs.Generated.Ctx.srel_of_noop
        let pf := mkAppN (mkConst thm) #[mi.sig, mi.eps, mi.alpha, E, x, v, kPf]
        let concl := relType mi E FL.none FL.none x
        let sTy ← mkForallFVars xs concl
        let sVal ← instantiateMVars (← mkLambdaFVars xs pf)
        addDecl <| .thmDecl { name, levelParams := d.levelParams, type := sTy, value := sVal }
        lemmaCache.modify (·.insert name ⟨name, FL.none, FL.none, params.size, #[]⟩)

syntax (name := genpairConstCmd) "#gmctx_const " ident term : command

@[command_elab genpairConstCmd]
def elabGenpairConst : CommandElab := fun stx => do
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
    proveConst c stx[2]

end ProvableZdr.Gate.Proof.Sub.GenModel.CtxWalk
