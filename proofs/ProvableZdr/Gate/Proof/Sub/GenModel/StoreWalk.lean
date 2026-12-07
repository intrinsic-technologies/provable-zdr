import ProvableZdr.Gate.Proof.Sub.GenModel.Walk

/-!
# Store sites of the generated step

The store frame of a generated definition that stores to memory (`#gmstore_site c`). The body of
such a definition translates a linear record for writing and then stores through the record it got.
The walk follows the body with the rules of `StoreRules.lean`:

* it remembers the byte count of the records that `Create_Linear_Address` and
  `Create_Logical_Address` return, and carries it through `Translate_Logical_To_Linear`;
* at a write translation it takes the grant, and proves what follows up to the store with the grant
  (`GKeeps`): only a retag of the record, an unimplemented-feature marker or a port read may come
  between;
* every other computation is proved by the walker of `Walk.lean` in store mode.

Local definitions and join points are substituted, so the record a store names is the one the
translation returned. The theorem has the shape of the walker's theorems, which use it at the calls
of `c`. The kernel checks every proof term.
-/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.Walk

open Lean Meta Elab Command
open LinuxUserProofs.Generated

/-! ## Values -/

/-- A rule of `StoreRules.lean` applied to arguments given by binder name. -/
def sApp (c : Name) (args : List (Name × Expr)) : MetaM Expr := appNamed c [] args

def resType (mi : MInfo) (x Q : Expr) : Expr :=
  mkAppN (mkConst ``Store.Res) #[mi.sig, mi.eps, mi.alpha, x, Q]

/-- A proof of `Store.Res x Q` for a computation `x` whose results are the values of the `pure`s in
tail position, each satisfying the equation `Q v` by `rfl`. Join points are proved once. -/
def resWalk (mi : MInfo) (Q : Expr) (jps : Std.HashMap FVarId Expr) (x : Expr) (fuel : Nat := 1000000) :
    MetaM Expr := do
  let fuel + 1 := fuel | throwError "resWalk: fuel exhausted"
  let x := x.consumeMData
  let base := [(`σ, mi.sig), (`ε, mi.eps), (`Q, Q)]
  if let .letE n ty v b _ := x then
    let isComp ← forallTelescope ty fun _ res => do return (← monadInfoCore? res).isSome
    return ← withLetDecl n ty v fun fv => do
      unless isComp do
        return ← mkLetFVars #[fv] (← resWalk (fuel := fuel) mi Q jps (b.instantiate1 fv))
      -- a join point returns the computation's values
      let (hTy, hPf) ← lambdaTelescope v fun ys body => do
        let some bmi ← monadInfoCore? (← inferType body) | throwError "res: join point type"
        let pf ← resWalk (fuel := fuel) bmi Q jps body
        return (← mkForallFVars ys (resType bmi (mkAppN fv ys) Q), ← mkLambdaFVars ys pf)
      withLetDecl (n.appendAfter "_res") hTy hPf fun hv => do
        let pf ← resWalk (fuel := fuel) mi Q (jps.insert fv.fvarId! hv) (b.instantiate1 fv)
        mkLetFVars #[fv, hv] pf
  let xb := x.headBeta
  if xb != x then return ← resWalk (fuel := fuel) mi Q jps xb
  let args := x.getAppArgs
  if let .fvar fv := x.getAppFn then
    if let some h := jps[fv]? then return mkAppN h args
  if x.isAppOfArity ``Bind.bind 6 then
    let α := args[2]!
    let β := args[3]!
    let k := args[5]!
    let k := if k.isLambda then k else .lam `v α (mkApp k (.bvar 0)) .default
    let .lam kn kt kb _ := k | unreachable!
    let hk ← withLocalDecl kn .default kt fun v => do
      mkLambdaFVars #[v] (← resWalk (fuel := fuel) { mi with alpha := β } Q jps (kb.instantiate1 v))
    return ← sApp ``Store.res_bind
      (base ++ [(`α, α), (`β, β), (`x, args[4]!), (`k, k), (`hk, hk)])
  if x.isAppOfArity ``ite 5 then
    let hx ← resWalk (fuel := fuel) mi Q jps args[3]!
    let hy ← resWalk (fuel := fuel) mi Q jps args[4]!
    return ← sApp ``Store.res_ite
      (base ++ [(`α, mi.alpha), (`c, args[1]!), (`inst, args[2]!), (`x, args[3]!), (`y, args[4]!),
        (`hx, hx), (`hy, hy)])
  if x.isAppOfArity ``Pure.pure 4 then
    let v := args[3]!
    let goal := (mkApp Q v).headBeta
    let some (_, lhs, _) := goal.eq? | throwError "res: the property is not an equation:{indentExpr goal}"
    let h ← mkExpectedTypeHint (← mkEqRefl lhs) goal
    return ← sApp ``Store.res_pure (base ++ [(`α, mi.alpha), (`v, v), (`h, h)])
  throwError "res: unsupported computation in tail position:{indentExpr x}"
termination_by structural fuel

/-- Close `Store.Res (c args) Q`, `Q v` an equation that holds by `rfl` at every value the
definition `c` returns: the value walk of the body of `c`. -/
elab "res_walk_rfl" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOfArity ``Store.Res 5 do throwError "res_walk_rfl: not a value goal"
  let x := ty.getArg! 3
  let Q := ty.getArg! 4
  let some mi ← monadInfoCore? (← inferType x) | throwError "res_walk_rfl: not a computation"
  let some body ← unfoldDefinition? x | throwError "res_walk_rfl: cannot unfold{indentExpr x}"
  let pf ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    resWalk mi Q {} body.headBeta
  g.assign (← mkExpectedTypeHint (← instantiateMVars pf) ty)
  Lean.Elab.Tactic.replaceMainGoal []

end ProvableZdr.Gate.Proof.Sub.GenModel.Walk

namespace LinuxUserProofs.Generated.Store

open X86 X86.Runtime X86.Helpers

/-- The linear record has the byte count of the logical record. -/
theorem res_translate_logical_to_linear {σ : Type} [X86.Get_CPUID_Value.Binding σ]
    [X86.Config.Value.Feature_4G_Limit_Treated_As_Flat_Segment]
    [X86.Accelerate (X86.Helpers.Is_64Bit_Code_Segment.source (σ := σ))]
    (logical : Address_Translation) (alignment_type : Memory_Alignment_Type)
    (code_segment : Segment) (is_instruction_fetch : Bool) :
    Res (Translate_Logical_To_Linear (σ := σ) logical alignment_type code_segment is_instruction_fetch)
      (fun v => v.num_bytes = logical.num_bytes) := by
  res_walk_rfl

end LinuxUserProofs.Generated.Store

namespace ProvableZdr.Gate.Proof.Sub.GenModel.Walk

open Lean Meta Elab Command
open LinuxUserProofs.Generated

/-! ## Store sites -/

structure SCtx where
  ctx : Ctx
  /-- The parameter record. -/
  P : Expr
  /-- Byte counts: a record, a size, and a proof of `Store.Counted record size`. -/
  counted : Array (Expr × Expr × Expr) := #[]

def findHookHyp (ctx : Ctx) (name : Name) : MetaM Expr := do
  for (_, hs) in ctx.hooks.toList do
    if let some h := hs.find? (·.proj == name) then return h.hyp
  throwError "store site: no hypothesis {name}"

def keepsType (mi : MInfo) (I x : Expr) : Expr :=
  mkAppN (mkConst ``Store.Keeps) #[mi.sig, mi.eps, mi.alpha, I, x]

def gkeepsType (mi : MInfo) (P l p x : Expr) : Expr :=
  mkAppN (mkConst ``Store.GKeeps) #[mi.sig, mi.eps, mi.alpha, P, l, p, x]

def countedType (l size : Expr) : Expr := mkApp2 (mkConst ``Store.Counted) l size

def falseRefl : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)

/-- `Store.Keeps I x` for a computation without a store, by the walker. -/
def leafKeeps (sc : SCtx) (mi : MInfo) (x : Expr) : MetaM Expr := do
  let res ← walk sc.ctx mi x
  if res.r.user then throwError "store site: a computation requires user mode:{indentExpr x}"
  sApp ``Store.keeps_of_srel
    [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`I, sc.ctx.E), (`r, res.r.toExpr),
      (`t, res.t.toExpr), (`x, x), (`h, res.pf), (`hr, falseRefl)]

/-- The value theorem `thm` at the computation `x`: its property and its proof. -/
def resLemma? (thm : Name) (x : Expr) : MetaM (Option (Expr × Expr)) := do
  let c ← mkConstWithFreshMVarLevels thm
  let (mvs, _, concl) ← forallMetaTelescope (← inferType c)
  unless concl.isAppOfArity ``Store.Res 5 do return none
  unless ← isDefEq (concl.getArg! 3) x do return none
  let pf ← instantiateMVars (mkAppN c mvs)
  if pf.hasExprMVar then return none
  return some (← instantiateMVars (concl.getArg! 4), pf)

/-- A proof that the record `l` covers the bytes of a `size`-bit access, from the known counts. -/
def findCounted (sc : SCtx) (l size : Expr) : MetaM Expr := do
  let want := countedType l size
  for (_, size0, h0) in sc.counted.reverse do
    if ← isDefEq size0 size then
      if ← isDefEq want (← inferType h0) then return ← mkExpectedTypeHint h0 want
  throwError "store site: no byte count of the record{indentExpr l}\nat size{indentExpr size}"

def isStore (x : Expr) : Bool := x.isAppOfArity ``X86.Helpers.Physical_Mem_Write 5

/-- The store `x` of the granted record `p` (possibly retagged) keeps `I` under the grant. -/
def storeProof (sc : SCtx) (l p : Expr) (mi : MInfo) (x : Expr) : MetaM Expr := do
  let a := x.getAppArgs
  let hw ← findHookHyp sc.ctx (``X86.Helpers.Physical_Mem_Write.Binding.call ++ `_write)
  let hc ← findCounted sc l a[3]!
  let base := [(`σ, mi.sig), (`wr, a[1]!), (`P, sc.P), (`l, l), (`p, p), (`size, a[3]!),
    (`value, a[4]!), (`hw, hw), (`hc, hc)]
  if a[2]! == p then return ← sApp ``Store.gkeeps_write base
  let m ← mkFreshExprMVar (mkConst ``X86.Helpers.Memory_Type)
  unless ← isDefEq a[2]! (mkApp2 (mkConst ``Store.retag) p m) do
    throwError "store site: the stored record is not the translated one:{indentExpr a[2]!}"
  let pf ← sApp ``Store.gkeeps_write_retag (base ++ [(`m, ← instantiateMVars m)])
  mkExpectedTypeHint pf (gkeepsType mi sc.P l p x)

/-- `pure v >>= k` is `k v`: the equation, and the right side. -/
def pureBind (x v k : Expr) : MetaM (Expr × Expr) := do
  let rhs := (mkApp k v).headBeta
  let e ← mkAppOptM ``spure_bind #[none, none, none, none, some v, some k]
  return (← mkExpectedTypeHint e (← mkEq x rhs), rhs)

mutual

/-- `Store.Keeps I x` for the body `x` of a store site. -/
def keepsWalk (sc : SCtx) (mi : MInfo) (x : Expr) (fuel : Nat := 1000000) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "keepsWalk: fuel exhausted"
  let x := x.consumeMData
  if let .letE _ _ v b _ := x then return ← keepsWalk (fuel := fuel) sc mi (b.instantiate1 v)
  let xb := x.headBeta
  if xb != x then return ← keepsWalk (fuel := fuel) sc mi xb
  let I := sc.ctx.E
  let base := [(`σ, mi.sig), (`ε, mi.eps), (`I, I)]
  let args := x.getAppArgs
  if x.isAppOfArity ``ite 5 then
    let hx ← keepsWalk (fuel := fuel) sc mi args[3]!
    let hy ← keepsWalk (fuel := fuel) sc mi args[4]!
    return ← sApp ``Store.keeps_ite
      (base ++ [(`α, mi.alpha), (`c, args[1]!), (`inst, args[2]!), (`x, args[3]!), (`y, args[4]!),
        (`hx, hx), (`hy, hy)])
  if let some c := x.getAppFn.constName? then
    if isMatcherCore (← getEnv) c then
      if let ReduceMatcherResult.reduced e ← Meta.reduceMatcher? x then
        return ← keepsWalk (fuel := fuel) sc mi e.headBeta
  unless x.isAppOfArity ``Bind.bind 6 do return ← leafKeeps sc mi x
  let α := args[2]!
  let β := args[3]!
  let xa := args[4]!
  let k := args[5]!
  let k := if k.isLambda then k else .lam `v α (mkApp k (.bvar 0)) .default
  let .lam kn kt kb _ := k | unreachable!
  let mx := { mi with alpha := α }
  let mk := { mi with alpha := β }
  let xh := xa.headBeta.consumeMData
  let bindArgs := base ++ [(`α, α), (`β, β), (`x, xa), (`k, k)]
  if isGet xa then
    let hk ← withLocalDecl kn .default kt fun s => do
      mkLambdaFVars #[s] (← keepsWalk (fuel := fuel) sc mk (kb.instantiate1 s))
    return ← sApp ``Store.keeps_get_bind (bindArgs ++ [(`hk, hk)])
  if xh.isAppOfArity ``Pure.pure 4 then
    let (e, rhs) ← pureBind x (xh.getArg! 3) k
    let pf ← keepsWalk (fuel := fuel) sc mi rhs
    let motive ← withLocalDecl `z .default (← inferType x) fun z =>
      mkLambdaFVars #[z] (keepsType mi I z)
    return ← mkEqMPR (← mkCongrArg motive e) pf
  let head := xh.getAppFn.constName?.getD .anonymous
  -- a record with its byte count
  if head == ``X86.Helpers.Create_Linear_Address || head == ``X86.Helpers.Create_Logical_Address then
    let thm := if head == ``X86.Helpers.Create_Linear_Address then ``Store.res_create_linear_address
      else ``Store.res_create_logical_address
    let some (Q, hv) ← resLemma? thm xh | throwError "store site: {thm} does not apply to{indentExpr xh}"
    let size := xh.appArg!
    let hx ← leafKeeps sc mx xa
    let hk ← withLocalDecl kn .default kt fun v =>
      withLocalDecl `hv .default (countedType v size) fun h => do
        let sc' := { sc with counted := sc.counted.push (v, size, h) }
        mkLambdaFVars #[v, h] (← keepsWalk (fuel := fuel) sc' mk (kb.instantiate1 v))
    return ← sApp ``Store.keeps_bind_val (bindArgs ++ [(`Q, Q), (`hx, hx), (`hv, hv), (`hk, hk)])
  -- the linear record has the byte count of the logical one
  if head == ``X86.Helpers.Translate_Logical_To_Linear then
    let some (Q, hv) ← resLemma? ``Store.res_translate_logical_to_linear xh |
      throwError "store site: the value theorem does not apply to{indentExpr xh}"
    let la := xh.getAppArgs
    let logical := la[la.size - 4]!
    let hx ← leafKeeps sc mx xa
    let hk ← withLocalDecl kn .default kt fun v =>
      withLocalDecl `hv .default (mkApp Q v).headBeta fun h => do
        let mut counted := sc.counted
        for (_, size0, h0) in sc.counted do
          let want := countedType logical size0
          if ← isDefEq want (← inferType h0) then
            let hc ← sApp ``Store.Counted.of_eq
              [(`l, v), (`l0, logical), (`size, size0), (`h, h), (`h0, ← mkExpectedTypeHint h0 want)]
            counted := counted.push (v, size0, hc)
        mkLambdaFVars #[v, h] (← keepsWalk (fuel := fuel) { sc with counted } mk (kb.instantiate1 v))
    return ← sApp ``Store.keeps_bind_val (bindArgs ++ [(`Q, Q), (`hx, hx), (`hv, hv), (`hk, hk)])
  -- a write translation: what follows runs with the grant
  if head == ``X86.Helpers.Translate_Linear_To_Physical.interpreted && xh.getAppNumArgs == 4 then
    if (← whnfR xh.appArg!).isConstOf ``X86.Helpers.Memory_Access_Type.Memory_Write then
      let l := xh.getArg! 2
      let hx ← leafKeeps sc mx xa
      let hgrant ← findHookHyp sc.ctx
        (``X86.Helpers.Translate_Linear_To_Physical.Semantics.call ++ `_grant)
      let hk ← withLocalDecl kn .default kt fun p => do
        mkLambdaFVars #[p] (← gkeepsWalk (fuel := fuel) sc l p mk (kb.instantiate1 p))
      return ← sApp ``Store.grant_bind
        [(`σ, mi.sig), (`ε, mi.eps), (`β, β), (`P, sc.P), (`l, l), (`x, xa), (`k, k), (`hx, hx),
          (`hg, mkApp hgrant l), (`hk, hk)]
  let hx ← leafKeeps sc mx xa
  let hk ← withLocalDecl kn .default kt fun v => do
    mkLambdaFVars #[v] (← keepsWalk (fuel := fuel) sc mk (kb.instantiate1 v))
  sApp ``Store.keeps_bind (bindArgs ++ [(`hx, hx), (`hk, hk)])
termination_by structural fuel

/-- `Store.GKeeps P l p x` for what follows the write translation of `l` to `p`, up to the store. -/
def gkeepsWalk (sc : SCtx) (l p : Expr) (mi : MInfo) (x : Expr) (fuel : Nat := 1000000) : MetaM Expr := do
  let fuel + 1 := fuel | throwError "gkeepsWalk: fuel exhausted"
  let x := x.consumeMData
  if let .letE _ _ v b _ := x then return ← gkeepsWalk (fuel := fuel) sc l p mi (b.instantiate1 v)
  let xb := x.headBeta
  if xb != x then return ← gkeepsWalk (fuel := fuel) sc l p mi xb
  let base := [(`σ, mi.sig), (`ε, mi.eps), (`P, sc.P), (`l, l), (`p, p)]
  let args := x.getAppArgs
  if x.isAppOfArity ``ite 5 then
    let hx ← gkeepsWalk (fuel := fuel) sc l p mi args[3]!
    let hy ← gkeepsWalk (fuel := fuel) sc l p mi args[4]!
    return ← sApp ``Store.gkeeps_ite
      (base ++ [(`α, mi.alpha), (`c, args[1]!), (`inst, args[2]!), (`x, args[3]!), (`y, args[4]!),
        (`hx, hx), (`hy, hy)])
  if let some c := x.getAppFn.constName? then
    if isMatcherCore (← getEnv) c then
      if let ReduceMatcherResult.reduced e ← Meta.reduceMatcher? x then
        return ← gkeepsWalk (fuel := fuel) sc l p mi e.headBeta
  if isStore x then return ← storeProof sc l p mi x
  unless x.isAppOfArity ``Bind.bind 6 do
    throwError "store site: after a write translation:{indentExpr x}"
  let α := args[2]!
  let β := args[3]!
  let xa := args[4]!
  let k := args[5]!
  let k := if k.isLambda then k else .lam `v α (mkApp k (.bvar 0)) .default
  let .lam kn kt kb _ := k | unreachable!
  let mx := { mi with alpha := α }
  let mk := { mi with alpha := β }
  let xh := xa.headBeta.consumeMData
  let bindArgs := base ++ [(`α, α), (`β, β), (`x, xa), (`k, k)]
  if isStore xh then
    -- after the store the grant is not needed
    let hx ← storeProof sc l p mx xh
    let hk ← withLocalDecl kn .default kt fun v => do
      mkLambdaFVars #[v] (← keepsWalk (fuel := fuel) sc mk (kb.instantiate1 v))
    return ← sApp ``Store.gkeeps_bind_keeps (bindArgs ++ [(`hx, hx), (`hk, hk)])
  if xh.isAppOfArity ``Pure.pure 4 then
    let (e, rhs) ← pureBind x (xh.getArg! 3) k
    let pf ← gkeepsWalk (fuel := fuel) sc l p mi rhs
    let motive ← withLocalDecl `z .default (← inferType x) fun z =>
      mkLambdaFVars #[z] (gkeepsType mi sc.P l p z)
    return ← mkEqMPR (← mkCongrArg motive e) pf
  -- a marker or a port read: it leaves the processor alone when it succeeds
  let stays : Option Name :=
    if xh.isAppOfArity ``X86.Helpers.Unimplemented_Feature 5 then
      some (``X86.Helpers.Unimplemented_Feature.Binding.call ++ `_stays)
    else if xh.isAppOfArity ``X86.Helpers.IO_Read 4 then
      some (``X86.Helpers.IO_Read.Binding.call ++ `_stays)
    else none
  let some hn := stays |
    throwError "store site: between a write translation and its store:{indentExpr xa}"
  let hs := mkAppN (← findHookHyp sc.ctx hn) (xh.getAppArgs.extract 2 xh.getAppNumArgs)
  let hx ← leafKeeps sc mx xa
  let hk ← withLocalDecl kn .default kt fun v => do
    mkLambdaFVars #[v] (← gkeepsWalk (fuel := fuel) sc l p mk (kb.instantiate1 v))
  sApp ``Store.gkeeps_stays_bind (bindArgs ++ [(`hx, hx), (`hs, hs), (`hk, hk)])
termination_by structural fuel

end

/-- The store frame of the store site `c`: `∀ params P hooks, XFrame.SRel P.I none ⟨_, _, true⟩ (c params)`. -/
def proveSite (c : Name) : MetaM LemInfo := do
  unless ← storeMode do throwError "#gmstore_site: not in store mode (#gmpair_store)"
  let some (.defnInfo d) := (← getEnv).find? c | throwError "not a definition {c}"
  let lvls := d.levelParams.map mkLevelParam
  forallTelescope d.type fun params res => do
    let some mi ← monadInfo? res | throwError "not a computation {c}"
    if mi.isPartial then throwError "store site: {c} is partial"
    withE mi.sig fun E => do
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
        let sc : SCtx := { ctx := { E, hooks, owner := c }, P := E.appArg! }
        let x := mkAppN (mkConst c lvls) params
        let keeps ← keepsWalk sc mi (d.value.beta params)
        let keeps ← mkExpectedTypeHint keeps (keepsType mi E x)
        let pf ← sApp ``Store.srel_of_keeps
          [(`σ, mi.sig), (`ε, mi.eps), (`α, mi.alpha), (`I, E), (`x, x), (`h, keeps)]
        let t : FL := ⟨false, false, true⟩
        let concl := relType mi E FL.none t x
        let stmt ← mkForallFVars (params ++ (← eArgs E) ++ hyps) concl
        let pf ← instantiateMVars (← mkLambdaFVars (params ++ (← eArgs E) ++ hyps) pf)
        let name ← famName c
        addDecl <| .thmDecl { name, levelParams := d.levelParams, type := stmt, value := pf }
        let info : LemInfo := ⟨name, FL.none, t, params.size, layout⟩
        lemmaCache.modify (·.insert name info)
        return info

/-- `#gmstore_site c ...`: prove the store frames of the store sites `c ...` (in store mode). -/
syntax (name := gmstoreSiteCmd) "#gmstore_site " ident+ : command

@[command_elab gmstoreSiteCmd]
def elabGmstoreSite : CommandElab := fun stx => do
  let ids := stx[1].getArgs
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    for id in ids do
      let c ← realizeGlobalConstNoOverloadWithInfo id
      try
        discard <| proveSite c
      catch e =>
        logError m!"{c}: {e.toMessageData}"

end ProvableZdr.Gate.Proof.Sub.GenModel.Walk
