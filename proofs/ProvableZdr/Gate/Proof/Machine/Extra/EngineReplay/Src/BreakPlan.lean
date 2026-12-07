import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.TraceProofs.MmapReply

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.BreakPlan
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory

abbrev dataRefusal := privconst% LinuxUser.Syscalls.Memory.Brk LinuxUser.Syscalls.Memory.Brk.dataRefusal
inductive Action where
  | keep
  | splitRange
  | move

def Action.value (op : Action) (sp : AddressSpace) (args : Brk.Arguments) : BitVec 64 :=
  match op with
  | .keep | .splitRange => BitVec.ofNat 64 sp.programBreak.current
  | .move => args.address

def Action.kernel (op : Action) (k : KernelData) (space : AddressSpaceId) (sp : AddressSpace)
    (args : Brk.Arguments) : KernelData :=
  let before := BackingStore.pageCount sp.programBreak.current
  let after := BackingStore.pageCount args.address.toNat
  match op with
  | .keep => k
  | .splitRange => k.modifySpace space (·.splitRange after (before - after))
  | .move =>
    let mapped := if after < before then k.unmapPages space after (before - after)
      else if after > before then k.mapFreshPages space before (after - before) ⟨true,true,false⟩ else k
    mapped.modifySpace space fun x => {x with programBreak := {sp.programBreak with current := args.address.toNat}}

inductive Response where
  | immediate (op : Action)
  | choice (unresolved : Bool)

/-- Refusals precede packet parsing. A surviving cross-page change, or an
unresolved data limit, requires a single answer. `floor` is the kernel's `capMmapFloor`: growth
from below it is refused (`check_brk_limits`, lean-x86). -/
def classify (sp : AddressSpace) (limits : ResourceLimits) (guard : Recorded Nat) (floor : Nat)
    (args : Brk.Arguments) : Except Stop Response := do
  let address := args.address.toNat
  let refusal := dataRefusal sp limits address
  let before := BackingStore.pageCount sp.programBreak.current
  let after := BackingStore.pageCount address
  let pageSize := BackingStore.pageSize
  if refusal == some true then return .immediate .keep
  if after > before then
    if before * pageSize < floor then return .immediate .keep
    if !decide (sp.Unmapped before (after - before + 1)) then return .immediate .keep
    if (sp.regions.getEntryGT? after).any (fun (first,next) =>
        next.growsDown && guard.toOption.any (fun gap => (after + 1) * pageSize + gap > first * pageSize)) then
      return .immediate .keep
    if ((limits.limit RLIMIT_AS).toOption).any (fun limit =>
        sp.userPageCount + (after - before) > limit.soft.toNat / pageSize) then return .immediate .keep
  if after < before && decide (sp.Unmapped after (before - after)) then return .immediate .keep
  if after != before || refusal.isNone then return .choice refusal.isNone
  return .immediate .move

theorem classify_eq {rho a b real stand} (pages : ChildSpace rho a b real stand)
    (limits : ResourceLimits) (guard : Recorded Nat) (floor : Nat) (args : Brk.Arguments) :
    classify a limits guard floor args = classify b limits guard floor args := by
  have refusal : dataRefusal a limits args.address.toNat = dataRefusal b limits args.address.toNat := by
    unfold dataRefusal
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Memory.Brk `LinuxUser.Syscalls.Memory.Brk.dataRefusal))))
    rw [pages.programBreak,pages.imageDataBytes]
  have freeEq (first count) : decide (a.Unmapped first count) = decide (b.Unmapped first count) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,AddressSpace.Unmapped,pages.regions]
    exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩
  simp only [classify,refusal,pages.programBreak,freeEq,pages.regions,pages.userPageCount]

def Response.read (r : Response) (old newPage : Nat) (answers : List Answer) :
    Except Stop (Action × List Answer) :=
  match r with
  | .immediate op => .ok (op,answers)
  | .choice unresolved =>
    match answers with
    | [] => .error (.input .missing)
    | .ok :: rest => .ok (.move,rest)
    | .error err :: rest =>
      if err = Errno.ENOSPC ∧ unresolved = true then .ok (.keep,rest)
      else if err = Errno.ENOMEM ∧ (newPage != old) = true then
        .ok (if newPage < old then .splitRange else .keep,rest)
      else .error (.input .invalid)
    | _ => .error (.input .invalid)

def shrinkProtected (k : KernelData) (space : AddressSpaceId) (sp : AddressSpace) (args : Brk.Arguments) : Bool :=
  let before := BackingStore.pageCount sp.programBreak.current
  let after := BackingStore.pageCount args.address.toNat
  after < before && k.driverProtects space (after * BackingStore.pageSize) ((before - after) * BackingStore.pageSize)

def Action.finish (op : Action) (space : AddressSpaceId) (sp : AddressSpace) (args : Brk.Arguments)
    (c : Context) : Except Stop (BitVec 64 × Context) :=
  if (op matches .move) && shrinkProtected c.kernel space sp args then
    .error (.gap "brk shrink over a KVM APIC-access page")
  else .ok (op.value sp args,{c with kernel := op.kernel c.kernel space sp args})

private theorem bind_run {α β : Type} {op : SysM α} {next : α → SysM β} {ctx last : Context} {v : α}
    (ran : op.run ctx = .ok (v,last)) : (op >>= next).run ctx = (next v).run last := by
  rw [StateT.run_bind,ran]; rfl

/-- Apply the selected page operation and publish the new break. -/
private def move (original : KernelData) (space : AddressSpaceId) (sp : AddressSpace) (args : Brk.Arguments) : SysM (BitVec 64) := do
  let before := BackingStore.pageCount sp.programBreak.current
  let after := BackingStore.pageCount args.address.toNat
  if after < before then
    if original.driverProtects space (after * BackingStore.pageSize) ((before - after) * BackingStore.pageSize) then
      throw (.gap "brk shrink over a KVM APIC-access page")
    modifyKernel fun k => k.unmapPages space after (before - after)
  else if after > before then
    modifyKernel fun k => k.mapFreshPages space before (after - before) ⟨true,true,false⟩
  modifyKernel fun k => k.modifySpace space fun x => {x with programBreak := {sp.programBreak with current := args.address.toNat}}
  return args.address

private theorem move_run (space : AddressSpaceId) (sp : AddressSpace) (args : Brk.Arguments) (c : Context) :
    (move c.kernel space sp args).run c = Action.move.finish space sp args c := by
  by_cases shrink : BackingStore.pageCount args.address.toNat < BackingStore.pageCount sp.programBreak.current
  · cases apic : c.kernel.driverProtects space (BackingStore.pageCount args.address.toNat * BackingStore.pageSize)
        ((BackingStore.pageCount sp.programBreak.current - BackingStore.pageCount args.address.toNat) * BackingStore.pageSize) <;>
      simp only [move,Action.finish,Action.kernel,Action.value,shrinkProtected,shrink,decide_true,Bool.true_and,
        apic,Bool.false_eq_true,↓reduceIte,StateT.run_bind] <;> rfl
  · by_cases grow : BackingStore.pageCount args.address.toNat > BackingStore.pageCount sp.programBreak.current <;>
      simp only [move,Action.finish,Action.kernel,Action.value,shrinkProtected,shrink,decide_false,Bool.false_and,
        Bool.and_false,Bool.false_eq_true,↓reduceIte,grow] <;> rfl

private theorem bind_run_error {α β : Type} {op : SysM α} {next : α → SysM β} {ctx : Context} {e : Stop}
    (ran : op.run ctx = .error e) : (op >>= next).run ctx = .error e := by
  rw [StateT.run_bind,ran]; rfl

/-- The answered tail of `Brk.execute`: `Choice.read`, then the move or the refusal. -/
private def answer (original : KernelData) (space : AddressSpaceId) (sp : AddressSpace)
    (args : Brk.Arguments) (unresolved : Bool) : SysM (BitVec 64) := do
  let before := BackingStore.pageCount sp.programBreak.current
  let after := BackingStore.pageCount args.address.toNat
  let unchanged := BitVec.ofNat 64 sp.programBreak.current
  match ← Brk.Choice.read unresolved (after != before) with
  | .admitted => pure ()
  | .dataLimit _ => return unchanged
  | .outOfMemory _ =>
    if after < before then modifyKernel fun k => k.modifySpace space (·.splitRange after (before - after))
    return unchanged
  move original space sp args

def Response.run (r : Response) (space : AddressSpaceId) (sp : AddressSpace) (args : Brk.Arguments)
    (c : Context) : Except Stop (BitVec 64 × Context) := do
  let (action,rest) ← r.read (BackingStore.pageCount sp.programBreak.current) (BackingStore.pageCount args.address.toNat) c.answers
  action.finish space sp args {c with answers := rest}

private theorem answer_run (space : AddressSpaceId) (sp : AddressSpace) (args : Brk.Arguments)
    (unresolved : Bool) (c : Context) :
    (answer c.kernel space sp args unresolved).run c = (Response.choice unresolved).run space sp args c := by
  unfold answer Brk.Choice.read
  dsimp only
  cases packet : c.answers with
  | nil =>
    have read : readAnswer.run c = .error (.input .missing) := by
      simp [readAnswer,StateT.run_bind,packet]; rfl
    rw [bind_assoc,bind_run_error read]
    simp only [Response.run,Response.read,packet]; rfl
  | cons a rest =>
    have read : readAnswer.run c = .ok (a,{c with answers := rest}) := by
      simp [readAnswer,StateT.run_bind,packet]; rfl
    rw [bind_assoc,bind_run read]
    cases a <;> try (simp only [Response.run,Response.read,packet]; rfl)
    case ok =>
      have rhs : (Response.choice unresolved).run space sp args c =
          Action.move.finish space sp args {c with answers := rest} := by
        simp only [Response.run,Response.read,packet]; rfl
      rw [rhs]
      exact move_run space sp args {c with answers := rest}
    case error err =>
      simp only [Response.run,Response.read,packet]
      repeat' first | rfl | contradiction | split

private theorem branch {c : Context} {test : Prop} [Decidable test] {l r : SysM (BitVec 64)}
    {p q : Except Stop Response} {finish : Response → Except Stop (BitVec 64 × Context)}
    (left : l.run c = p >>= finish) (right : r.run c = q >>= finish) :
    (if test then l else r).run c = (if test then p else q) >>= finish := by
  by_cases h : test
  · simp only [ite_eq_left h]; exact left
  · simp only [ite_eq_right h]; exact right

/-- The packet parser is reached only after every refusal guard has been checked. -/
theorem run {t sp p} (args : Brk.Arguments) (c : Context) (task : c.kernel.currentTask? = some t)
    (vm : c.kernel.currentSpace? = some sp) (proc : c.kernel.currentProcess? = some p) :
    (Brk.execute args).run c =
      if args.address.toNat == sp.programBreak.current || args.address.toNat < sp.programBreak.start ||
          args.address.toNat > Range.taskSize then
        (Response.immediate .keep).run t.space sp args c
      else
        (classify sp p.limits c.kernel.stackGuardGap c.kernel.capMmapFloor args >>=
          fun r => r.run t.space sp args c) := by
  have getT : getCurrentTask.run c = .ok (t,c) := by simp [getCurrentTask,StateT.run_bind,task]; rfl
  have getS : getAddressSpace.run c = .ok (sp,c) := by simp [getAddressSpace,StateT.run_bind,vm]; rfl
  have getP : getProcess.run c = .ok (p,c) := by simp [getProcess,StateT.run_bind,proc]; rfl
  have state : (get : SysM Context).run c = .ok (c,c) := rfl
  unfold Brk.execute
  rw [bind_run getT,bind_run getS,bind_run state]
  dsimp only
  by_cases early : (args.address.toNat == sp.programBreak.current || args.address.toNat < sp.programBreak.start ||
      args.address.toNat > Range.taskSize) = true
  · rw [ite_eq_left early,ite_eq_left early]; rfl
  · rw [ite_eq_right early,ite_eq_right early,bind_run getP]
    dsimp only [classify]
    let before := BackingStore.pageCount sp.programBreak.current
    let after := BackingStore.pageCount args.address.toNat
    let refusal := dataRefusal sp p.limits args.address.toNat
    have tail :
        (if after < before && decide (sp.Unmapped after (before - after)) then
          pure (BitVec.ofNat 64 sp.programBreak.current)
        else if after != before || refusal.isNone then answer c.kernel t.space sp args refusal.isNone
        else move c.kernel t.space sp args : SysM (BitVec 64)).run c =
        ((if after < before && decide (sp.Unmapped after (before - after)) then
          pure (.immediate .keep)
        else if after != before || refusal.isNone then pure (.choice refusal.isNone)
        else pure (.immediate .move) : Except Stop Response) >>= fun r => r.run t.space sp args c) := by
      split <;> first | rfl | (split <;> first | exact answer_run .. | exact move_run ..)
    apply branch
    · rfl
    apply branch
    · apply branch
      · rfl
      apply branch
      · rfl
      apply branch
      · rfl
      apply branch
      · rfl
      refine Eq.trans ?_ tail
      -- `Brk.execute`'s inline answer is `answer`, alternative by alternative.
      congr 1; congr 1; congr 1
      unfold answer; dsimp only; congr 1; funext x; cases x <;> rfl
    · refine Eq.trans ?_ tail
      -- `Brk.execute`'s inline answer is `answer`, alternative by alternative.
      congr 1; congr 1; congr 1
      unfold answer; dsimp only; congr 1; funext x; cases x <;> rfl

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.BreakPlan
