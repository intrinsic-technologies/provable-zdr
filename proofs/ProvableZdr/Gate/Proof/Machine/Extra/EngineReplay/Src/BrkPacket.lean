import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.BreakPlan

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.BreakPlan
open ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory

local macro "brkBind" : term => `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.BreakPlan
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.BreakPlan.bind_run)

def unchanged (sp : AddressSpace) (args : Brk.Arguments) : Bool :=
  args.address.toNat == sp.programBreak.current || args.address.toNat < sp.programBreak.start ||
    args.address.toNat > Range.taskSize

def decision (sp : AddressSpace) (args : Brk.Arguments) (guard : Recorded Nat) (floor : Nat)
    (limits : Option ResourceLimits) : Except Stop Response :=
  if unchanged sp args then .ok (.immediate .keep)
  else match limits with
    | some l => classify sp l guard floor args
    | none => .error (.invariant "the current task's process is missing")

def packet (sp : AddressSpace) (args : Brk.Arguments) (guard : Recorded Nat) (floor : Nat)
    (limits : Option ResourceLimits) (answers : List Answer) : Except Stop (Action × List Answer) := do
  let response ← decision sp args guard floor limits
  response.read (BackingStore.pageCount sp.programBreak.current) (BackingStore.pageCount args.address.toNat) answers

private theorem executeBody {k t sp} (task : k.currentTask? = some t) (vm : k.currentSpace? = some sp)
    (args : Brk.Arguments) (answers : List Answer) :
    let c : Context := ⟨k,answers,[],none,profileCpu⟩
    (Brk.execute args).run c =
      (decision sp args k.stackGuardGap k.capMmapFloor (k.currentProcess?.map LinuxUser.Process.limits) >>=
        fun r => r.run t.space sp args c) := by
  intro c
  cases proc : k.currentProcess? with
  | some p =>
    rw [run args c task vm proc]
    change (if unchanged sp args then _ else _) = _
    simp only [decision,Option.map_some]
    split <;> rfl
  | none =>
    have gt : getCurrentTask.run c = .ok (t,c) := by simp [c,getCurrentTask,StateT.run_bind,task]; rfl
    have gs : getAddressSpace.run c = .ok (sp,c) := by simp [c,getAddressSpace,StateT.run_bind,vm]; rfl
    have gp : getProcess.run c = .error (.invariant "the current task's process is missing") := by
      simp [c,getProcess,StateT.run_bind,proc]; rfl
    have getK : (get : SysM Context).run c = .ok (c,c) := rfl
    unfold Brk.execute
    rw [brkBind gt,brkBind gs,brkBind getK]
    dsimp only
    change (if unchanged sp args then _ else _ : SysM (BitVec 64)).run c = _
    cases early : unchanged sp args with
    | true => simp only [decision,early,ite_true]; rfl
    | false => simp only [decision,early,Bool.false_eq_true,ite_false,Option.map_none,StateT.run_bind,gp]; rfl

private theorem finishClear {k : KernelData} (no : NoKvm k) (op : Action) (id : AddressSpaceId)
    (sp : AddressSpace) (args : Brk.Arguments) (rest : List Answer) :
    op.finish id sp args ⟨k,rest,[],none,profileCpu⟩ =
      .ok (op.value sp args,⟨op.kernel k id sp args,rest,[],none,profileCpu⟩) := by
  simp [Action.finish,shrinkProtected,KernelData.driverProtects,Kvm.State.apicOverlaps,no.vms]

private theorem actionFrame (op : Action) (k : KernelData) (id : AddressSpaceId) (sp : AddressSpace)
    (args : Brk.Arguments) :
    let u := op.kernel k id sp args
    u.currentTask? = k.currentTask? ∧ (NoKvm k → NoKvm u) := by
  intro u
  cases op with
  | keep | splitRange => exact ⟨rfl,fun h => ⟨h.files,h.vms⟩⟩
  | move =>
    dsimp only [u,Action.kernel]
    split <;> first | exact ⟨rfl,fun h => ⟨h.files,h.vms⟩⟩ | (split <;> exact ⟨rfl,fun h => ⟨h.files,h.vms⟩⟩)

/-- The numbered syscall consumes the selected packet and commits just its heap edit. -/
theorem executePacket {k t sp} (task : k.currentTask? = some t) (vm : k.currentSpace? = some sp)
    (no : NoKvm k) (raw : RawArguments) (answers : List Answer) :
    let args := Brk.Arguments.decode raw
    Syscalls.execute k Brk.number raw answers profileCpu =
      match packet sp args k.stackGuardGap k.capMmapFloor (k.currentProcess?.map LinuxUser.Process.limits) answers with
      | .error err => .error err
      | .ok (op,rest) => if rest = [] then
          .ok ⟨.returns (op.value sp args),op.kernel k t.space sp args,[]⟩ else .error (.input .extra) := by
  intro args
  let body := Outcome.returns <$> Brk.execute args
  have ran := executeBody task vm args answers
  cases chosen : decision sp args k.stackGuardGap k.capMmapFloor (k.currentProcess?.map LinuxUser.Process.limits) with
  | error err =>
    simp only [packet,chosen,bind,Except.bind] at ran ⊢
    exact runOutcome_release_error _ _ body _ (by rw [StateT.run_map,ran]; rfl)
  | ok r =>
    cases parse : r.read (BackingStore.pageCount sp.programBreak.current) (BackingStore.pageCount args.address.toNat)
        answers with
    | error err =>
      simp only [packet,chosen,bind,Except.bind,Response.run,parse] at ran ⊢
      exact runOutcome_release_error _ _ body _ (by rw [StateT.run_map,ran]; rfl)
    | ok result =>
      obtain ⟨op,rest⟩ := result
      simp only [packet,chosen,bind,Except.bind,Response.run,parse] at ran ⊢
      rw [finishClear no op t.space sp args rest] at ran
      have frame := actionFrame op k t.space sp args
      exact runOutcome_release_rest _ _ answers rest body _ (by rw [StateT.run_map,ran]; rfl)
        (frame.2 no).allKvmReferenced (Option.isSome_of_eq_some (frame.1.trans task))

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.BreakPlan
