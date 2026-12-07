import ProvableZdr.Gate.Proof.EngineProjection.ReturnPacket

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory Extra.EngineReplay LinuxUserProofs.VM

/-- The initial brk guards consult only the address and the saved heap endpoints. -/
def breakUnchanged (space : AddressSpace) (raw : RawArguments) : Bool :=
  raw.arg1.toNat == space.programBreak.current || raw.arg1.toNat < space.programBreak.start ||
    raw.arg1.toNat > Range.taskSize

private theorem breakQueryBody {k t sp raw} (task : k.currentTask? = some t) (vm : k.currentSpace? = some sp)
    (query : breakUnchanged sp raw = true) (rest : List Answer) :
    (Outcome.returns <$> Brk.execute (Brk.Arguments.decode raw)).run ⟨k,rest,[],none,profileCpu⟩ =
      .ok (.returns (BitVec.ofNat 64 sp.programBreak.current),⟨k,rest,[],none,profileCpu⟩) := by
  let ctx : Context := ⟨k,rest,[],none,profileCpu⟩
  let args := Brk.Arguments.decode raw
  have current : getCurrentTask.run ctx = pure (t,ctx) := by simp [ctx,getCurrentTask,StateT.run_bind,task]
  have space : getAddressSpace.run ctx = pure (sp,ctx) := by simp [ctx,getAddressSpace,StateT.run_bind,vm]
  change (Outcome.returns <$> Brk.execute args).run ctx = _
  change (args.address.toNat == sp.programBreak.current || args.address.toNat < sp.programBreak.start ||
    args.address.toNat > Range.taskSize) = true at query
  simp (config := {maxSteps := 200000}) only [Brk.execute,StateT.run_map,StateT.run_bind,StateT.run_get,current,space,pure_bind,query,ite_true]
  rfl

/-- The joint and solo guards read the same heap. Prefix safety proves that
even the unchanged break returned by this particular caller is an ordinary result. -/
theorem breakQuerySafe {h s w run past solo loaded answers}
    (inv : Invariant installed h s w) (image : EngineAt s run.tid)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (call : KernelData.PendingSyscall s.external run.tid) (other : KernelData.PendingSyscall solo.external run.tid)
    (pending : s.external.pendingSyscall? run.tid = some call) (soloAt : solo.external.pendingSyscall? run.tid = some other)
    (entry : other.entry = call.entry) (number : Engine.syscallNumber call.entry.context = Brk.number)
    (query : breakUnchanged (LinuxUserProofs.Memory.space s.external) (Engine.syscallArguments call.entry.context) = true) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  let sp := LinuxUserProofs.Memory.space s.external
  let body := Outcome.returns <$> Brk.execute (Brk.Arguments.decode raw)
  obtain ⟨sel,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨otherSel,otherRow,_⟩ := pendingSyscall_lookup other
  have jointTask : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,sel,row]
  have soloTask : solo.external.currentTask? = some other.task := by simp [KernelData.currentTask?,otherSel,otherRow]
  have vm := pendingSpace image call
  have mode := source.context call.task row (.inr (.inr ⟨_,phase⟩))
  obtain ⟨_,rel,_⟩ := ChildMode.syscall_rel (saved := call.entry) mode (by simp [row,phase])
  obtain ⟨a,b,_,left,right,pages⟩ := rel.ext.pages
  obtain rfl := Option.some.inj (left.symm.trans vm)
  have mirror : breakUnchanged b raw = true := by
    simpa only [breakUnchanged,← pages.programBreak] using query
  obtain ⟨packet,next,soloRun⟩ := returnPacket body [] profileCpu soloTask
    (fun rest => breakQueryBody soloTask right mirror rest)
  have soloExec : Syscalls.execute solo.external (Engine.syscallNumber other.entry.context)
      (Engine.syscallArguments other.entry.context) packet profileCpu =
      .ok ⟨.returns (BitVec.ofNat 64 b.programBreak.current),next,[]⟩ := by
    rw [entry,number]; exact soloRun
  have normal := soloReturningNormal safe hist live other soloAt soloExec rfl
  rw [← pages.programBreak] at normal
  have site := pendingSite inv image call
  have ran : Syscalls.execute s.external Brk.number raw answers profileCpu =
      if answers = [] then .ok ⟨.returns (BitVec.ofNat 64 sp.programBreak.current),s.external,[]⟩
      else .error (.input .extra) :=
    runOutcome_release_rest _ _ answers answers _ _ (breakQueryBody jointTask vm query answers)
      site.kvm.allKvmReferenced (Option.isSome_of_eq_some jointTask)
  rw [pendingResult inv call pending,number]
  change Quiet.SafeResult (match Syscalls.execute s.external Brk.number raw answers profileCpu with
    | .error err => .ofStop (.syscall Brk.number.toNat) err
    | .ok r => Engine.completeSyscall P s run.tid r)
  by_cases empty : answers = []
  · rw [ran,ite_eq_left empty]
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe)
      inv.sourceFacts.machine.childCalls.rseq
    exact ⟨normal,call,pending,site.quiet,site.refresh⟩
  · rw [ran,ite_eq_right empty]; trivial

end ProvableZdr.Gate.Proof.EngineProjectionCases
