import ProvableZdr.Gate.LinuxLemmas.Mmap
import ProvableZdr.Gate.Proof.EngineProjection.ReturnPacket
import ProvableZdr.Gate.TraceProofs.MmapReply
import ProvableZdr.Gate.LinuxLemmas.SyscallStops

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory Extra.EngineReplay LinuxUserProofs.VM

private theorem soloMapApic {loaded solo tid ports past}
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (call : KernelData.PendingSyscall solo.external tid) (pending : solo.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = Mmap.number) :
    let args := Mmap.Arguments.decode (Engine.syscallArguments call.entry.context)
    (args.replaces && solo.external.drivers.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId solo.external)
      args.addressHint.toNat (Range.byteLength args.length)) = false := by
  intro args
  obtain ⟨sel,row,_⟩ := pendingSyscall_lookup call
  have curr : solo.external.currentTask? = some call.task := by simp [KernelData.currentTask?,sel,row]
  cases hit : args.replaces && solo.external.drivers.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId solo.external)
      args.addressHint.toNat (Range.byteLength args.length) with
  | false => rfl
  | true =>
    have overlap : (args.replaces && solo.external.driverProtects call.task.space args.addressHint.toNat
        (Range.byteLength args.length)) = true := by simpa [KernelData.driverProtects,LinuxUserProofs.Memory.spaceId,curr] using hit
    let err := Stop.gap "mmap replacement of a KVM APIC-access page"
    have raw : Syscalls.execute solo.external Mmap.number (Engine.syscallArguments call.entry.context) [] profileCpu = .error err := by
      apply runOutcome_release_error _ _ (Outcome.returns <$> Mmap.execute args)
      simp only [Functor.map,StateT.map,StateT.run,Mmap.execute,getCurrentTask,bind,StateT.bind,get,getThe,
        MonadStateOf.get,StateT.get,pure,StateT.pure,Except.pure,Except.bind,curr,overlap,↓reduceIte]
      rfl
    rw [← number] at raw
    obtain ⟨_,eq⟩ := soloInputError safe hist live call pending raw
    contradiction

/-- With either anonymous flag combination the joint packet rejects or returns
the value of a concrete standalone mmap choice. Prefix safety excludes restart
codes even for a fixed address whose high bits encode an errno. On lean-x86 the
address checks read `capMmapFloor`, whose joint and standalone values agree (`floor`, from
`matchedCapFloor`). -/
theorem anonMapSafe {h s w run loaded solo past answers}
    (inv : Invariant installed h s w) (image : EngineAt s run.tid)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (call : KernelData.PendingSyscall s.external run.tid) (other : KernelData.PendingSyscall solo.external run.tid)
    (pending : s.external.pendingSyscall? run.tid = some call) (soloAt : solo.external.pendingSyscall? run.tid = some other)
    (entry : other.entry = call.entry) (number : Engine.syscallNumber call.entry.context = Mmap.number)
    (supported : Mmap.supported (Mmap.Arguments.decode (Engine.syscallArguments call.entry.context)) = true)
    (floor : s.external.capMmapFloor = solo.external.capMmapFloor) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  let args := Mmap.Arguments.decode raw
  have src := inv.sourceFacts
  have site := pendingSite inv image call
  have vm := pendingSpace image call
  have apic := (privconst% ProvableZdr.Gate.TraceProofs.MmapReply ProvableZdr.Gate.FrameProofs.map_apic) site.kvm args
  have dispatch := (privconst% ProvableZdr.Gate.TraceProofs.MmapReply ProvableZdr.Gate.FrameProofs.map_dispatch) site raw supported answers
  rw [pendingResult inv call pending,number]
  change Quiet.SafeResult (match Syscalls.execute s.external Mmap.number raw answers profileCpu with
    | .error err => .ofStop (.syscall Mmap.number.toNat) err
    | .ok r => Engine.completeSyscall P s run.tid r)
  rw [dispatch]
  generalize ran : Syscalls.run s.external answers (Mmap.execute args) profileCpu = result
  cases result with
  | error err =>
    cases err with
    | input => trivial
    | environment => rfl
    | unsupported => exact (ProvableZdr.Gate.LinuxLemmas.SyscallStops.mmap_run_not_unsupported _ _ _ supported apic ran).elim
    | gap why => exact (ProvableZdr.Gate.LinuxLemmas.SyscallStops.mmap_run_not_gap _ _ _ supported apic why ran).elim
    | invariant why => exact (ProvableZdr.Gate.LinuxLemmas.SyscallStops.mmap_run_not_invariant _ _ _ supported apic vm why ran).elim
  | ok r =>
    obtain ⟨choice,packet⟩ := LinuxUserProofs.Syscalls.mmap_run_success _ _ _ supported apic r ran
    have exactRun := LinuxUserProofs.Syscalls.mmap_run_answers (cpu := profileCpu) _ args choice supported apic vm
    rw [packet] at ran
    cases Except.ok.inj (ran.symm.trans exactRun)
    obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
    have mode := source.context call.task row (.inr (.inr ⟨_,phase⟩))
    obtain ⟨_,rel,_⟩ := ChildMode.syscall_rel (saved := call.entry) mode (by simp [row,phase])
    obtain ⟨a,b,rho,left,right,pages⟩ := rel.ext.pages
    obtain rfl := Option.some.inj (left.symm.trans vm)
    have eqS : LinuxUserProofs.Memory.space solo.external = b := by simp [LinuxUserProofs.Memory.space,right]
    subst b
    obtain ⟨sel,found,_⟩ := pendingSyscall_lookup other
    have curr : solo.external.currentTask? = some other.task := by simp [KernelData.currentTask?,sel,found]
    have rowSpace {k : KernelData} {t id sp} (cur : k.current = some id) (task : k.task? id = some t)
        (vm : k.currentSpace? = some sp) : k.space? t.space = some sp := by
      simpa only [KernelData.currentSpace?,KernelData.currentTask?,cur,Option.bind_some,task] using vm
    have facts := rel.ext.extra.repair
    have alloc := facts.selected _ _ _ _ row found (rowSpace site.current row vm) (rowSpace sel found right)
    have low := ProvableZdr.Gate.LinuxLemmas.placementFloor_congr facts.minimum
    let stand := pages.mmapChoice low choice
    let effect := Mmap.effect solo.external (LinuxUserProofs.Memory.spaceId solo.external)
      (LinuxUserProofs.Memory.space solo.external) args stand
    have compare := (pages.anonymous_mmap (LinuxUserProofs.Execution.selected_space _ vm)
      (LinuxUserProofs.Execution.selected_space _ right) alloc.2.1 alloc.2.2.1 low floor choice).1
    have standApic := soloMapApic safe hist live other soloAt (entry ▸ number)
    rw [entry] at standApic
    have tables := (privconst% ProvableZdr.Gate.TraceProofs.MmapReply ProvableZdr.Gate.FrameProofs.map_tables) solo.external stand
    have after : effect.kernel.currentTask? = some other.task := by
      change (Mmap.effect _ _ _ _ stand).kernel.currentTask? = _
      rw [tables]; exact curr
    obtain ⟨soloAnswers,next,done_⟩ := returnPacket (Outcome.returns <$> Mmap.execute args) stand.toAnswers profileCpu after
      (fun rest => by
        rw [StateT.run_map,LinuxUserProofs.Syscalls.mmap_execute_answers _ args stand rest supported standApic right]
        rfl)
    change Syscalls.execute solo.external Mmap.number raw soloAnswers profileCpu = .ok ⟨.returns effect.value,next,[]⟩ at done_
    have soloExec : Syscalls.execute solo.external (Engine.syscallNumber other.entry.context)
        (Engine.syscallArguments other.entry.context) soloAnswers profileCpu = .ok ⟨.returns effect.value,next,[]⟩ := by
      rw [entry,number]; exact done_
    have normal := soloReturningNormal safe hist live other soloAt soloExec rfl
    have ret := (privconst% ProvableZdr.Gate.TraceProofs.MmapReply ProvableZdr.Gate.FrameProofs.map_reply) site
      ((maskedSyscallNumber call.entry).trans number) rfl supported choice packet vm (Quiet.areasKept_of_source src.machine.childCalls.rseq _)
    obtain ⟨ref,atRef,task,_⟩ := pendingSyscall?_of ret.current ret.found ret.pending
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe) src.machine.childCalls.rseq
    exact ⟨(congrArg Errno.restartCode? compare).trans normal,ref,atRef,(congrArg Task.signalPending task).trans ret.quiet,
      (congrArg Task.rseqNotify task).trans ret.refresh⟩

/-- After the anonymous forms, the only call shape is the read-only whole
checkpoint mapping at offset zero on fd 3. -/
theorem remainingMmap {h s tid} (src : SourceFacts h s) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = Mmap.number)
    (nonanon : Mmap.supported (Mmap.Arguments.decode (Engine.syscallArguments call.entry.context)) ≠ true) :
    let a := Engine.syscallArguments call.entry.context
    a.arg1 = 0 ∧ a.arg2 = BitVec.ofNat 64 Llama2c.ckptLen ∧ a.arg3 = Llama2c.PROT_READ ∧
      a.arg4 = Llama2c.MAP_PRIVATE ∧ a.arg5 = 3 ∧ a.arg6 = 0 := by
  intro a
  have valid := (src.machine.childCalls.engine.pending tid image.1 call image.2).1.args
  rw [number] at valid
  change Llama2c.mmapOk a = true at valid
  simp only [Llama2c.mmapOk,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at valid
  rcases valid with ⟨⟨⟨⟨⟨addr,len⟩,prot⟩,flags⟩,fd⟩,off⟩ | ⟨⟨⟨_,flags⟩,_⟩,_⟩
  · exact ⟨addr,len,prot,flags,fd,off⟩
  · exact (nonanon (runq_anonymous_mmap_supported a flags)).elim

end ProvableZdr.Gate.Proof.EngineProjectionCases
