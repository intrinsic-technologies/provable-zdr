import ProvableZdr.Llama2c.Parts.Checkpoint.MmapObligations.Mapping
import ProvableZdr.Llama2c.Parts.Checkpoint.MmapObligations.Walk
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCallTrace

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ReaderMmap

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.CallLegs Composition.Concrete Img Musl.Stdio Musl.Stdio.Interior
open Basic ReadCheckpoint.Mmap Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open CheckpointWalkStep CheckpointOffsetFacts CheckpointSeekReply CheckpointCallTrace
open Mallocng.ScratchDepth.Interior

private theorem changedFacts {l : Launch} {s : KernelState} {out : KernelData}
    (before : Facts l s) (cur : s.external.current = some l.tid)
    (source : ∃ t sp, s.external.task? l.tid = some t ∧ s.external.space? t.space = some sp)
    (same : {out with spaces := s.external.spaces} = s.external)
    (sel : ∃ sp, out.currentSpace? = some sp)
    (update : Calls.AllocatorReplies.Update l.ports.model s.external out)
    (apart : Space.FilesApart out) (low : LaunchState.LowPages (Memory.space out)) :
    Facts l {s with external := out} := by
  have eqn : out = {s.external with spaces := out.spaces} :=
    congrArg (fun k : KernelData => {k with spaces := out.spaces}) same
  generalize out.spaces = spaces at eqn
  subst out
  obtain ⟨safe,pipe,k⟩ := before
  obtain ⟨task,proc,alone,exit,signals⟩ := k.staged
  obtain ⟨sp,selected⟩ := sel
  have ordered := update.ordered
  simp only [Memory.space,selected,Option.getD_some] at ordered
  refine ⟨⟨safe.completions,safe.files,safe.opened,
    update.toMemoryReply.mappedOnly safe.mapped cur cur source,safe.ttys,safe.bounded⟩,
    ⟨pipe.stdin,pipe.stdout,pipe.stderr,pipe.identities,pipe.source,pipe.closed,pipe.sink,pipe.reader⟩,
    ⟨⟨⟨k.noKvm.files,k.noKvm.vms⟩,k.noHandler,⟨sp,selected,ordered⟩,
      k.process,update.allocated.files,update.allocated.mapped,apart⟩,k.armedBound,k.timers,
      k.taskProcess,k.dataLimit,k.nofileLimit,k.fsContext,k.fileSystem,k.idsMapped,
      k.socketAbsent,⟨task,proc,⟨alone.found,alone.group,alone.alone,alone.robust,
      alone.outsideInit,alone.children,alone.modeled,alone.external,alone.notifying,
      alone.zombies.of_processes rfl⟩,exit,signals⟩,low,k.quiet⟩⟩

theorem sourceFile {l : Launch} {ds0 H0 ds s v} {a : MmapFile.Activation}
    (frame : ReaderFrame l ds0 H0 .reopened ds s) (pre : mmapSpec.pre a v s.external) :
    a.src.file.file = l.ports.model := by
  obtain ⟨_,_,_,_,_,fd,_⟩ := frame.files
  change DescriptorIs s.external 3 (.file l.ports.model) at fd
  rw [pre.1.2] at fd
  obtain ⟨tab,ent,opened,sel,slot,found,target⟩ := fd
  cases Option.some.inj (sel.symm.trans a.src.selected)
  have h := a.src.file.descriptorPresent
  rw [a.src.fd] at h
  cases Option.some.inj (slot.symm.trans h)
  cases Option.some.inj (found.symm.trans a.src.file.openFilePresent)
  exact OpenTarget.file.inj (a.src.file.targetIsFile.symm.trans target)

structure Reply (a : MmapFile.Activation) (s : KernelState) (answers : List Syscalls.Answer) : Prop where
  packet : ∃ value k', Musl.CallReplied s (.reply answers) Mmap.number (Musl.Mman.MmapRaw a.caller.args) value k' ∧
    MmapFile.FileOutcome s.external a.src.file.file value k'
  space : Memory.space s.external = Memory.space a.caller.mem

/-- Recover the physical syscall and its pre-mapping space from the singleton reply log. -/
theorem replyOfRank {l : Launch} {a : MmapFile.Activation} {outer k acc y z answers}
    (rank : ScopedRank l mmapSpec a outer k acc y)
    (go : (linuxUserVM image instrs.knows).step y (.reply answers) = .next z []) :
    Reply a y.machine answers := by
  obtain ⟨_,_,⟨_,post,_⟩,mem⟩ := rankReplyPost (S := mmapSpec) (fun _ _ h => h) rank go
  obtain ⟨_,s,d,value,k',_,log,before,call,effect,_⟩ := post
  rw [log] at mem
  cases List.mem_singleton.mp mem
  exact ⟨⟨value,k',call,effect⟩,before.space (fun _ => rfl)⟩

/-- Apply the choice to the pending store, then restore the syscall task to user mode. -/
theorem replyFacts {l : Launch} {a : MmapFile.Activation} {v m} {x z : State image}
    {f site cont stack regs answers}
    (pre : mmapSpec.pre a v m) (file : a.src.file.file = l.ports.model)
    (pend : PendingCall x l.tid f site cont stack regs)
    (facts : Facts l x.machine)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (r : Reply a x.machine answers) : Facts l z.machine := by
  obtain ⟨⟨value,k',⟨raw,_,made,ans,eqn,exec⟩,effect⟩,view⟩ := r
  cases eqn
  obtain ⟨task,sp,now,chosen,d,ch,which,rfl,rfl⟩ := effect
  have place : x.machine.external.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?,now,Option.bind_some] using chosen
  have atTask : x.machine.external.task? l.tid = some task := by
    simpa only [KernelData.currentTask?,pend.current,Option.bind_some] using now
  have old : Memory.space x.machine.external = sp := by simp only [Memory.space,chosen,Option.getD_some]
  have physical := Calls.AllocatorReplies.PhysicalFacts.entry facts.1 facts.2.1 facts.2.2.toKernelStore pend.current
  have name := which.trans file
  obtain ⟨up,apart,low,sp',next⟩ := chosenUpdate d now place
    (fun x mp pg hm hp => which ▸ pre.2.fresh x mp pg (view.symm ▸ old.symm ▸ hm) hp)
    ch (name ▸ physical.space) physical.apart facts.2.2.low
  obtain ⟨task',e,found,phase,_⟩ := pend.entry
  obtain ⟨nr,args⟩ := madeCallAtPending pend found phase made
  have fields := chosen_fields d task.space ch
  obtain ⟨hz,ph,_⟩ := replyState pend facts.2.2.quiet.current go found phase
    (by rw [nr,args]; exact exec) fields.2.2.2.1 fields.2.2.1
  have ctask := (chosen_currentTask d task.space ch).trans now
  have kept := changedFacts facts pend.current ⟨task,sp,atTask,place⟩ (chosen_keep d task.space ch)
    ⟨sp',by simp only [KernelData.currentSpace?,ctask,Option.bind_some,next]⟩ (name ▸ up) apart low
  exact factsAfterReturn kept (fields.2.2.2.1.trans pend.current) ph
    ⟨{task' with phase := .user},by rw [hz,task?_setTask,ite_eq_left rfl],rfl⟩

theorem replyObserved {l : Launch} {a : MmapFile.Activation} {v m} (pre : mmapSpec.pre a v m) {x : State image} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Values Value Reg.count} {answers : List Syscalls.Answer}
    (pend : PendingCall x l.tid f site cont stack regs) (quiet : CurrentQuiet x.machine.external)
    (r : Reply a x.machine answers) : Observed l x.machine (.reply answers) := by
  obtain ⟨_, _, ⟨args, decoded, hmade, _⟩, _⟩ := r.packet
  have fields := decoded.trans pre.2.args
  obtain ⟨task, e, found, phase, _⟩ := pend.entry
  obtain ⟨hnr, hargEq⟩ := madeCallAtPending pend found phase hmade
  refine ⟨?_, by simp [Composition.decodeAt]⟩
  intro q hq
  change q ∈ (Option.map (fun c => (x.machine, c))
    (Ladder.completedSyscall Spec.P x.machine answers)).toList at hq
  cases hcomp : Ladder.completedSyscall Spec.P x.machine answers with
  | none => rw [hcomp] at hq; simp at hq
  | some call =>
  rw [hcomp] at hq
  simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hq
  subst hq
  obtain ⟨htid, hnum, hargs⟩ := completedSyscallOf pend quiet found phase hcomp
  have num9 : call.number = 9 := by rw [hnum, hnr]; rfl
  have argsEq : call.arguments = args := hargs.trans hargEq
  refine ⟨htid, ?_, fun h => by rw [num9] at h; cases h⟩
  rw [num9, argsEq]
  change Spec.Llama2c.mmapOk args = true
  have one : args.arg1 = 0 := congrArg Mmap.Arguments.addressHint fields
  have two : args.arg2 = lengthWord := congrArg Mmap.Arguments.length fields
  have three : args.arg3 = 1 := congrArg Mmap.Arguments.protection fields
  have four : args.arg4 = 2 := congrArg Mmap.Arguments.flags fields
  have five : args.arg5 = 3 := congrArg Mmap.Arguments.descriptor fields
  have six : args.arg6 = 0 := congrArg Mmap.Arguments.offset fields
  unfold Spec.Llama2c.mmapOk
  rw [one,two,three,four,five,six]; decide

/-- The checkpoint `mmap` meets the rules: address 0, the checkpoint's length, `PROT_READ`,
    `MAP_PRIVATE`, fd 3, offset 0. -/
theorem replyCalls {a : MmapFile.Activation} {v m} (pre : mmapSpec.pre a v m) {s : KernelState}
    {tid : Tid} {answers : List Syscalls.Answer} (r : Reply a s answers) : PendingCallAllowed s tid := by
  obtain ⟨_, _, ⟨args, decoded, hmade, _⟩, _⟩ := r.packet
  have fields := decoded.trans pre.2.args
  have one : args.arg1 = 0 := congrArg Mmap.Arguments.addressHint fields
  have two : args.arg2 = lengthWord := congrArg Mmap.Arguments.length fields
  have three : args.arg3 = 1 := congrArg Mmap.Arguments.protection fields
  have four : args.arg4 = 2 := congrArg Mmap.Arguments.flags fields
  have five : args.arg5 = 3 := congrArg Mmap.Arguments.descriptor fields
  have six : args.arg6 = 0 := congrArg Mmap.Arguments.offset fields
  refine PendingCallAllowed.of_madeCall hmade fun args' (h : args' = args) => ?_
  rw [h]
  refine CallArgsOk.of_argsOk ?_ (by decide)
  rw [show Mmap.number.toNat = 9 from rfl]
  change Spec.Llama2c.mmapOk args = true
  unfold Spec.Llama2c.mmapOk
  rw [one, two, three, four, five, six]; decide

theorem notPipe {l : Launch} {a : MmapFile.Activation} {x : State image} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Values Value Reg.count} {answers : List Syscalls.Answer}
    (pend : PendingCall x l.tid f site cont stack regs)
    (r : Reply a x.machine answers) (e' : SyscallEntry) :
    ¬ PendingPipe l x.machine e' := by
  obtain ⟨_, _, ⟨_, _, hmade, _⟩, _⟩ := r.packet
  obtain ⟨task, e, found, phase, _⟩ := pend.entry
  obtain ⟨hnr, _⟩ := madeCallAtPending pend found phase hmade
  rintro ⟨_, ⟨t, ht, hph⟩, call⟩
  rw [found] at ht
  cases ht
  rw [phase] at hph
  injection hph with hee
  subst hee
  have num : pipeNumber e = 9 := by unfold pipeNumber; rw [hnr]; rfl
  unfold PipeCall at call
  rw [num] at call
  rcases call with ⟨h | h, _⟩ | h | h <;> exact absurd h (by decide)

end ProvableZdr.Llama2c.Parts.Checkpoint.ReaderMmap
