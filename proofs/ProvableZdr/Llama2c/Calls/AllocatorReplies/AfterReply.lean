import ProvableZdr.Llama2c.Calls.AllocatorReplies.Brk
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Mmap
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Mprotect
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Munmap

namespace ProvableZdr.Llama2c.Calls.AllocatorReplies
open X86Proofs X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open Mallocng.ScratchDepth.Interior

set_option maxHeartbeats 650000

/-- The region ordering needed by the next allocator reply, including the VMA
    split made by a failed munmap. -/
theorem munmapUpdate {k dest : KernelData} {task sp raw answers cpu val ckpt}
    (cur : k.currentTask?=some task) (sel : k.currentSpace?=some sp) (clean : NoKvm k)
    (facts : SpaceFacts ckpt k)
    (ran : Syscalls.execute k Munmap.number raw answers cpu=.ok ⟨.returns val,dest,[]⟩) :
    Update ckpt k dest ∧ (Basic.Space.FilesApart k → Basic.Space.FilesApart dest) := by
  have found : k.space? task.space=some sp := by simpa only [KernelData.currentSpace?,cur,Option.bind_some] using sel
  have src : Memory.space k=sp := by simp [Memory.space,sel]
  obtain ⟨frame,apart⟩ := munmap cur sel clean (src ▸ facts.ordered) (src ▸ facts.regions) facts.allocated ran
  refine ⟨⟨frame,?_⟩,apart⟩
  rcases Musl.Mman.Unmap.execute_every k task sp raw cpu cur sel clean answers with ⟨_,bad⟩|⟨ch,good⟩
  · rw [ran] at bad; contradiction
  rw [ran] at good; cases good
  let a := Munmap.Arguments.decode raw
  change Basic.Space.RegionsOk (Memory.space (Musl.Mman.Unmap.eff k task a ch).kernel)
  cases ch with
  | released =>
    by_cases valid : Munmap.valid a=true
    · simp only [Musl.Mman.Unmap.eff,Munmap.effect,valid,ite_true,Effect.returning]
      exact (unmapUpdate cur found facts _ _).ordered
    · simpa only [Musl.Mman.Unmap.eff,Munmap.effect,ite_eq_right valid,Effect.returning] using facts.ordered
  | failed err bad =>
    by_cases valid : Munmap.valid a=true
    · simp only [Musl.Mman.Unmap.eff,Munmap.effect,valid,ite_true,Effect.returning]
      exact (splitUpdate cur found facts _ _).ordered
    · simpa only [Musl.Mman.Unmap.eff,Munmap.effect,ite_eq_right valid,Effect.returning] using facts.ordered

/-- Raw memory effects survive the kernel's final write of the saved task
    with its new phase. The selected address space and physical bytes agree. -/
theorem Update.afterPhase {ckpt start raw out tid} (frame : Update ckpt start raw)
    (current : raw.current=some tid) (phase : PhaseChanged raw out tid) :
    Update ckpt start out ∧ (Basic.Space.FilesApart raw → Basic.Space.FilesApart out) := by
  have mem := phase.memory current
  have sp : Memory.space out=Memory.space raw := congrArg (fun opt : Option AddressSpace => opt.getD {}) mem.1
  obtain ⟨task,ph,_,_,_,rfl⟩ := phase
  refine ⟨⟨⟨sp.symm ▸ frame.regions,sp.symm ▸ frame.executable,⟨frame.allocated.files,?_⟩,frame.files⟩,
    sp.symm ▸ frame.ordered⟩,?_⟩
  · intro x p off located
    exact frame.allocated.mapped x p off (sp ▸ located)
  · intro apart
    change ∀ x mp p, (Memory.space _).mappingAt? x=some mp → mp.permissions.write=true → mp.backing=some p → p ∉ raw.fileSystem.pages
    rw [sp]; exact apart

/-- A raw memory call can change the address spaces and backing. Settling its
    result also changes the selected task's phase. -/
def MemoryPhase (tid : Tid) (k out : KernelData) : Prop :=
  ∃ task phase, k.task? tid=some task ∧
    {out with spaces:=k.spaces,backing:=k.backing}=k.setTask tid {task with phase}

theorem MemoryPhase.ofReply {k raw out tid} (mem : MemoryOnly k raw) (changed : PhaseChanged raw out tid) :
    MemoryPhase tid k out := by
  obtain ⟨task,ph,there,_,_,rfl⟩ := changed
  refine ⟨task,ph,?_,?_⟩
  · simpa only [KernelData.task?,mem.fields.2.1] using there
  · exact congrArg (fun st : KernelData => st.setTask tid {task with phase:=ph}) mem

/-- The policy, physical backing and selected task at the actual successor of
    an accepted allocator reply, after the syscall returns to user mode. -/
theorem atReply {i x y answers ckpt} (state : WalkState i x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.reply answers)=.next y [])
    (facts : SpaceFacts ckpt x.machine.external) :
    MemoryPhase i.tid x.machine.external y.machine.external ∧
      Update ckpt x.machine.external y.machine.external ∧
      (Basic.Space.FilesApart x.machine.external → Basic.Space.FilesApart y.machine.external) := by
  have reply := state.acceptedReply go
  cases state with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨task,found,user⟩ := run.user
    rw [vm_reject (engine_reply_user answers run.current found user)] at go; contradiction
  | pending ready _ call every _ _ _ =>
    rcases (every _ _ _ call).every answers with rejected|⟨z,t,step,run,_,_⟩
    · rw [rejected] at go; contradiction
    rw [go] at step; cases step
    obtain ⟨task,space,current,sp⟩ := pending_space call.agrees call.pending
    obtain ⟨saved,sys,found,pending,_⟩ := call.pending.entry
    have finish {num check val dest} (replied : Musl.CallReplied x.machine (.reply answers) num check val dest)
        (transfer : ∀ raw, check raw → Syscalls.execute x.machine.external num raw answers profileCpu =
          .ok ⟨.returns val,dest,[]⟩ → MemoryOnly x.machine.external dest ∧ Update ckpt x.machine.external dest ∧
            (Basic.Space.FilesApart x.machine.external → Basic.Space.FilesApart dest)) :
        MemoryPhase i.tid x.machine.external y.machine.external ∧
          Update ckpt x.machine.external y.machine.external ∧
          (Basic.Space.FilesApart x.machine.external → Basic.Space.FilesApart y.machine.external) := by
      obtain ⟨raw,ok,execute⟩ := raw_of_record call.pending replied
      obtain ⟨mem,rawUpdate,apart⟩ := transfer raw ok (execute saved sys found pending).2
      obtain ⟨_,_,phase⟩ := settled_memory call.pending go run ready.quiet (fun t e h p => (execute t e h p).1) mem
      obtain ⟨frame,apart'⟩ := rawUpdate.afterPhase (mem.fields.1.trans call.pending.current) phase
      exact ⟨MemoryPhase.ofReply mem phase,frame,apart' ∘ apart⟩
    obtain ⟨v,k,b|m|p|u⟩ := reply.returnedAtSite
    · exact finish b fun _ _ ran => ⟨brkFrame current ready.kvm ran,brk current sp ready.kvm facts ran⟩
    · exact finish m fun _ args ran => ⟨anonFrame current sp ready.kvm args.2.1 ran,mmap current sp ready.kvm args facts ran⟩
    · exact finish p fun _ page ran => ⟨protectFrame current sp ready.kvm page.protection ran,mprotect current sp ready.kvm page facts ran⟩
    · exact finish u fun _ _ ran => ⟨unmapFrame current sp ready.kvm ran,munmapUpdate current sp ready.kvm facts ran⟩

end ProvableZdr.Llama2c.Calls.AllocatorReplies
