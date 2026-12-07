import ProvableZdr.Mallocng.ScratchDepth.Interior.ProtectInterior
import ProvableZdr.Llama2c.CallLegs.Turn

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Mallocng
open ScratchDepth.Interior

/-- The four allocator syscall numbers have the same register contract in v5.2. -/
theorem heapCallAtReply {l : Launch} {s : KernelState} {answers c}
    (h : HeapReply (some l.tid) (s,.reply answers)) (record : Ladder.completedSyscall P s answers=some c) :
    Llama2c.CallOk l.tid s c := by
  obtain ⟨sel,old,nums,_⟩ := h.record record
  have owner := Option.some.inj (sel.symm.trans h.current)
  refine ⟨owner,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at nums
    rcases nums with n|n|n|n <;> have args := old.2.1 <;> rw [n] at args ⊢ <;> exact args
  · intro eqn
    rw [eqn] at nums
    exact ((by decide : Llama2c.SYS_open ∉ [Spec.Llama2c.SYS_brk,Spec.Llama2c.SYS_mmap,
      Spec.Llama2c.SYS_mprotect,Spec.Llama2c.SYS_munmap]) nums).elim

theorem heapReplyObserved {l : Launch} {s : KernelState} {answers}
    (h : HeapReply (some l.tid) (s,.reply answers)) : CallLegs.Observed l s (.reply answers) := by
  refine ⟨?_,by simp [Composition.decodeAt]⟩
  intro q mem
  cases eqn : Ladder.completedSyscall P s answers with
  | none => simp [Composition.callAt,eqn] at mem
  | some call =>
    simp only [Composition.callAt,eqn,Option.map_some,Option.toList_some,List.mem_singleton] at mem
    subst q
    exact heapCallAtReply h eqn

/-- At an accepted reply the invocation and the launch agree on the selected task. -/
theorem heapWalkReplyObserved {l : Launch} {i : Invocation} {x y answers}
    (tid : i.tid=l.tid) (state : WalkState i x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.reply answers)=.next y []) :
    CallLegs.Observed l x.machine (.reply answers) := by
  have selected : x.machine.external.current=some i.tid := by
    cases state with
    | user _ run _ _ _ _ _ _ => exact run.current
    | pending _ _ call _ _ _ _ => exact call.pending.current
  have h := state.acceptedReply go
  have same : i.selected=some l.tid := h.current.symm.trans (selected.trans (congrArg some tid))
  exact heapReplyObserved (same ▸ h)

private theorem madeNumber {l : Launch} {s : KernelState} {e number predicate}
    (pending : PendingPipe l s e) (made : MadeCall s number predicate) :
    pipeNumber e=number.toNat := by
  obtain ⟨tid,ref,lookup,num,_⟩ := made
  obtain rfl := Option.some.inj (ref.selected.symm.trans pending.1)
  obtain ⟨task,found,phase⟩ := pending.2.1
  obtain ⟨other,same,_,entry⟩ := pendingSyscall?_of pending.1 found phase
  rw [lookup] at same
  cases same
  rw [entry] at num
  exact congrArg BitVec.toNat ((syscallNumber_eq _).symm.trans num)

theorem noHeapPipe {l : Launch} {s : KernelState} {answers selected e}
    (reply : HeapReply selected (s,.reply answers)) : ¬PendingPipe l s e := by
  intro pending
  obtain ⟨v,k,call|call|call|call⟩ := reply.returned
  all_goals
    obtain ⟨_,_,made,_⟩ := call
    have nr := madeNumber pending made
    rcases pending.2.2 with ⟨read|readv,_⟩|write|writev
    all_goals
      have clash := nr.symm.trans ‹pipeNumber e=_›
      revert clash
      decide

/-- A row never needs the pipe-device request callback while the allocator
is running or suspended at one of its real memory syscalls. -/
theorem heapWalkNoRequest {l : Launch} {i : Invocation} {x e} (tid : i.tid=l.tid) (state : WalkState i x) :
    ¬PendingPipe l x.machine e := by
  intro pending
  cases state with
  | user ag run only facts shift tail active callers =>
    obtain ⟨task,found,user⟩ := run.user
    obtain ⟨other,there,phase⟩ := pending.2.1
    rw [←tid,found] at there
    cases there
    rw [user] at phase
    contradiction
  | pending facts keeps call replies tail held callers =>
    obtain ⟨answers,z,go⟩ := (replies _ _ _ call).some
    exact noHeapPipe (WalkState.acceptedReply (.pending facts keeps call replies tail held callers) go) pending

/-- At an allocator's memory syscall the pending call is neither `read` nor `readv`. -/
theorem heapReplyReads {s : KernelState} {answers selected} {tid : Tid}
    (reply : HeapReply selected (s,.reply answers)) : PendingReadOpen s tid := by
  obtain ⟨v,k,call|call|call|call⟩ := reply.returned
  all_goals
    obtain ⟨_,_,made,_⟩ := call
    exact PendingReadOpen.of_madeCall_other made (by decide)

/-- The read fact while the allocator runs or is suspended at one of its memory syscalls. -/
theorem heapWalkReads {l : Launch} {i : Invocation} {x} (tid : i.tid=l.tid) (state : WalkState i x) :
    PendingReadOpen x.machine l.tid := by
  cases state with
  | user ag run only facts shift tail active callers =>
    obtain ⟨task,found,user⟩ := run.user
    rw [←tid]
    exact PendingReadOpen.of_user found user
  | pending facts keeps call replies tail held callers =>
    obtain ⟨answers,z,go⟩ := (replies _ _ _ call).some
    exact heapReplyReads (WalkState.acceptedReply (.pending facts keeps call replies tail held callers) go)

/-- The call fact at an allocator memory syscall: `brk`, an anonymous `mmap`, `mprotect` to
    read-write, or `munmap`. -/
theorem heapReplyCalls {s : KernelState} {answers selected} {tid : Tid}
    (reply : HeapReply selected (s,.reply answers)) : PendingCallAllowed s tid := by
  obtain ⟨v,k,call|call|call|call⟩ := reply.returned
  all_goals
    obtain ⟨a,pa,made,_⟩ := call
    refine PendingCallAllowed.of_madeCall made fun args (h : args = a) => ?_
    subst h
    refine CallArgsOk.of_argsOk ?_ (by decide)
  · rw [show Syscalls.Memory.Brk.number.toNat = 12 from rfl]
    simp [Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open,
      Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mprotect,
      Spec.Llama2c.SYS_munmap, Spec.Llama2c.SYS_brk]
  · rw [show Syscalls.Memory.Mmap.number.toNat = 9 from rfl]
    obtain ⟨prot, anon, fd, off⟩ := pa
    have anon' : args.arg4 = 0x22 ∨ args.arg4 = 0x32 := anon
    rcases prot with prot | prot <;> rcases anon' with anon' | anon' <;>
      simp [Spec.Llama2c.argsOk, Spec.Llama2c.mmapOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write,
        Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap,
        Spec.Llama2c.PROT_NONE, Spec.Llama2c.PROT_RW, Spec.Llama2c.PROT_READ,
        Spec.Llama2c.MAP_PRIVATE_ANON, Spec.Llama2c.MAP_PRIVATE_ANON_FIXED, Spec.Llama2c.fdNone,
        prot, anon', fd, off] <;> decide
  · rw [show Syscalls.Memory.Mprotect.number.toNat = 10 from rfl]
    simp [Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open,
      Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mprotect,
      Spec.Llama2c.PROT_RW, pa]
  · rw [show Syscalls.Memory.Munmap.number.toNat = 11 from rfl]
    simp [Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open,
      Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mprotect,
      Spec.Llama2c.SYS_munmap]

/-- The call fact while the allocator runs or is suspended at one of its memory syscalls. -/
theorem heapWalkCalls {l : Launch} {i : Invocation} {x} (tid : i.tid=l.tid) (state : WalkState i x) :
    PendingCallAllowed x.machine l.tid := by
  cases state with
  | user ag run only facts shift tail active callers =>
    obtain ⟨task,found,user⟩ := run.user
    rw [←tid]
    exact PendingCallAllowed.of_user found user
  | pending facts keeps call replies tail held callers =>
    obtain ⟨answers,z,go⟩ := (replies _ _ _ call).some
    exact heapReplyCalls (WalkState.acceptedReply (.pending facts keeps call replies tail held callers) go)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
