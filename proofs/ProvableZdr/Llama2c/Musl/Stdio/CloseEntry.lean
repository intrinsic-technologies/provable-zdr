import ProvableZdr.Llama2c.Musl.Stdio.Close
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Close
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

structure Activation where
  caller : Call
  fd : BitVec 32
  file : FileId

structure Ready (a : Activation) : Prop where
  read : Readable a.caller.mem (word a.caller.args 7+120) 4
  descriptor : field a.caller.mem (word a.caller.args 7) 120 32=a.fd
  allowed : a.fd=3 ∨ a.fd=4
  live : DescriptorIs a.caller.mem a.fd.toNat (.file a.file)
  ret : a.caller.Returnable
  rd : Readable a.caller.mem (a.caller.rsp-16) 8
  wr : Writable code a.caller.mem (a.caller.rsp-16) 8
  apart : Apart a.caller.mem a.caller.rsp 8 (a.caller.rsp-16) 8
  quiet : CurrentQuiet a.caller.mem
  handler : ∀ tid, a.caller.mem.current=some tid → ¬HandlerAt a.caller.mem tid 0x40ef1f
  kvm : NoKvm a.caller.mem
  unarmed : NoArmedTimer a.caller.mem

theorem spillFrame (c : Call) : KeptBytes c.mem (saved c) [(c.rsp-16,8)] :=
  KeptBytes.store c.mem (c.rsp-16) (0x40ef15 : Ptr)

theorem Ready.noTimer {a} (h : Ready a) : NoArmedTimer (saved a.caller) := by
  obtain ⟨b,eq⟩ := (spillFrame a.caller).eq; rw [eq]; exact h.unarmed

/-- A regular-file close satisfies both the pipe and socket release conditions. -/
theorem readyOfFile {k args file} (live : DescriptorIs k (args.arg1.setWidth 32).toNat (.file file)) (nk : NoKvm k) :
    CloseReady k args := by
  obtain ⟨table,entry,f,selected,slot,opened,target⟩ := live
  cases task : k.currentTask? with
  | none => simp [KernelData.currentFileTable?,task] at selected
  | some t =>
    refine ⟨⟨t,table,task,selected,?_⟩,nk⟩
    dsimp only
    intro other found
    have eq := Option.some.inj (found.symm.trans slot); subst other
    refine ⟨by rw [opened]; rfl, ⟨?_, ?_⟩⟩
    all_goals
      intro g seen endpoint kind
      change k.openFiles.openFiles.get? entry.openFileId = some g at seen
      obtain rfl := Option.some.inj (seen.symm.trans opened)
      rw [target] at kind
      contradiction

structure Pending (a : Activation) (k : KernelData) (tid : Tid) (v : Regs) : Prop where
  lowFd : (callArguments v).arg1.setWidth 32=a.fd
  live : DescriptorIs k a.fd.toNat (.file a.file)
  ready : CloseReady k (callArguments v)
  quiet : CurrentQuiet k
  handler : ¬HandlerAt k tid 0x40ef1f
  unarmed : NoArmedTimer k
  rd : Readable k (a.caller.rsp-16) 8
  wr : Writable code k (a.caller.rsp-16) 8
  ret : Readable k a.caller.rsp 8
  tag : memLoad k a.caller.rsp 64=a.caller.ret
  apart : Apart k a.caller.rsp 8 (a.caller.rsp-16) 8

theorem Ready.pending {a k tid v} (h : Ready a) (phase : PhaseChanged (saved a.caller) k tid)
    (cur : k.current=some tid) (arg : (callArguments v).arg1=a.fd.signExtend 64) : Pending a k tid v := by
  let c := a.caller
  have first := phase.current.symm.trans cur
  have mem := phase.memory first
  have fr := spillFrame c
  have view := (congrArg (·.getD {}) mem.1).trans fr.space
  have num : (callArguments v).arg1.setWidth 32=a.fd := by
    rw [arg]; rcases h.allowed with f|f <;> rw [f] <;> rfl
  obtain ⟨b,eq⟩ := fr.eq
  have ttl : k.currentFileTable?=c.mem.currentFileTable? := (phase_table phase first).trans (by rw [eq]; rfl)
  have live : DescriptorIs k a.fd.toNat (.file a.file) := by
    obtain ⟨table,entry,f,selected,slot,seen,target⟩ := h.live
    refine ⟨table,entry,f,ttl.trans selected,slot,?_,target⟩
    have opened := congrArg KernelData.openFiles phase.eq_tasks
    change k.openFiles=(saved c).openFiles at opened
    rw [opened,eq]; exact seen
  have nk : NoKvm k := phase.noKvm (by rw [eq]; exact ⟨h.kvm.files,h.kvm.vms⟩)
  refine ⟨num,live,readyOfFile (num ▸ live) nk,phase.currentQuiet (by rw [eq]; exact h.quiet),?_,
    phase.noArmedTimer h.noTimer,⟨h.rd.1,Accessible.of_space' view h.rd.2⟩,
    ⟨h.wr.1,Accessible.of_space' view h.wr.2.1,fun x hx => Apart.of_space' view (h.wr.2.2 x hx)⟩,
    ⟨h.ret.1.1,Accessible.of_space' view h.ret.1.2⟩,?_,Apart.of_space' view h.apart⟩
  · intro found
    have orig := phase.handlerAt.mp found
    rw [eq] at orig first; exact h.handler tid first orig
  · exact (Musl.memLoad_of_memory mem.1 mem.2 c.rsp 64).trans (fr.load h.ret.1.1 (by simpa using h.apart))

end ProvableZdr.Llama2c.Musl.Stdio.Close
