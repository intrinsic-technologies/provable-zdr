import ProvableZdr.Llama2c.Musl.Stdio.CloseEntry
import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Close
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

structure TimerReady (a : Activation) : Prop where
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


structure TimerPending (a : Activation) (k : KernelData) (tid : Tid) (v : Regs) : Prop where
  lowFd : (callArguments v).arg1.setWidth 32=a.fd
  live : DescriptorIs k a.fd.toNat (.file a.file)
  ready : CloseReady k (callArguments v)
  quiet : CurrentQuiet k
  handler : ¬HandlerAt k tid 0x40ef1f
  rd : Readable k (a.caller.rsp-16) 8
  wr : Writable code k (a.caller.rsp-16) 8
  ret : Readable k a.caller.rsp 8
  tag : memLoad k a.caller.rsp 64=a.caller.ret
  apart : Apart k a.caller.rsp 8 (a.caller.rsp-16) 8

theorem TimerReady.pending {a start k tid v} (h : TimerReady a) (elapsed : TimersExpired (saved a.caller) start) (phase : PhaseChanged start k tid)
    (cur : k.current=some tid) (arg : (callArguments v).arg1=a.fd.signExtend 64) : TimerPending a k tid v := by
  let c := a.caller
  have first := phase.current.symm.trans cur
  have mem := phase.memory first
  have fr := spillFrame c
  have view := (congrArg (·.getD {}) (mem.1.trans elapsed.memory.1)).trans fr.space
  have num : (callArguments v).arg1.setWidth 32=a.fd := by
    rw [arg]; rcases h.allowed with f|f <;> rw [f] <;> rfl
  obtain ⟨b,eq⟩ := fr.eq
  have ttl : k.currentFileTable?=c.mem.currentFileTable? := (phase_table phase first).trans ((expiredSelection elapsed).1.trans (by rw [eq]; rfl))
  have live : DescriptorIs k a.fd.toNat (.file a.file) := by
    obtain ⟨table,entry,f,selected,slot,seen,target⟩ := h.live
    refine ⟨table,entry,f,ttl.trans selected,slot,?_,target⟩
    have opened := congrArg KernelData.openFiles phase.eq_tasks
    change k.openFiles=start.openFiles at opened
    rw [opened]; apply expiredRegular elapsed _ target; rw [eq]; exact seen
  have nk : NoKvm k := phase.noKvm (expiredNoKvm elapsed (by rw [eq]; exact ⟨h.kvm.files,h.kvm.vms⟩))
  refine ⟨num,live,readyOfFile (num ▸ live) nk,phase.currentQuiet (expiredCurrentQuiet elapsed (by rw [eq]; exact h.quiet)),?_,
    ⟨h.rd.1,Accessible.of_space' view h.rd.2⟩,
    ⟨h.wr.1,Accessible.of_space' view h.wr.2.1,fun x hx => Apart.of_space' view (h.wr.2.2 x hx)⟩,
    ⟨h.ret.1.1,Accessible.of_space' view h.ret.1.2⟩,?_,Apart.of_space' view h.apart⟩
  · intro found
    have orig := (expiredHandler elapsed).mp (phase.handlerAt.mp found)
    have initial := elapsed.memory.2.2.1.symm.trans first
    rw [eq] at orig initial; exact h.handler tid initial orig
  · exact (Musl.memLoad_of_memory (mem.1.trans elapsed.memory.1) (mem.2.trans elapsed.memory.2.1) c.rsp 64).trans (fr.load h.ret.1.1 (by simpa using h.apart))

end ProvableZdr.Llama2c.Musl.Stdio.Close
