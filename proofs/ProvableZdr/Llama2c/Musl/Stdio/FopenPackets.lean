import ProvableZdr.Llama2c.Musl.Stdio.OpenPacket
import ProvableZdr.Llama2c.Musl.Stdio.CloseRecorded
import ProvableZdr.Llama2c.Musl.Stdio.FopenRecord

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

theorem Completed.recorded {tid number arg raw event} (h : Completed tid number arg raw event) :
    Recorded tid number event := by
  obtain ⟨ans,c,ev,wit,valid,num,_⟩ := h
  intro packet eq call ran
  cases Decision.reply.inj (ev.symm.trans eq)
  cases Option.some.inj (wit.symm.trans ran)
  exact ⟨valid,num⟩

theorem openCompleted {K : Knows} {L : Lifting image K} {x : VM.State image}
    {initial entryTid sess ckpt tok tid c v token s answers raw w k z}
    (files : Spec.Llama2c.FilesAre initial entryTid sess ckpt tok) (r : OpenEntry.Request c v)
    (room : OpenEntry.KernelRoom x.machine.external (word c.args 7) token)
    (fs : x.machine.external.fileSystem=initial.external.fileSystem)
    (p : PendingCall x tid "fopen" 4 5 s v) (q : CurrentQuiet x.machine.external) (agree : Agrees L x)
    (handler : ¬HandlerAt x.machine.external tid 0x408806) (a : ReturnedRegs v raw w)
    (ret : CallReturns L x answers tid "fopen" 5 s (Fn.fopen.b5 place_fopen) k w z) :
    Completed tid 2 (word c.args 7) raw (x.machine,.reply answers) := by
  rcases (OpenEntry.replies files r room fs profileCpu).1 answers with ⟨err,bad⟩|⟨value,dst,out,ran⟩
  · have reject := p.reply_input (K:=K) q bad
    rw [ret.step] at reject; contradiction
  · have m := memory out
    obtain ⟨_,_,regs,resume⟩ := p.reply_memory_ok agree q rfl ran
      ⟨m.1,m.2.1,m.2.2.1,CodeKept.of_backing m.2.2.2.1⟩ m.2.2.2.2.1 out.noRestart lookup (by rfl) openAddr handler
    cases resumeValue resume ret regs a
    have event := packetRecord p q ran ((OpenEntry.sameCpu files r room fs answers {} profileCpu).trans ran) ret.step
      (by rw [r.number]; exact openRecord r p room answers)
    rw [r.number,r.path] at event; exact event

theorem closeCompleted {K : Knows} {L : Lifting image K} {x : VM.State image} {c tid token v s answers k w z}
    (r : Cleanup c v token) (p : PendingCall x tid "fopen" 17 18 s v) (q : CurrentQuiet x.machine.external)
    (nk : NoKvm x.machine.external) (out : CloseOutcome x.machine.external (callArguments v) 0 k)
    (ret : CallReturns L x answers tid "fopen" 18 s (Fn.fopen.b18 place_fopen) k w z) :
    Completed tid 3 (fd token) 0 (x.machine,.reply answers) := by
  have ok : Spec.Llama2c.ttyArgsOk 3 (callArguments v)=true := by
    change Spec.Llama2c.fdIn (callArguments v).arg1 [3,4]=true
    rw [r.arg]; cases token <;> decide
  have event := Close.completed p q nk r.number ok out ret.step
  rw [r.arg] at event; exact event

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
