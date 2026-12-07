import ProvableZdr.Llama2c.Main.Exit.ProbeTurn
import ProvableZdr.Llama2c.Main.Exit.StreamSpan

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.CallLegs Musl.Stdio WriterCorridors
set_option maxRecDepth 22000

private theorem probePC (v m rs) : OrdinaryPC (StdoutWrite.block 2 Fn.__stdout_write.b2 v m rs) := by
  refine ⟨0x40f13a,?_,by decide,by decide,by shutdown_decoder,.inl (by decide)⟩
  change (image.entry "__stdout_write").map _ = _; rw [StdoutWrite.placed]; rfl

private theorem instruction {v m rs args} (step : (StdoutWrite.block 2 Fn.__stdout_write.b2 v m rs).blockStep image =
    .kernel args m (.block "__stdout_write" 2 3 rs)) (k : KernelData) :
    (StdoutWrite.block 2 Fn.__stdout_write.b2 v k rs).step image = .kernel args k (.block "__stdout_write" 2 3 rs) := by
  apply KernelStep.instruction StdoutWrite.syscallSite
  rw [Thread.blockStep_enter StdoutWrite.lookup] at step ⊢
  change Thread.Outcome.kernel _ _ _ = Thread.Outcome.kernel _ _ _ at step
  rw [←(Thread.Outcome.kernel.inj step).1]; rfl

/-- The first-write wrapper installs __stdio_write and tests its fd with the
    linked winsize probe. Its child starts at the real native entry after ENOTTY. -/
theorem probeSite {l : Launch} {used c t suffix} (rep : FileRep c.mem (word c.args 7) .stdout)
    (access : FileAccess c.mem (word c.args 7)) (spill : Writable code c.mem (c.rsp-32) 8)
    (en : Thread.enterFn image "__stdout_write" c.args c.mem callbackFrames=some t)
    (next : ∀ {x : State image} {inner u w}, Agrees instrs.lifting x →
      Running x l.tid (StdoutWrite.block 3 Fn.__stdout_write.b3 w x.machine.external callbackFrames) →
      TravelReady l x.machine → StreamKernel l used x.machine →
      x.machine.external.currentSpace?=(StdoutWrite.installed c).currentSpace? →
      x.machine.external.backing=(StdoutWrite.installed c).backing →
      StdoutWrite.Child c Errno.ENOTTY.result x.machine.external inner →
      Thread.enterFn image "__stdio_write" inner.args inner.mem (regularFrames true)=some u →
      Span 7 (StdoutWrite.block 3 Fn.__stdout_write.b3 w x.machine.external callbackFrames) u →
      ExitPath l x.machine (suffix+armedCount x.machine.external))
    {x : State image} (ag : Agrees instrs.lifting x) (running : Running x l.tid t)
    (ready : TravelReady l x.machine) (kernel : StreamKernel l used x.machine) :
    ExitPath l x.machine (14+suffix+armedCount x.machine.external) := by
  obtain ⟨_,v,args,entry,steps,syscall,saved,nr,fd,cmd,buf,_⟩ := StdoutWrite.request c rep access callbackFrames
  cases Option.some.inj (en.symm.trans entry)
  have operands : StdoutWrite.Operands c args := ⟨saved,nr,fd,cmd,buf⟩
  have installed := KeptBytes.store c.mem (word c.args 7+72) (0x40efff : Ptr)
  refine ((probeSpan en steps).stream (suffix:=2+suffix) ?_ ag running ready kernel).weaken (by omega)
  intro y agrees run travel pipe hs hb
  exact streamCall (u:=StdoutWrite.block 2 Fn.__stdout_write.b2 v (StdoutWrite.installed c) callbackFrames)
    StdoutWrite.syscallSite (instruction syscall) (fun _ => probePC ..) (suffix:=1+suffix) (fun regs num live => operands.capture num live)
    (fun agree ready state pending captured sv sb => probePending captured
      (installed.writable (access.writeAt 144 4 (by decide) (by decide))) (installed.writable spill)
      (fun a b d e f g h i j => next a b d e f g h i j) _ agree ready state pending sv sb (Nat.le_refl _))
    _ agrees run travel pipe hs hb (by omega)

end ProvableZdr.Llama2c.Main.Exit
