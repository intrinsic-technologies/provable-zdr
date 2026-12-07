import ProvableZdr.Llama2c.ChatLoop.Output.StdoutProbe
import ProvableZdr.Llama2c.ChatLoop.Output.FirstWriterFrame
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Expiry

namespace ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe
open X86 X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio StdoutWrite Composition Spec.Llama2c

/-- Facts needed by the first stdout ioctl, stated at the FILE callback entry. -/
structure Kernel (l : Launch) (c : Call) : Prop where
  current : c.mem.current=some l.tid
  pipes : PipeFrame l {l.initial with external:=c.mem}
  quiet : CurrentQuiet c.mem
  plain : NoKvm c.mem
  handler : ¬HandlerAt c.mem l.tid 0x40f13c

theorem Kernel.pending {l c before k} (h : Kernel l c) (elapsed : TimersExpired (installed c) k)
    (phase : PhaseChanged k before.external l.tid) :
    descriptorFile? before l.tid 1=some (pipeFile l.ports.sink 1) ∧
    CurrentQuiet before.external ∧ NoKvm before.external ∧ ¬HandlerAt before.external l.tid 0x40f13c := by
  obtain ⟨b,stored⟩ := (installedFrame c).eq
  have afterInstall : PipeFrame l {l.initial with external:=installed c} := by
    rw [stored]; exact ⟨h.pipes.stdin,h.pipes.stdout,h.pipes.stderr,h.pipes.identities,
      h.pipes.source,h.pipes.closed,h.pipes.sink,h.pipes.reader⟩
  have afterExpiry {m n : KernelData} (time : TimersExpired m n)
      (frame : PipeFrame l {l.initial with external:=m}) : PipeFrame l {l.initial with external:=n} := by
    induction time with
    | refl => exact frame
    | expire tm found kind _ _ ih => exact ih (Main.BuildTokenizerSampler.pipeFrameAfterExpiry _ tm frame found kind)
  have keep : ExpiryKeeps (fun u => CurrentQuiet u ∧ NoKvm u ∧ ¬HandlerAt u l.tid 0x40f13c) := by
    intro u file opened st dl tm _ _ _ facts
    exact ⟨currentQuiet_expiredKernel facts.1 file st dl tm,noKvm_expiredKernel facts.2.1 file st dl tm,
      fun bad => facts.2.2 ((handlerAt_expiredKernel file st dl tm).mp bad)⟩
  obtain ⟨quiet,plain,handler⟩ := keep.along elapsed (by rw [stored]; exact ⟨h.quiet,⟨h.plain.files,h.plain.vms⟩,h.handler⟩)
  refine ⟨?_,phase.currentQuiet quiet,phase.noKvm plain,fun bad => handler (phase.handlerAt.mp bad)⟩
  have held := (afterExpiry elapsed afterInstall).stdout
  obtain ⟨task,ph,found,_,_,eq⟩ := phase
  unfold descriptorFile? at held ⊢
  change (before.external.task? l.tid).bind _=_
  rw [eq,task?_setTask,ite_eq_left rfl]
  change (k.task? l.tid).bind _=_ at held
  rw [found] at held
  exact held

end ProvableZdr.Llama2c.ChatLoop.Output.FirstProbe
