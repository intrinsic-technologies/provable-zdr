import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.WriterTimers
import ProvableZdr.Llama2c.Main.Exit.WriterCredit

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img Output.FirstProbe

private theorem installTimers (c : Call) {k} (time : TimersExpired c.mem k) :
    TimersExpired (StdoutWrite.installed c) (StdoutWrite.installed (callAtStore c k)) := by
  apply time.mapKernel (fun m => memStore m (word c.args 7 + 72) (0x40efff : Ptr))
  · intro m
    obtain ⟨b, h⟩ := (KeptBytes.store m (word c.args 7 + 72) (0x40efff : Ptr)).eq
    rw [h]
  · exact fun _ _ _ _ tm => ⟨tm, memStore_expiredKernel ..⟩

/-- The same ioctl was reached from the nominal entry, including any timers
    that expired before __stdout_write started executing. -/
theorem probedBeforeTimers {l sp epoch c k before m} (time : TimersExpired c.mem k)
    (h : Probed ⟨callAtStore c k, l, sp, epoch⟩ before m) :
    Probed ⟨c, l, sp, epoch⟩ before m := by
  obtain ⟨prior, elapsed, entered⟩ := h.entered
  exact ⟨h.current, ⟨prior, transTime (installTimers c time) elapsed, entered⟩, h.resumed⟩

theorem childBeforeTimers {c k m child} (h : StdoutWrite.Child (callAtStore c k) Syscalls.Errno.ENOTTY.result m child) :
    StdoutWrite.Child c Syscalls.Errno.ENOTTY.result m child :=
  ⟨h.file, h.source, h.count, h.stack, h.abi, h.memory⟩

theorem probeRoomTimers {l sp epoch v m k} (time : TimersExpired m k)
    (h : Room ⟨⟨v,m⟩, l, sp, epoch⟩) : Room ⟨⟨v,k⟩, l, sp, epoch⟩ := by
  induction time with
  | refl => exact h
  | @expire m _ f opened s dl tm found target armed _ ih =>
    apply ih
    let c : Call := ⟨v,m⟩
    let z := expiredKernel m f s dl tm
    have one : TimersExpired m z := .expire tm found target armed (.refl _)
    refine ⟨Llama2c.Main.Exit.FileRep.memory h.file rfl rfl,
      WriteRequest.fileAccessOfSpace h.access rfl,
      ⟨h.kernel.current, ?_, expiredCurrentQuiet one h.kernel.quiet, expiredNoKvm one h.kernel.plain,
        fun hit => h.kernel.handler ((expiredHandler one).mp hit)⟩,
      h.timers.afterExpiry one, ?_, h.spill, h.apart, ?_⟩
    · exact Llama2c.Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl tm h.kernel.pipes found target
    · exact h.ret
    · intro before mid probed child args
      exact h.child before mid (probedBeforeTimers (c := c) one probed) child (childBeforeTimers args)

theorem probePostBeforeTimers {l sp epoch v m k o rs} (time : TimersExpired m k)
    (h : Output.FirstProbe.spec.post ⟨⟨v,k⟩, l, sp, epoch⟩ o rs) :
    Output.FirstProbe.spec.post ⟨⟨v,m⟩, l, sp, epoch⟩ o rs := by
  induction time with
  | refl => exact h
  | @expire m _ f opened s dl tm found target armed _ ih =>
    let c : Call := ⟨v,m⟩
    let z := expiredKernel m f s dl tm
    have one : TimersExpired m z := .expire tm found target armed (.refl _)
    obtain ⟨abi, df, before, mid, inner, wrote, tail, kernel, log, answer, probed, child,
      post, value, elapsed, visit, last⟩ := ih h
    exact ⟨abi, df, before, mid, inner, wrote, tail, kernel, log, answer,
      probedBeforeTimers (c := c) one probed, childBeforeTimers child, post, value, elapsed, visit, last⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
