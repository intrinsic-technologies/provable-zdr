import ProvableZdr.Llama2c.Musl.Fmt.Print.Dry
import ProvableZdr.Llama2c.Musl.Stdio.PrintBuffered
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempRun

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio

/-- At vfprintf's real dry call the wrapper supplies the NULL FILE and its
return address. Its caller supplies readable format bytes and scratch room. -/
theorem inspectFacts {c : Call} (t : Formats.PrintTemplate) (room : Vfprintf.DryRoom c)
    (memory : ∀ d, Vfprintf.CoreChild c d 0 → d.mem = Vfprintf.dryMem c →
      Vfprintf.Arrived c d 2 Vfprintf.dryPC → DryMemory t d) :
    Vfprintf.DryFacts (drySpec t) id c := by
  refine ⟨room, ?_, fun _ _ _ _ _ post => post.1⟩
  intro d child mem arrived
  have h := memory d child mem arrived
  have rd : Readable d.mem d.rsp 8 := by
    have r := h.room.readAt 328 8 (by decide) (by decide)
    rwa [show coreBase d + BitVec.ofNat 64 328 = d.rsp by unfold coreBase; bv_omega] at r
  exact ⟨⟨rfl,rfl⟩, ⟨rd, by change d.ret.toNat < _; rw [Vfprintf.dryGuard room child mem]; decide⟩, child.file, h⟩

/-- Dry inspection reaches the successful vfprintf continuation (block 3)
and exposes its stack footprint for the FILE invariant. -/
theorem inspected {c : Call} (t : Formats.PrintTemplate) (h : Vfprintf.DryFacts (drySpec t) id c)
    (s : List (Frame KernelData)) :
    ∃ u o d w, Thread.enterFn image "vfprintf" c.args c.mem s = some u ∧
      Vfprintf.CoreChild c d 0 ∧ d.mem = Vfprintf.dryMem c ∧ Vfprintf.Arrived c d 2 Vfprintf.dryPC ∧
      DryResult d (coreBase d) o ∧ Vfprintf.Live c w ∧
      StepsLe image 1272 u (Vfprintf.block 3 Fn.vfprintf.b3 w o.store s) := by
  obtain ⟨u,o,d,w,ent,child,mem,arrived,ok,live,run⟩ := Vfprintf.dryPhase (dryWithin t) h s
  have zero := ok.2.1
  rw [zero] at run
  exact ⟨u,o,d,w,ent,child,mem,arrived,ok,live,run⟩

theorem buffered (t : Formats.PrintTemplate) {body : CallsSpec true}
    (render : SatisfiesCalls image "printf_core" body) (fprintf : Bool) (first : Bool) :
    SatisfiesCalls image (Stdio.Print.name fprintf)
      (Stdio.Print.wrap fprintf (Vfprintf.bufferedSpec (dry := drySpec t) (fun _ => 1244) body first)) := by
  cases first with
  | false => exact Stdio.Print.buffered (dryWithin t) render fprintf
  | true => exact Stdio.Print.first (dryWithin t) render fprintf

theorem diagnostic (t : Formats.PrintTemplate) {body : CallsSpec true}
    (render : SatisfiesCalls image "printf_core" body) :
    SatisfiesCalls image "fprintf"
      (Stdio.Print.wrap true (Vfprintf.tempSpec (dry := drySpec t) (fun _ => 1244) body)) :=
  Vfprintf.diagnostic (dryWithin t) render

end ProvableZdr.Llama2c.Musl.Fmt.Print
