import ProvableZdr.Llama2c.Musl.Fmt.Print.PurePad
import ProvableZdr.Llama2c.Musl.Fmt.Print.Emit
import ProvableZdr.Llama2c.Musl.Fmt.Print.FwritexTrace

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

/-- Counted execution for a concrete syscall-free FILE writer. This form
keeps the source and destination facts selected by the caller and needs
no kernel task or timer assumptions. -/
theorem emitWithin {s w t} {a : EmitContext s w} {cost} (aligned : AlignedRead) (ready : EmitEntry t a)
    (write : ∀ (ctx : w.Ctx) (d : Call), w.size ctx≤a.writes.limit → w.pre ctx d.args d.mem →
      ∃ o, ExecWithin image cost (WriteAction.direct.entry d.args d.mem []) o ∧ w.post ctx o []) :
    ∃ o, ExecWithin image (replayCost (24+itemCost a.items) (57+cost) (a.items.flatMap Item.chunks).length)
        (block 0 Fn.printf_core.b0 a.caller.args a.caller.mem) o ∧ EmitEnd a.caller (a.bytes t).length o ∧
      a.result o.store ∧ (clearFile a.file o.store →
        FileFormatResult s t a.values a.file a.caller o ∧ FwritexTrace w a.file (writeChunks (segments t) a.values) []) := by
  obtain ⟨o,run,⟨finished,extra⟩,eff,trace⟩ := (emitProgram aligned ready).within (pureActions write)
  refine ⟨o,run,finished,extra,fun clear => ⟨⟨finished.1,?_,finished.2.1⟩,?_⟩⟩
  · change s.Emits a.file (a.bytes t) a.caller.mem o.store
    rw [←ready.output]; exact (eff clear).2
  · exact ready.bind.outputs ▸ (trace.complete clear).fwritex

end ProvableZdr.Llama2c.Musl.Fmt.Print
