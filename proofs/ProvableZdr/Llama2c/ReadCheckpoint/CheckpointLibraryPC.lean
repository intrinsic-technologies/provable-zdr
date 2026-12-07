import ProvableZdr.Llama2c.Musl.Stdio.LibrarySites
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReaderPC

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser Img Mallocng.ScratchDepth.Interior
open LinuxUserProofs.VM Composition Composition.CallLegs Composition.Concrete

/-- Reader instructions and native calls on the same decision interval
    preserve the single FILE charge, including a free inside fclose. -/
theorem receiptBound {l base tail issued}
    (paid : CheckpointAllocations l base issued) (closed : Llama2c.Main.BuildTokenizerSampler.heapCallsClosed l base)
    (positions : ∀ ds, base <+: ds → ds <+: base ++ tail → ds.length < (base ++ tail).length →
      (∃ t, ThreadRel instrs 0 t (atPrefix l ds) ∧ t.fn = "read_checkpoint") ∨
      ∃ stack x, certificate.Location l.tid stack x ∧ atPrefix l ds = x.machine ∧ Agrees instrs.lifting x) :
    CheckpointAllocations l (base ++ tail) issued ∧
      ∀ J ns k, Receipts l (base ++ tail) J ns k → J.dataPages ≤ Mallocng.Budget.need 1264 := by
  have walk := checkpointAfterFree paid closed (by
    intro ds lo hi lt pc at_
    rcases positions ds lo hi lt with ⟨t,rel,fn⟩ | ⟨stack,x,loc,same,ag⟩
    · exact checkpointReaderPC rel (fn ▸ by decide) (fn ▸ by decide) at_
    · have safe : x.machine.RIP ≠ 0x40639d ∧ x.machine.RIP ≠ 0x406040 := by
        cases loc with
        | user run inside => exact ⟨(certificate.runningPC ag run inside.fn).1,
            (certificate.runningPC ag run inside.fn).2.1⟩
        | pending _ _ _ rip => rw [rip]; decide
      have rip : (atPrefix l ds).RIP = pc := at_.rip
      rwa [←same,rip] at safe)
  exact ⟨walk,checkpointReceiptBound walk⟩

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC
