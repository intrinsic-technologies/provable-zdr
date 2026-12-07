import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations

import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekFrame
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekHeap

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Musl.Stdio Basic Llama2c.Calls Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Mallocng

/-- `fseek` keeps `ReaderExtra`.

    Proof: The `fseek` stores are its stack window and the FILE; `lseek` maps nothing.
    `TimerReader.fseekSurvives` bounds the stores to `[rsp - 32, rsp)` and the FILE;
    the path word lies above `sp0`, and `ReaderPathApart` keeps it apart from the
    heap region holding the FILE. `TimerReader.seekOffset` keeps the address space
    and the file system. -/
theorem afterFseekExtra {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFseekExtraType l := by
  intro ds0 H0 fp H a v ds ds' x y t outer o rs frame extra apart pre file args regs entry post
    pre' ex atY noEntry store physical kernel
  obtain ⟨nom, raw, elapsed, _⟩ := post
  have rsp : a.caller.rsp = readerSp l ds0 - 96 := by
    change word a.caller.args 4 = _
    rw [args, regs.rsp]
  have fpWord : word a.caller.args 7 = fp := file
  have surv := (TimerReader.fseekSurvives pre.2 raw.1).congr elapsed.memory.1 elapsed.memory.2.1
  rw [← pre.1.2, store, rsp, fpWord] at surv
  have view := ((OffsetFrame.timers elapsed).view.trans (TimerReader.seekOffset pre.2 raw.1).view)
  rw [← pre.1.2, store] at view
  have path := frame.cut0.extra.modelPath
  let p := reg (atPrefix l ds0) .rdi
  have high : (readerSp l ds0 + 24 + 968).toNat ≤ p.toNat := path.2.2.2.2.1
  have top := frame.statics.top
  have floor := frame.statics.floor
  have limit : AddressSpace.userAddressLimit + 992 < 2^64 := by decide
  have abovePath : (readerSp l ds0).toNat ≤ p.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add] at high
    change (((readerSp l ds0).toNat + 24) % 2^64 + 968) % 2^64 ≤ p.toNat at high
    omega
  -- The FILE lies in a heap region of `H`, apart from the path word.
  obtain ⟨_, _, _, hHeap, _, _, _, _, hStdio, _⟩ := frame.files
  have owned : (fp, allocationBytes) ∈ H.allocs :=
    (hStdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.1
  have fpRd := (hStdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.2.1.readable
  obtain ⟨r, hr, _, lo, hi⟩ := hHeap.inv.1.allocsGroup _ owned
  have sep : NumDisjoint (p, 8) r.range := apart r.range (List.mem_map_of_mem hr)
  change p.toNat + 8 ≤ r.base.toNat ∨ r.base.toNat + r.len ≤ p.toNat at sep
  change r.base.toNat ≤ fp.toNat at lo
  change fp.toNat + allocationBytes ≤ r.base.toNat + r.len at hi
  obtain ⟨above, w, _⟩ := frame.statics.window
  have load : memLoad y.machine.external p 64 = memLoad x.machine.external p 64 := by
    apply surv.load (Frame.Mapped.of_readable extra.pathRead)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · apply w.injective.apart extra.pathRead.1 (w.readAt (k := 32) (n := 32) (by decide) (by omega)).1
      right
      change (readerSp l ds0 - 96 - BitVec.ofNat 64 32).toNat + 32 ≤ p.toNat
      rw [w.at_ (by decide)]
      have sp : (readerSp l ds0 - 96).toNat = (readerSp l ds0).toNat - 96 :=
        rsp_sub_toNat (k := 96) (by omega)
      rw [sp]
      omega
    · apply w.injective.apart extra.pathRead.1 fpRd.1
      change p.toNat + 8 ≤ fp.toNat ∨ fp.toNat + Musl.Stdio.fileBytes ≤ p.toNat
      unfold allocationBytes Musl.Stdio.fileBytes ungetBytes bufferBytes at *
      omega
  refine ⟨Musl.Stdio.Exit.readableOfSpace view extra.pathRead, load.trans extra.pathLoad, ?_,
    extra.unmapped.of_view view (kernel.fileSystem.trans frame.kernel.fileSystem.symm)⟩
  rw [view]
  exact extra.pathBytes.ofLoad rfl view load

end ProvableZdr.Llama2c.Parts.Checkpoint
