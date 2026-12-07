import ProvableZdr.Gate.Proof.Pid1Prov.IssuePipe
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeSaved

/-! # The output buffer of PID 1's `pipe2`

`pid1_pipe2_buffer`: at every pending `pipe2` (293) of PID 1, the eight bytes at its first
argument lie in PID 1's BSS. This is the `inBss` premise of `pid1_pipe2_execute` and the `pipes`
premise of `Sub.Pid1OpenSites.ledgerAt`; `pid1_pipe2_buffers` is the same for every earlier
source of the history, in that premise's shape.

The gate table has no fact for this pointer. The only `pipe2` site is the wrapper at `0x400100`
(issue `0x400115`), which takes the buffer in `RDI` from its caller, so the issue row records
the wrapper's own literals (`RSI`, `RDX`, `R10`, `R8`, `R9`, `RAX`) and nothing about `RDI`.
The value comes from the request-preparation invariant instead: at the issuing instruction
`Launch.PrepInv` is in a `pipe2` stage (`Pid1Prov.pipeSetup_at_issue`), whose register state has
`RDI` equal to one of the three fd-pair words of the session record (`0x451080`, `0x451088`,
`0x451090`), and the saved entry keeps the issuing `RDI`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86.UserProcess CallSetup Census.Prov Contracts.Reply

namespace Sub.Pid1Table

/-- `pipe2` has one measured site. -/
private theorem pipe2Row : ∀ p ∈ Coverage.syscallRows, p.2 = 293 → p.1 = 0x400115 := by decide

/-- A saved `pipe2` entry of PID 1 has the fd-pair word of one of the three preparation calls
as its buffer. -/
theorem savedPipe2_buffer {h s w entry} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (held : SavedEntry s entry) (number : Engine.syscallNumber entry.context = 293) :
    ∃ which : Launch.Pipe2Which,
      (Engine.syscallArguments entry.context).arg1 = which.fildes := by
  have ret : entry.returnPoint.rip = 0x400117 := by
    obtain ⟨task, found, phase⟩ := held
    have measured : Coverage.MeasuredEntry entry := by
      rcases phase with pending | ⟨reason, blocked⟩
      · exact src.machine.pid1Ctx.pending found pending
      · exact src.machine.pid1Ctx.blocked found blocked
    obtain ⟨pc, back, registers, _⟩ := measured
    have row := registers.row
    rw [number] at row
    obtain rfl : pc = 0x400115 := BitVec.eq_of_toNat_eq (pipe2Row _ row rfl)
    exact back
  obtain ⟨pre, e, tail, span⟩ := entry_interval inv.reached held
  obtain ⟨v, archive⟩ := inv.prefix pre.length e (by simp [span.split])
  have prior : Invariant installed pre e.before v := by simpa [span.split] using archive
  obtain ⟨⟨mi, extra⟩, _⟩ := src.past span.split
  have earlier : SourceFacts pre e.before := ⟨mi, extra, fun {p x rest} part =>
    src.past (pre := p) (tail := rest ++ e :: tail) (by simp [span.split, part])⟩
  obtain ⟨pc, seen, back⟩ := span.issuedSaved prior mi
  obtain ⟨i, choice, on, ip⟩ := parentInstruction_source seen
  have atSys : e.before.RIP = 0x400115 := by
    have eq := congrArg (fun a : BitVec 64 => a - 2) (back.symm.trans ret)
    rw [BitVec.add_sub_cancel] at eq
    exact ip.trans eq
  have site : e.before.RIP ∈ syscallPCs := atSys ▸ (by decide : (0x400115 : BitVec 64) ∈ syscallPCs)
  obtain ⟨_, _, _, which, _, _, registers, _, _⟩ := Pid1Prov.pipeSetup_at_issue prior
    extra.transfers
    (fun x mem => src.prefixMachine x (span.split ▸ List.mem_append_left _ mem)) on atSys
    (Pid1Prov.prepInv_of_source prior earlier)
  obtain ⟨t, _, eq, _⟩ := Pid1Prov.measuredSyscall_pending prior on site (choice ▸ span.step)
  let saved := Syscall.entryOf (attemptState e.before i.bits)
  have found : e.after.external.task? pid1 = some {t with phase := .syscall saved} := by
    rw [eq]
    simp [Syscall.pending, saved, Syscall.entryOf, task?_setTask]
  obtain ⟨u, look, tag⟩ := span.after
  cases Option.some.inj (look.symm.trans found)
  rcases tag with same | ⟨_, impossible⟩
  · rw [← Task.Phase.syscall.inj same]
    exact ⟨which, ((privconst% ProvableZdr.Gate.Census.Step ProvableZdr.Gate.Proof.Census.syscall_after_reg)
      (bits := i.bits) (r := .rdi) (by decide) (by decide)).trans registers.rdi⟩
  · contradiction

/-- At every pending `pipe2` of PID 1 the eight output bytes lie in PID 1's BSS. -/
theorem pid1_pipe2_buffer {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 293) :
    ∀ j < 8, Pid1BssAddress ((Engine.syscallArguments call.entry.context).arg1.toNat + j) := by
  have held : SavedEntry s call.entry :=
    ⟨call.task, Option.get_mem call.present, .inl (Cleanup.phase_of_pending call)⟩
  obtain ⟨which, buffer⟩ := savedPipe2_buffer inv src held number
  intro j small
  rw [buffer]
  cases which
  · change 0x408000 ≤ 0x451080 + j ∧ 0x451080 + j - 0x408000 < 0x14c728
    omega
  · change 0x408000 ≤ 0x451088 + j ∧ 0x451088 + j - 0x408000 < 0x14c728
    omega
  · change 0x408000 ≤ 0x451090 + j ∧ 0x451090 + j - 0x408000 < 0x14c728
    omega

end Sub.Pid1Table
end ProvableZdr.Gate.Proof
