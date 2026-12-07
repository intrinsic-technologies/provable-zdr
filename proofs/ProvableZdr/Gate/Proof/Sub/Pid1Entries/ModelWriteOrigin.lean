import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteSize
import ProvableZdr.Gate.Contracts.Receive.WeightsControl
import ProvableZdr.Gate.Contracts.Wire.WriteAccess
import ProvableZdr.Gate.Proof.Pid1Prov.ClockDispatch
import ProvableZdr.Gate.Contracts.Reply.MeasuredWrite
import ProvableZdr.Gate.Proof.Machine.Cut.Start

/-! # Provenance of the saved scalar write

A description on inode 7 occupies slot 2. At each of the five frame CALLs the
argument instead designates a live VSOCK, so none can issue the saved file
write. The wrapper table ties all three arguments to the same measured CALL.
-/
namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine
open Census.Prov CallSetup Contracts.Reply

namespace ModelFile

private theorem slot_target {s : KernelState} {fd kind f} (slot : Pid1OptionalDescriptor s fd kind)
    (row : descriptorFile? s pid1 fd = some f) : kind f.target := by
  rcases slot with empty | ⟨g, found, has⟩
  · rw [row] at empty; cases empty
  · cases Option.some.inj (row.symm.trans found); exact has

theorem slot_of_model {s : KernelState} («slots» : Pid1FdsSlots s) {fd f}
    (row : descriptorFile? s pid1 fd = some f) (target : f.target = .file 7) : fd = 2 := by
  obtain ⟨nsm, socket, _, p3, p4, p5, p6, p7, high⟩ := «slots»
  have lt : fd < 8 := by
    apply Nat.lt_of_not_ge
    intro le
    rw [high fd le] at row; cases row
  have noPipe {which} (slot : Pid1PipeSlot s which) : fd ≠ which := by
    rintro rfl
    obtain ⟨p, ht⟩ := slot_target slot row
    rw [target] at ht; cases ht
  have nonzero : fd ≠ 0 := by
    rintro rfl
    rcases slot_target nsm row with ht | ht <;> rw [target] at ht <;> cases ht
  have neOne : fd ≠ 1 := by
    rintro rfl
    obtain ⟨id, ht⟩ := slot_target socket row
    rw [target] at ht; cases ht
  have cases := (by decide : ∀ n : Nat, n < 8 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨
    n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) fd lt
  rcases cases with z | one | two | a | b | c | d | e
  · exact (nonzero z).elim
  · exact (neOne one).elim
  · exact two
  · exact (noPipe p3 a).elim
  · exact (noPipe p4 b).elim
  · exact (noPipe p5 c).elim
  · exact (noPipe p6 d).elim
  · exact (noPipe p7 e).elim

private theorem frame_fd {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat ∈ ReleasePC.frameWrites) :
    (s.regValue .rdi |>.setWidth 32).toNat ≠ 2 := by
  have nonempty : h ≠ [] := by
    rintro rfl
    obtain ⟨_, _, loaded⟩ := Cut.reached_nil inv.reached
    have bootPC := (boot_machine (img := Img.image) rfl loaded).entry
    rw [bootPC] at pc
    exact (by decide : (0x400000 : BitVec 64).toNat ∉ ReleasePC.frameWrites) pc
  obtain ⟨ch, fr, next, b, j, send⟩ := (inv.endpoint.refined.wire nonempty).prepared on pc
  obtain ⟨id, f, file, sock, _⟩ := send.fd
  have opened : descriptorFile? s pid1 ch.fd = some f := by
    have row : (descriptorId s pid1 ch.fd).bind s.external.openFiles.openFiles.get? = some f := by
      rw [id]; exact file
    simpa [descriptorFile?, descriptorId, Option.bind_assoc] using row
  intro two
  rw [← send.args.1, two] at opened
  have tgt := slot_target src.machine.fds.1.2.2.1 opened
  change (match f.target with | .socket i => some i | _ => none) = some ch.socket at sock
  rcases tgt with ft | ⟨_, ft⟩ <;> rw [ft] at sock <;> cases sock

end ModelFile

end ProvableZdr.Gate.Proof.Pid1Entries
