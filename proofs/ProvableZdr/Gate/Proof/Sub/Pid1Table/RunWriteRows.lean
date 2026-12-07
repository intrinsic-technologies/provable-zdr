import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Agree
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Effects
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource

/-! Descriptor occupancy at the source of frame writes and request-stdin writes. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude Launch CallSetup
open Sub.Pid1OpenSites Sub.Pid1FdSources

theorem occupied_in_ledger {L : Pid1FdSources.Ledger} {s n f} (agrees : Agrees L s)
    (slot : descriptorFile? s pid1 n = some f) : (L n).isSome = true := by
  cases entry : L n with
  | some _ => rfl
  | none => exact (by rw [descriptor_none_of_free (agrees.free n entry)] at slot; contradiction)

private theorem live_file {ch : SessionFd} {s} (live : ch.live installed s) :
    ∃ f, descriptorFile? s pid1 ch.fd = some f := by
  obtain ⟨desc, f, opened, _, _⟩ := live
  have found : (descriptorId s pid1 ch.fd).bind s.external.openFiles.openFiles.get? = some f := by
    rw [desc]
    exact opened
  exact ⟨f, by simpa [descriptorFile?, descriptorId, Option.bind_assoc] using found⟩

theorem caller_slot_of_session (frame : Pid1FdsFrame) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {ch : SessionFd} (live : ch.live installed s)
    (arg : ((s.regValue .rdi).setWidth 32).toNat = ch.fd) :
    (pid1FdLedger h ((s.regValue .rdi).setWidth 32).toNat).isSome = true := by
  obtain ⟨f, slot⟩ := live_file live
  rw [arg]
  exact occupied_in_ledger (agreesAt frame inv src) slot

theorem stdin_write_ledger (frame : Pid1FdsFrame) {h s w f} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x40016e)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40337e) :
    (pid1FdLedger h ((s.regValue .rdi).setWidth 32).toNat).isSome = true := by
  have live : ¬ NoPrepFrames h := fun nf => nf f (List.mem_of_head? head) (cont ▸ (by decide))
  have same {ret} (fr : HasPrepFrame h ret) : ret = 0x40337e := by
    obtain ⟨g, _, stack, ip, _⟩ := fr
    rw [stack, List.head?_cons, Option.some.injEq] at head
    exact ip.symm.trans (head ▸ cont)
  cases Pid1Prov.prepInv_of_source inv src with
  | withChild _ _ nf _ | outside _ nf _ | inRbxPre _ _ nf _ | inRbxBody nf _ | atClockEntry _ nf _ _ =>
    exact (live nf).elim
  | inPrep stage =>
    cases stage with
    | pipes p =>
      cases p with
      | prePipe1 _ nf _ _ _ _ _ _ _ _ | postPipe _ _ nf _ _ _ _ => exact (live nf).elim
      | inMemset1 _ fr _ _ _ _ _ _ | inMemset2 _ fr _ _ _ _ _ _ =>
        have eq := same fr; contradiction
      | inPipe2Pre w _ fr _ _ _ | inPipe2Ret w _ fr _ _ _ _ _ _ | inPipe2Pending w fr _ _ =>
        have eq := same fr; cases w <;> contradiction
    | format st => cases st with | f1 st | f2 st => exact (live st.nf).elim
    | writeSetup st | postWrite _ st | wipeClose _ st | toClock st => exact (live st.nf).elim
    | inClosePre _ fr _ | inClosePending fr _ | inCloseRet _ fr _ _ _ _ => have eq := same fr; contradiction
    | inWriteRet _ _ _ ret _ _ _ _ _ _ => rw [pc] at ret; contradiction
    | inWritePending _ ex =>
      obtain ⟨_, _, _, _, pend⟩ := ex
      obtain ⟨call, _⟩ := pend.call
      have user := on.2
      have task : s.external.task? pid1 = some call.task := Option.get_mem call.present
      rw [task] at user
      simp [Cleanup.phase_of_pending call, Task.Phase.isUser] at user
    | inWritePre _ _ ex =>
      obtain ⟨_, fd, _, _, _, _, pipe, regs, _⟩ := ex
      obtain ⟨file, slot, _, _⟩ := pipe.wrExist
      have small := pipe.fd0Lt
      have number : ((s.regValue .rdi).setWidth 32).toNat = fd := by
        rw [regs.rdi]
        simp [Nat.mod_eq_of_lt (show fd < 2^32 by omega)]
      rw [number]
      exact occupied_in_ledger (agreesAt frame inv src) slot

end ProvableZdr.Gate.Proof.Sub.Pid1Table
