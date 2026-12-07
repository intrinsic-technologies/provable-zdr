import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsKeyStores
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsKeyIdentity

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

set_option maxRecDepth 100000

/-- The file write and close are the only syscalls within the row. -/
private theorem fileCall {s : KernelState} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    {p : Span} (mem : p ∈ weightsKeys.live) {h} (on : onSpan h (Pid1Prov.savedIssueContext entry) p) :
    Extra.CallWriteBounds weightsKeys.Q s entry := by
  have checked : weightsKeys.live.all (fun span => Coverage.syscallRows.all (fun row =>
      !span.has row.1 || decide (row.2 = 1 ∨ row.2 = 3))) = true := by decide +kernel
  have yes := List.all_eq_true.mp (List.all_eq_true.mp checked p mem) _ (Phase.saved_row mi found carries)
  rw [Bool.or_eq_true] at yes
  rcases yes with off | nr
  · simp only [Bool.not_eq_true'] at off
    exact (Phase.not_has off on.1 on.2.1).elim
  · change decide ((Engine.syscallNumber entry.context).toNat = 1 ∨ (Engine.syscallNumber entry.context).toNat = 3) = true at nr
    rcases of_decide_eq_true nr with write | close
    · simp [Extra.CallWriteBounds, AvoidRel.SyscallWriteDisjoint, write]
    · simp [Extra.CallWriteBounds, AvoidRel.SyscallWriteDisjoint, close]

private theorem keyCalls : ∀ p ∈ weightsKeys.live, CallMisses weightsKeys p := by
  intro p mem
  exact {
    pending := fun _ parts call on => by
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      exact fileCall parts.machine found (.inl phase) mem on
    blocked := fun _ parts _ _ wait found phase on => parts.stop.pid1_blocked_write_disjoint found phase
      (fileCall parts.machine found (.inr (.inl ⟨wait, phase⟩)) mem on)
    crypto := fun inv parts call _ a q => Serving.serveCrypto_of Sub.Pid1Stack.cryptoOutputRegisters
      inv parts (past_of_inv inv) call a (Serving.q_keys (keyBounds q).1 (keyBounds q).2) }

/-- The final close uses the same keys as the WEIGHTS marker and neither key slot changes. -/
theorem readyFall_of_spill (spill : SlotCalls.OutputSpill) : ReadyFall := by
  intro h s w i u es inv sel pc run fall
  obtain ⟨k, f, enc, send⟩ := readyFallPhase (weightsEntry_of_spill_all spill)
    (State.stateStep_of_spill_all spill) inv sel pc run fall
  have on : ∃ p ∈ weightsKeys.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400daf, 0x400e2a, []⟩, by simp [weightsKeys], by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨h0, e, _, tail, j, split, src, dec, active, anch, _, bytes, _, _⟩ :=
    Row.holds weightsKeys weightsKeys_closed (keyStores (SaveCalls.phaseSaveApart_of spill)) keyCalls
      (deadRows _ (by decide +kernel)) inv _ (here_capture sel) on
  rcases anch with ⟨_, p, pm, pos⟩ | ⟨_, bad, _⟩
  · obtain rfl := List.mem_singleton.mp pm
    have ip : e.before.RIP = 0x400da8 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
    obtain ⟨marker, ⟨reqSz, repSz, req, rep⟩, identity⟩ := markerKeys src active ip
    have fixed := keysOnSuffix identity (e :: tail)
    rw [← split, send] at fixed
    change k = marker at fixed
    subst marker
    have erun := (after_edge (split ▸ inv.reached)).1
    rw [dec] at erun
    have atKey {a} (lo : 0x451060 ≤ a) (hi : a < 0x451080) :
        Control.gateByte s a = Control.gateByte e.before a :=
      (bytes a ⟨_, List.mem_singleton_self _, lo, hi⟩).trans
        ((WriteCensus.W400980P1.write400da8 src active ip erun).1 a (fun no => no))
    exact ⟨k, f, _, send, enc, reqSz, repSz,
      Receive.bytesAt_of_gateByte_eq req (by omega) (fun j lt => atKey (by omega) (by omega)),
      Receive.bytesAt_of_gateByte_eq rep (by omega) (fun j lt => atKey (by omega) (by omega))⟩
  · simp [weightsKeys] at bad

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
