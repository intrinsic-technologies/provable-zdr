import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCreateSlots
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ReadsSink
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame
import ProvableZdr.Gate.Proof.Machine.Invariant

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Pid1FdSources Pid1OpenSites ExecIsolation

/-- PID 1 names this pipe in one particular ledger slot. -/
def PipeSlotAt (h : List Edge) (fd : Nat) (id : PipeId) : Prop :=
  ∃ f, pid1FdLedger h fd = some f ∧ f.target = .pipe id

private theorem back {h h' : List Edge} {n id}
    (kept : SlotKept (pid1FdLedger h n) (pid1FdLedger h' n)) (last : PipeSlotAt h' n id) :
    PipeSlotAt h n id := by
  obtain ⟨f,hit,tgt⟩ := last
  cases prior : pid1FdLedger h n with
  | none => simp [SlotKept,prior,hit] at kept
  | some g =>
    rw [prior,hit] at kept
    exact ⟨g,prior,pipe_kept_back (tgt ▸ kept.2)⟩

/-- On every accepted edge other than a PID-1 pipe allocation, a pipe
descriptor observed afterwards already named exactly that pipe beforehand. -/
theorem pipeSlot_before_pending {h s w d u es n id} (inv : Invariant installed h s w)
    (step : Engine.step P s d = .next u es)
    (noPipe : ∀ a, d = .reply a → ∀ call : KernelData.PendingSyscall s.external pid1,
      s.external.pendingSyscall? pid1 = some call → (Engine.syscallNumber call.entry.context).toNat ≠ 293)
    (last : PipeSlotAt (h ++ [⟨s,d,u,es⟩]) n id) : PipeSlotAt h n id := by
  let frame : Pid1FdsFrame := fun inv mi => KernelFrame.pid1Fds_frame_at inv mi
    (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv inv.sourceFacts.prefixMachine)
  have src := inv.sourceFacts
  have agrees := agreesAt frame inv src
  cases hit : fdReply ⟨s,d,u,es⟩ with
  | none => simpa only [PipeSlotAt,pid1FdLedger_snoc_other hit] using last
  | some pair =>
    obtain ⟨⟨a,rfl⟩,_⟩ := fdReply_facts inv src.machine step hit
    simp only [fdReply] at hit
    split at hit <;> try contradiction
    obtain ⟨call,pending,known⟩ := Option.bind_eq_some_iff.mp hit
    split at known <;> try contradiction
    rename_i listed
    have ne := noPipe a rfl call pending
    have member : (Engine.syscallNumber call.entry.context).toNat ∈ [2,3,41] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at listed ⊢
      omega
    have nonempty : pid1FdLedger h n ≠ none := by
      intro empty
      obtain ⟨f,held,target⟩ := last
      exact ModelOpen.noPipeAt_reply inv src step pending member agrees
        (fun _ _ was => by rw [empty] at was; cases was) f id held target
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with op | close | sock
    · obtain ⟨_,_,_,_,failure | ⟨fd,_,_,low,_,keep⟩⟩ :=
        ledger_open inv src.machine step pending (BitVec.eq_of_toNat_eq op) agrees
      · exact back (failure.2 n) last
      · exact back (keep n (fun eq => nonempty (eq ▸ low.1))) last
    · obtain ⟨_,_,_,_,failure | ⟨_,_,free,keep⟩⟩ :=
        ledger_close inv src.machine step pending (BitVec.eq_of_toNat_eq close) agrees
      · exact back (failure.2.2 n) last
      · apply back (keep n ?_) last
        rintro rfl
        obtain ⟨_,held,_⟩ := last
        cases free.symm.trans held
    · obtain ⟨_,_,_,_,failure | ⟨fd,_,_,_,low,_,_,keep⟩⟩ :=
        ledger_socket inv src.machine step pending (BitVec.eq_of_toNat_eq sock) agrees
      · exact back (failure.2 n) last
      · exact back (keep n (fun eq => nonempty (eq ▸ low.1))) last

end ProvableZdr.Gate.Proof.Sub.ChildExec
