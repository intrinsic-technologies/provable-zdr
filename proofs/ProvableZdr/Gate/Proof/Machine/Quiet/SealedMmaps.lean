import ProvableZdr.Gate.Proof.Machine.Quiet.SealedSteps
import ProvableZdr.Gate.Proof.Machine.CallPolicy
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.CrossTask
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Pid1Prov.MmapArguments

/-! # Every reached `mmap` is anonymous or private

PID 1's only `mmap` site maps anonymous private memory (`GateMmapArguments`, flags `0x100022`).
The engine's rules admit the checkpoint, private, and anonymous private memory
(`Llama2c.mmapOk`). The gate child's numbers do not include `mmap`. -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem mmapPrivate_of_engine {raw : RawArguments} (ok : Llama2c.argsOk 9 raw = true) : MmapPrivate raw := by
  have mm : Llama2c.mmapOk raw = true := ok
  simp only [Llama2c.mmapOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at mm
  rcases mm with file | anon
  · right; rw [file.1.1.2]; decide
  · left; rcases anon.1.1.2 with flags | flags <;> rw [flags] <;> decide

theorem privateMmaps : PrivateMmaps := by
  intro h s w tid answers u es call inv src hc pending nine step
  have mi := src.machine
  obtain ⟨c, hit⟩ : ∃ c, (Edge.mk s (.reply answers) u es).call = some c := by
    simp [Edge.call, hc, pending]
  have fields : c.tid = tid ∧ c.nr = (Engine.syscallNumber call.entry.context).toNat ∧
      c.args = Engine.syscallArguments call.entry.context := by
    simp [Edge.call, hc, pending] at hit; rw [← hit]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ctid, cnr, cargs⟩ := fields
  cases CallPolicy.source inv mi (MachineInv.callSites inv mi) hit with
  | parent parent _ =>
    have atInit : tid = pid1 := ctid ▸ parent
    subst atInit
    have number : Engine.syscallNumber call.entry.context = 9 := BitVec.eq_of_toNat_eq nine
    have decoded := Pid1Prov.mmapArguments_at_reply inv mi src.extra.transfers src.prefixMachine call number
    have flags : (Engine.syscallArguments call.entry.context).arg4 = 0x100022 :=
      congrArg Memory.Mmap.Arguments.flags decoded
    left; rw [flags]; decide
  | child _ _ number =>
    rw [cnr, nine] at number; simp [childGateNumbers] at number
  | engine _ _ _ args =>
    rw [cnr, nine, cargs] at args
    exact mmapPrivate_of_engine args

/-- Init is alive on the kernel each reached call's handler returns (`InitReply`). -/
theorem handlerAlive {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    HandlerAlive s.external := by
  intro tid answers result call pending ran
  obtain ⟨t, found, _, live, _⟩ := (Fields.Pid1.replyHandler inv src.machine call pending ran).facts.process.task
  exact ⟨t, found, live⟩

/-- The seal at the source of every edge, from the model facts and the frames of the raw handlers
that may change the files. A carried fact: it reads the source facts, not `reached_machineInv`,
so the main step may call it. -/
theorem sealed_source (handlers : CatalogHandlerFrames) (mem : MemoryInodes) (cpu : CpuInodes)
    (rows : SealedFileRows) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    FilePagesSealed s.external :=
  sealed_carried (sealedStep handlers mem cpu rows privateMmaps handlerAlive
    (fun inv => Fields.Pid1.Handler.noKvmDevice_of_history inv.reached
      (fun e m => (inv.edges e m).files))) inv src

end ProvableZdr.Gate.Proof.Quiet
