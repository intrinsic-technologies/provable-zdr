import ProvableZdr.Gate.Proof.Machine.Quiet.RestReplyLayout
import ProvableZdr.Gate.Proof.Pid1Prov.MmapArguments

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- The gate's only mmap probes above the user range. Its saved arguments
determine the same kernel for every accepted answer. -/
theorem mmap_layout {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (seen : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 9) :
    ReturnLayout h ⟨s,d,u,es⟩ := by
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    apply reply_layout_of_handler inv src target step seen pid
    intro r ran
    have obs := Contracts.Attempt.call_reply rfl seen
    rw [pid] at obs
    obtain ⟨ref,_,num,raw,_⟩ := obs
    have args := Pid1Prov.mmapArguments_at_reply inv src.machine src.extra.transfers src.prefixMachine ref
      (BitVec.eq_of_toNat_eq (num.symm.trans nr))
    rw [nr,raw] at ran
    suffices same : r.kernel = s.external by rw [same]; exact ⟨rfl,rfl⟩
    apply Walk.dispatch_noKvm (R := fun k => k = s.external) (fun eq => eq ▸ src.machine.pid1.noKvm)
      (handler := Handler.returning fun a => Memory.Mmap.execute (.decode a)) rfl _ ran
    intro last out body
    obtain ⟨_,actual,_⟩ := Walk.returning_run body
    change (Memory.Mmap.execute (Memory.Mmap.Arguments.decode (Engine.syscallArguments ref.entry.context))).run _ = _ at actual
    rw [args] at actual
    exact gate_mmap_body actual
  · obtain ⟨_,_,en,_,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec seen
    have allowed := List.mem_map_of_mem (f := BitVec.toNat) (src.extra.stop.pid1_blocked_number (pid ▸ found) blocked)
    change (Engine.syscallNumber en.context).toNat ∈ ([0,1,20,34,42,61,230] : List Nat) at allowed
    rw [← num,nr] at allowed
    exact ((by decide : 9 ∉ ([0,1,20,34,42,61,230] : List Nat)) allowed).elim

end ProvableZdr.Gate.Proof.QuietRest
