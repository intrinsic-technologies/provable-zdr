import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseCompletion
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseKill
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseSpecial
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseTransfers

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

theorem reply {s u answers es} (mi : MachineInv s) (old : Batch.TaskPhases s)
    (step : Engine.step P s (.reply answers) = .next u es) : Batch.TaskPhases u := by
  have source := iff_rows.mp old
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  cases KernelFrame.reply mi step with
  | @syscall tid call r _ ran done_ allowed _ live noRestore _ common forked _ _ _ _ _ _ _ _ _ _ =>
    have peers := (call.selected ▸ source : Rows (some tid) s.external).peers
    apply complete _ live noRestore (blocked_empty mi call ran common) done_
    have census : ∀ n ∈ childReplyNumbers, n ∈ [2,3,8,9,10,11,12,16,33,34,41,158,218,228,293,302,318] ∨
        n ∈ [0,1,19,20] ∨ n ∈ [42,61,230] ∨ n = 117 ∨ n = 119 ∨ n = 57 ∨ n = 59 ∨ n = 62 ∨ n = 231 := by decide
    rcases census _ allowed with reg | io | wait | uid | gid | clone | image | kill | exit
    · exact ordinary mi peers call reg ran
    · exact transfers mi peers call io ran
    · exact waits mi peers call wait ran
    · exact setters peers call (.inl (BitVec.eq_of_toNat_eq uid)) ran
    · exact setters peers call (.inr (BitVec.eq_of_toNat_eq gid)) ran
    · exact fork peers (forked (BitVec.eq_of_toNat_eq clone))
    · exact exec mi peers call (BitVec.eq_of_toNat_eq image) ran
    · exact KillPhases.dispatch mi peers call (BitVec.eq_of_toNat_eq kill) ran
    · exact ExitPhases.exit_group mi call (BitVec.eq_of_toNat_eq exit) ran peers
  | @exit tid task work r cur hit phase ran done_ stage _ _ _ _ quiet _ =>
    obtain ⟨exits, peers⟩ := advance mi cur hit phase (cur ▸ source : Rows (some tid) s.external).peers ran
    exact complete peers (stage.ready ready) quiet.1 (fun blocked => by cases exits.symm.trans blocked) done_
  | @start tid task ctx addr r cur hit phase ran done_ _ _ handled tasks _ _ _ _ =>
    have on : r.kernel.current = some tid := by
      have same {k m : KernelData} (h : Procs.MemoryFrame k m) : m.current = k.current := by cases h; rfl
      exact (same (KernelFrame.start ran).memory).trans cur
    refine iff_rows.mpr (delivery ((handled.started tid).2 ready) on ?_ done_)
    change Rows r.kernel.current (r.kernel.modifyTask tid _)
    intro q away row
    rw [task?_modifyTask] at row
    split at row
    · subst q
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp row
      exact on
    · have was := source q away (by simpa only [KernelData.task?,tasks] using row)
      simpa only [on,cur] using was

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
