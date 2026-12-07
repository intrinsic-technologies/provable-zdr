import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Proof.WaitReturnDomain
import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.Proof.Files.PrivateReturn
import ProvableZdr.Gate.Proof.Files.Return

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

private theorem after_tables {k u : KernelData} {child} (old : ProcessDomain k child)
    (tasks : u.tasks = k.tasks) (groups : u.processes = k.processes) : ProcessDomain u child :=
  old.of_domains (fun _ h => tasks ▸ h) (fun _ h => groups ▸ h)

private theorem after_modify {k : KernelData} {child} (old : ProcessDomain k child) (t f) :
    ProcessDomain (k.modifyTask t f) child :=
  old.of_domains (fun _ h => Std.TreeMap.mem_modify.mp h) (fun _ h => h)

/-- Carry the physical child bound through every rseq store and task update
of the real quiet syscall return, including a wait that already reaped its child. -/
theorem quiet_reply_domain {s u : KernelState} {r : Syscalls.Result} {es value child}
    (old : ProcessDomain r.kernel child) (returned : r.outcome = .returns value)
    (quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false)
    (complete : Engine.completeSyscall P s pid1 r = .next u es) : ProcessDomain u.external child := by
  obtain ⟨call,_,refresh⟩ := Files.quiet_user_return returned quiet complete
  let ret := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry value)
  have phase : ProcessDomain ret.external child := by
    refine ⟨?_,old.group⟩
    intro t member
    change t ∈ r.kernel.tasks.insert pid1 _ at member
    rcases Std.TreeMap.mem_insert.mp member with equal | source
    · exact .inl (Std.LawfulEqCmp.eq_of_compare equal).symm
    · exact old.task _ source
  change Rseq.onUserReturn pid1 (.next ret r.events) = .next u es at refresh
  simp only [Rseq.onUserReturn] at refresh
  cases run : Rseq.refreshIfNotified ret.external pid1 with
  | error err => rw [run] at refresh; cases err <;> contradiction
  | ok k =>
    rw [run] at refresh
    cases refresh
    unfold Rseq.refreshIfNotified at run
    split at run
    · apply Files.refresh_relation (fun a b => ProcessDomain a child → ProcessDomain b child)
        (fun _ x => x) (fun first last x => last (first x)) _ _ _ run phase
      · intro a b addr bs copied prior
        have eq := copyToUser_keeps_wait_tables copied
        exact after_tables prior (congrArg Prod.fst eq) (congrArg Prod.snd eq)
      · exact fun _ t prior => after_modify prior t _
      · exact fun _ t prior => after_modify prior t _
    · cases run
      exact phase

end ProvableZdr.Gate.Proof.Cleanup
