import ProvableZdr.Gate.Proof.Machine.Quiet.RestReplyLayout
import ProvableZdr.Gate.Proof.Files.CloseHistory
import ProvableZdr.Gate.Proof.Files.FileReturnView
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ForkReturnStorage

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private def Stable (base u : KernelData) : Prop :=
  u.spaces = base.spaces ∧ u.backing = base.backing ∧ VM.NoKvm u

private theorem release_descriptor {k u : KernelData} {fd es} (_proto : OnlyVsockSockets k)
    (free : VM.NoKvm k) (run : k.releaseOpenFileCheckedE fd = .ok (u,es)) : Stable k u := by
  have kept := KernelData.releaseOpenFileCheckedE_kept free run
  exact ⟨kept.spaces,kept.backing,kept.noKvm⟩

private theorem descriptor_memory {k : KernelData} {nr : BitVec 64} {raw answers cpu r}
    (free : VM.NoKvm k) (proto : OnlyVsockSockets k) (number : nr = 3 ∨ nr = 41)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    r.kernel.spaces = k.spaces ∧ r.kernel.backing = k.backing := by
  have dispatched {body} (route : catalog.lookup nr = some (Handler.returning body))
      (stable : ∀ v last, (body raw).run ⟨k,answers,[],none,cpu⟩ = .ok (v,last) → Stable k last.kernel) :
      r.kernel.spaces = k.spaces ∧ r.kernel.backing = k.backing := by
    obtain ⟨v,last,sp,post,run,_,sweep,result⟩ := Proof.Files.dispatch_return route ran
    have kept := stable v last run
    change Kvm.releaseUnheld sp last = .ok ((),post) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ kept.2.2.allKvmReferenced] at sweep
    cases sweep
    exact result ▸ ⟨kept.1,kept.2.1⟩
  rcases number with rfl | rfl
  · apply dispatched (body := fun a => Files.Close.execute (.decode a)) rfl
    intro v last run
    rcases Proof.Files.close_run_release _ run with same | ⟨table,fd,file,es,release⟩
    · rw [same]; exact ⟨rfl,rfl,free⟩
    · exact release_descriptor (k := k.modifyFileTable table (·.erase fd)) proto
        ⟨free.files,free.vms⟩ release
  · apply dispatched (body := fun a => Socket.Create.execute (.decode a)) rfl
    intro v last run
    apply Installs.socket_preserves (Stable k) _ _ _ (show Stable k k from ⟨rfl,rfl,free⟩) run
    · intro z table fd old
      exact ⟨old.1,old.2.1,old.2.2.files,old.2.2.vms⟩
    · intro z table fd sockets id stat flag old
      refine ⟨old.1,old.2.1,?_⟩
      apply (privconst% ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationReply
        ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof.install_free)
      · exact ⟨old.2.2.files,old.2.2.vms⟩
      · intro o impossible; cases impossible

/-- Closing any descriptor or creating a socket keeps the gate image. Fork
installs a separate space for the child. None of the three wrappers can retry. -/
theorem descriptor_layout {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr ∈ [3,41,57]) : ReturnLayout h ⟨s,d,u,es⟩ := by
  by_cases fork : c.nr = 57
  · have storage := Sub.HandlerWalks.fork_storage inv src.machine step call pid fork
    exact ⟨storage.images,storage.privateWrites.anonymous⟩
  rcases Contracts.Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    apply reply_layout_of_handler inv src target step call pid
    intro r ran
    apply descriptor_memory inv.endpoint.noKvm src.machine.sockets _ ran
    simp only [List.mem_cons,List.not_mem_nil,or_false] at nr
    rcases nr with close | sock | bad
    · exact .inl (close ▸ rfl)
    · exact .inr (sock ▸ rfl)
    · contradiction
  · obtain ⟨who,t,en,wait,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec call
    have allowed := src.extra.stop.pid1_blocked_number (pid ▸ found) blocked
    have candidates := List.mem_map_of_mem (f := BitVec.toNat) allowed
    change (Engine.syscallNumber en.context).toNat ∈ ([0,1,20,34,42,61,230] : List Nat) at candidates
    have disjoint : ∀ n ∈ ([0,1,20,34,42,61,230] : List Nat), n ∉ ([3,41,57] : List Nat) := by decide
    exact (disjoint _ candidates (num ▸ nr)).elim

end ProvableZdr.Gate.Proof.QuietRest
