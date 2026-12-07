import ProvableZdr.Gate.Proof.Sub.KfChild.ReadWaitsSig
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ParentRows

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack

/-- The syscall census exhausts both wait-preservation theorems, including
wait4's rewrite of a stale PID. Neither reporter wait can be a PID wait. -/
theorem waits_parent_reply {h s w u a es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (step : Engine.step P s (.reply a) = .next u es) : Sub.KfChild.ParentPeerWaits s u := by
  obtain ⟨cur,atInit,issued⟩ := pendingSyscall_lookup call
  have allowed := (mi.pid1Ctx.pending atInit issued).choose_spec.2.1.allowed
  by_cases five : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,9,42,61]
  · cases KernelFrame.reply mi step with
    | @syscall tid ref r seen run done_ =>
      cases Option.some.inj (cur.symm.trans ref.selected)
      cases Option.some.inj (pending.symm.trans seen)
      obtain ⟨⟨_,ready,restore⟩,exec⟩ := KernelFrame.handlerKept mi pending run
      exact Sub.KfChild.parent_peer_waits_sig mi cur run done_ ready restore (exec rfl) five
    | @exit tid task work _ sel hit ph =>
      cases Option.some.inj (cur.symm.trans sel)
      cases Option.some.inj (atInit.symm.trans hit)
      cases issued.symm.trans ph
    | start sel hit ph =>
      cases Option.some.inj (cur.symm.trans sel)
      cases Option.some.inj (atInit.symm.trans hit)
      cases issued.symm.trans ph
  · exact Sub.KfChild.parent_peer_waits inv mi step pending
      ((by decide : ∀ n ∈ ([0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] : List Nat),
        n ∉ [0,1,9,42,61] → n ∈ [2,3,16,34,41,57,62,228,230,293,318]) _ allowed five)

theorem blockedAt_parent_reply {h s w u a es tid p} (inv : Invariant installed h s w) (mi : MachineInv s)
    (other : tid ≠ pid1) (call : KernelData.PendingSyscall s.external pid1)
    (pending : s.external.pendingSyscall? pid1 = some call) (step : Engine.step P s (.reply a) = .next u es)
    (old : BlockedAt s tid p) (slot : descriptorId u tid p.statusFd = descriptorId s tid p.statusFd) :
    BlockedAt u tid p := by
  intro t e wait found blocked
  rcases waits_parent_reply inv mi call pending step tid e wait other ⟨t,found,blocked⟩ with exact_ | stale
  · obtain ⟨before,was,prev⟩ := exact_
    simpa only [slot] using old before e wait was prev
  · obtain ⟨c,st,usage,rfl,b,was,prev⟩ := stale
    rcases old b e _ was prev with ⟨_,_,bad⟩ | ⟨_,_,_,_,bad⟩ <;> cases bad

end ProvableZdr.Gate.Proof.Sub.ChildSetup
