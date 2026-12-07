import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.ConnectBootRow
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.ConnectEntry
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.ConnectSite
import ProvableZdr.Gate.Contracts.Boot.Prefix

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept

private def headers := ReleasePC.failHeaders ++ [ReleasePC.readFrame, ReleasePC.attest,
  ReleasePC.document, ReleasePC.load, ReleasePC.weights, ReleasePC.ready, ReleasePC.readyAES,
  ReleasePC.requestOrEnd, ReleasePC.launch, ReleasePC.fork, ReleasePC.noChild, ReleasePC.clock,
  ReleasePC.replySeal, ReleasePC.replyAES, ReleasePC.launchReturn, ReleasePC.cleanup,
  ReleasePC.overflowCleanup]

private theorem entered {s : KernelState} (loud : enterSite s ≠ none) :
    Control.selected s ∧ s.RIP.toNat ∈ headers := by
  unfold enterSite at loud
  split at loud
  · contradiction
  · rename_i active
    simp at active
    refine ⟨active, ?_⟩
    split at loud
    · exact List.mem_append_left _ ‹_›
    · split at loud <;> first | contradiction | (apply List.mem_append_right; simp_all)

theorem pendingConnectBoot {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 42) : siteAt h s = .boot := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have pc := pendingConnectPC src.machine call nr
  have holds := connectBootRow.holds_regs_src connectBootRow_closed
    (fun _ m => by simp [connectBootRow, Sub.MTruncate.bootRow] at m) rfl
    (fun _ m => by simp [connectBootRow, Sub.MTruncate.bootRow] at m) inv src
  obtain ⟨pre,anchor,v,rest,i,cut,prior,_,selected,atAnchor,_,_,stay,_⟩ :=
    holds _ (.inr ⟨_, _, found, .inl phase, rfl⟩)
      ⟨⟨0x4001e0,0x4001f5,[]⟩, by simp [connectBootRow],
       by change 0x4001e0 ≤ _; rw [pc]; decide,
       by change _ ≤ 0x4001f5; rw [pc]; decide, List.nil_prefix⟩
  have firstPC : anchor.before.RIP = 0x400000 := by
    rcases atAnchor with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
    · simp [connectBootRow, Sub.MTruncate.bootRow] at mem
      subst p
      exact BitVec.toNat_inj.mp (Nat.le_antisymm hi lo)
    · simp [connectBootRow, Sub.MTruncate.bootRow] at mem
  apply (Boot.siteAt_boot_iff h s).mpr
  constructor
  · simp [enterSite,found,phase,Task.Phase.isUser]
  · intro edge mem
    rw [cut] at mem
    rcases List.mem_append.mp mem with old | later
    · exact entry_no_headers prior (src_prefix src cut)
        (Control.activeContext selected.1 selected.2) firstPC edge old
    rcases List.mem_cons.mp later with rfl | after
    · exact Classical.byContradiction fun loud => (by decide : (0x400000 : Nat) ∉ headers)
        (by simpa only [firstPC, show (0x400000 : BitVec 64).toNat = 0x400000 from rfl] using (entered loud).2)
    obtain ⟨front,tail,eq⟩ := List.mem_iff_append.mp after
    obtain ⟨_,earlier⟩ := Receive.inv_step_source inv (front := pre ++ anchor :: front)
      (back := tail) (e := edge) (by simp [cut, eq])
    apply Classical.byContradiction
    intro loud
    obtain ⟨active, header⟩ := entered loud
    have bounds : ∀ n ∈ headers, 0x400000 ≤ n ∧ n < 0x407000 := by decide
    obtain ⟨lo,hi⟩ := bounds _ header
    have measured := Census.gate_reached_of_gateInstruction (earlier.endpoint.refined.machine.gateAt active lo hi)
    obtain ⟨p,pm,pl,ph,_⟩ := stay front edge tail eq _ (.inl (Control.activeContext active.1 active.2)) measured
    have miss : ∀ p ∈ connectBootRow.live ++ connectBootRow.anchors, ∀ n ∈ headers,
        ¬ (p.lo ≤ n ∧ n ≤ p.hi) := by decide +kernel
    exact miss p pm _ header ⟨pl,ph⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
