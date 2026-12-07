import ProvableZdr.Gate.Proof.Sub.ReplySite.ErrorReturn
import ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
import ProvableZdr.Gate.Proof.Sub.EmitCuts.WrapperSetup
import ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
import ProvableZdr.Gate.Contracts.Wire.PacketAttempts

namespace ProvableZdr.Gate.Proof.Sub.ReplySite
open Spec Spec.Gate LinuxUser LinuxUserProofs Contracts.Wire EmitCuts.CleanupReturn

/-- The sleep wrapper return is outside the wire instruction tables. A selected user
task holds no syscall, and REP does not require the attestation readback. -/
private theorem error_wire {h u w} (selected : gateUser u) (rip : u.RIP = 0x40034b)
    (site : siteAt h u = .reply) : WireRefinement installed h u w := by
  constructor
  · intro header _ mem
    cases header <;> rw [rip] at mem <;> exact absurd mem (by decide +kernel)
  · intro d u' es c e _ call pid
    exact (Successor.user_no_call selected call pid).elim
  · intro _ mem
    rw [rip] at mem
    exact absurd mem (by decide +kernel)
  · intro d u' es c e _ call pid
    exact (Successor.user_no_call selected call pid).elim
  · intro _ _ mem
    rw [rip] at mem
    exact absurd mem (by decide +kernel)
  · intro _ _ mem
    rw [rip] at mem
    exact absurd mem (by decide +kernel)
  · intro _ _ mem
    rw [rip] at mem
    exact absurd mem (by decide +kernel)
  · intro _ _ mem
    rw [rip] at mem
    exact absurd mem (by decide +kernel)
  · intro _ lo _
    rw [rip] at lo
    exact absurd lo (by decide +kernel)
  · intro _ mem
    simp [site] at mem

/-- The wrapper return preserves child accounting and memory. The only session-dependent
inputs to the successor cuts are the pending bound and the unchanged attempts. -/
theorem error_arrival {h s w answers u args n} (inv : Invariant installed h s w)
    (owner : siteAt h s = .reply) (ran : Engine.step P s (.reply answers) = .next u [])
    (call : (Edge.mk s (.reply answers) u []).call = some ⟨pid1, 230, args, some n⟩)
    (p : KernelData.PendingSyscall s.external pid1)
    (update : u.external = s.external.setTask pid1 {p.task with phase := .user}) (rip : u.RIP = 0x40034b)
    (bound : SendPendingCut installed (h ++ [⟨s, .reply answers, u, []⟩]))
    (attempts : (monAt installed (h ++ [⟨s, .reply answers, u, []⟩])).attempts = (monAt installed h).attempts) :
    let e := Edge.mk s (.reply answers) u []
    MachineCuts installed (h ++ [e]) u w ∧ Refinement installed (h ++ [e]) u w := by
  let e := Edge.mk s (.reply answers) u []
  have found := (Contracts.Attempt.ref_task p).1
  have hit : u.external.task? pid1 = some {p.task with phase := .user} := by rw [update, task?_setTask]; rfl
  have selected : gateUser u := ⟨by rw [update]; exact p.selected, by simp [hit, Task.Phase.isUser]⟩
  have pkt : PacketKernelFacts s u := packet_kernel_facts inv.endpoint
    ⟨p.task, .user, s.external.current, s.external.sockets, found, rfl, update⟩
  have mem : QuietRest.ParentMemory s u :=
    ⟨by rw [update]; rfl, by simp [hit, found], by rw [update]; exact Nat.le_refl _,
      fun _ _ _ => by rw [update]; rfl, pkt.gateByte, pkt.memory, fun _ m => .inl (by rw [update] at m; exact m),
      by rw [update]; rfl⟩
  have mi := reached_machineInv inv
  have mi' := machineInv_step inv mi ran
  have numbers : (230 : Nat) ∈ cleanupNumbers := by decide
  have after : CallAfter cleanupRets e ⟨pid1, 230, args, some n⟩ := by
    refine ⟨fun _ => selected, ?_, ?_⟩
    · intro ctx source
      change Control.scrubContext u = some ctx at source
      cases Option.some.inj ((Control.activeContext selected.1 selected.2).symm.trans source)
      change u.RIP.toNat ∈ cleanupRets
      rw [rip]; decide
    · intro task entry found' held
      change u.external.task? pid1 = some task at found'
      cases Option.some.inj (hit.symm.trans found')
      rcases held with pending | ⟨_, blocked⟩ <;> contradiction
  have src := inv.endpoint.refined
  have ref : AttemptRefinement installed (history (h ++ [e])) := by
    have away (j : Nat) (ne : 230 ≠ j) : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ j := by
      intro c seen _
      cases Option.some.inj (seen.symm.trans call)
      exact ne
    have child (t : Tid) (lt : 1 < t.val) : t ≠ pid1 := by
      rintro rfl; exact (by decide : ¬ 1 < pid1.val) lt
    apply Successor.attempts_quiet_syscall src.attempts rfl attempts (away _ (by decide)) (away _ (by decide))
      (Successor.sinkRead_none_of_nr (away _ (by decide))) _ _ rfl
      (fun t lt => pkt.peers t (child t lt)) (fun t _ => pkt.groups t.toProcessId)
    · intro t lt; simp [e, executed, p.selected, (child t lt).symm]
    · intro t lt; simp [e, childSelected, p.selected, (child t lt).symm]
  have site' := siteAt_snoc (d := .reply answers) (es := []) owner (enterSite_none (u := u)
    (.inr (by rw [rip]; decide +kernel)))
  refine ⟨cuts_of_after after numbers bound (fun a lo hi => (pkt.gateByte a).trans
    (inv.endpoint.memory.lowPagesClear a lo hi)), fun _ => error_wire selected rip site', ref, ?_,
    kill_of_after after (fun bad => by cases bad), ?_⟩
  · apply machine_of_after after call rfl numbers src.machine.scrub (source_unpaused inv.prefixMachineInv inv mi call rfl numbers)
      mi' (EmitCuts.WrapperSetup.wrapper_setup inv mi @reached_machineInv ran call rfl) (mem.image src.machine.images)
      _ (mem.privateWrites src.machine.privateWrites)
    intro space vm
    have before := src.machine.backingPages space (mem.space.symm.trans vm)
    rw [update]
    exact before
  · apply src.lifetime.advance (e := e) _ pkt.taskKeys pkt.groupKeys
    · intro _ _ _ _
      change ChildWindow u.RIP.toNat
      rw [rip]; decide +kernel
    · simp [childAfter, e, call]

end ProvableZdr.Gate.Proof.Sub.ReplySite
