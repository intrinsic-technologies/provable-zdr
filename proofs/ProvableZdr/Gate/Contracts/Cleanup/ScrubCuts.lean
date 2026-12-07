import ProvableZdr.Gate.Proof.LowPageFrame
import ProvableZdr.Gate.Contracts.Cleanup.PauseFrame
import ProvableZdr.Gate.Contracts.Cleanup.TerminalScrub
import ProvableZdr.Gate.Proof.Engine

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- All memory cuts, the child-kill cut and the deadline-overflow cleanup guard
after a real terminal REP iteration, including the transition to the pause cut. -/
theorem terminal_scrub_cuts {h s w u} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x4000a7) (i : StepInputs)
    (step : Engine.step P s (.run i) = .next u []) :
    let hist := h ++ [Edge.mk s (.run i) u []]
    MachineCuts installed hist u w ∧ KillCut installed hist u ∧ OverflowCleanup installed hist u := by
  let edge := Edge.mk s (.run i) u []
  obtain ⟨n,v,_,_,ran,next,_,_,_,_,_,store,zero⟩ := terminal_scrub_iteration inv active pc i
  cases (Step.Result.next.inj (ran.symm.trans step)).1
  have sites : u.RIP = 0x4000a7 ∨ u.RIP = 0x4000a9 := by rw [next]; split <;> simp
  have positions : ∀ ip : BitVec 64, ip = 0x4000a7 ∨ ip = 0x4000a9 →
      ip ≠ BitVec.ofNat 64 ReleasePC.readFrame ∧
      ip.toNat ∉ [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES] ∧
      ip.toNat ∉ ReleasePC.frameWrites ∧ ip.toNat ∉ ReleasePC.killCalls ∧
      ip.toNat ≠ ReleasePC.killSyscall ∧ ip.toNat ∉ ReleasePC.cleanup :: ReleasePC.truncateOpens := by
    rintro _ (rfl | rfl) <;> decide +kernel
  obtain ⟨record, launch, send, kill, sys, trunc⟩ := positions _ sites
  rw [Memory.writeByte_eq] at store
  obtain ⟨ref,_,_⟩ := inv.endpoint.refined.machine.user active
  have current : u.external.task? pid1 = some ref.task := by rw [store]; exact Option.get_mem ref.present
  have user : ref.task.phase = .user := by
    have live := ref.user
    change ref.task.phase.isUser = true at live
    cases e : ref.task.phase <;> simp_all [Task.Phase.isUser]
  have log : edge.after.external.drivers.nsmRequests = edge.before.external.drivers.nsmRequests := by
    change u.external.drivers.nsmRequests = s.external.drivers.nsmRequests
    rw [store]
  have same (a : Monitor) : observe installed a edge = a := by
    have ns := nsm_silent log
    have empty : edge.events = [] := rfl
    have call : edge.call = none := rfl
    simp [observe, call, empty, ns, Id.run, bind, pure, forIn]
    rfl
  have mon : monAt installed (h ++ [edge]) = {monAt installed h with pos := (monAt installed h).pos + 1} := by
    simp [monAt, monitor, List.foldl_append, same]
  constructor
  · refine ⟨fun atRecord => (record atRecord.2.2).elim,fun _ loc => (launch loc).elim,
      fun _ loc => (send loc).elim,?_,fun _ => pauseGuard_stos inv active pc i step,
      CreateOpenCut.away (by rcases sites with pc | pc <;> rw [pc] <;> decide),
      SendPendingCut.frame inv.endpoint.memory.sendPending (by rw [mon]),
      fun a lo hi => Control.gateByte_none_of_backing store (inv.endpoint.memory.lowPagesClear a lo hi)⟩
    intro _ pause
    by_cases done : n+1 = 0x14c728
    · rwa [done] at zero
    · simp only [done, ↓reduceIte] at next
      rw [next] at pause
      contradiction
  constructor
  · refine ⟨fun _ atCall => (kill atCall).elim,fun _ atSys => (sys atSys).elim,?_⟩
    intro task entry found phase _
    cases Option.some.inj (current.symm.trans found)
    rw [user] at phase
    rcases phase with bad | ⟨_,bad⟩ <;> contradiction
  · intro seen
    have prev : OverflowSeen h := by
      obtain ⟨e,mem,late⟩ := seen
      rcases List.mem_append.mp mem with before | last
      · exact ⟨e,before,late⟩
      · obtain rfl := List.mem_singleton.mp last
        obtain ⟨_,_,call,_⟩ := late
        contradiction
    obtain ⟨phase, attempt, pipes⟩ := inv.endpoint.overflow prev
    rw [mon]
    refine ⟨phase,attempt,?_⟩
    intro guard
    rcases guard with ⟨_,here⟩ | opened
    · exact (trunc here).elim
    · intro fd f found pipe
      apply pipes (.inr opened) fd f _ pipe
      simpa only [descriptorFile?,store,KernelData.task?,KernelData.fileTable?] using found

end ProvableZdr.Gate.Proof.Cleanup
