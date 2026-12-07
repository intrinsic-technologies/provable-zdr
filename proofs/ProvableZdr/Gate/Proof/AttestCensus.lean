import ProvableZdr.Gate.Proof.AttestRegion
import ProvableZdr.Gate.Proof.AttestMachineCensus
import ProvableZdr.Gate.Contracts.Reply.ScalarEvents
import ProvableZdr.Gate.Contracts.Reply.IoctlEvents
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RandomNsm

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
/-! ### `AttestCompletions` and `AttestSiteSteps` -/

theorem attest_completions_of_region
    (coverage : CallSetup.GateTransferCoverage)
    (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (visibleKept : Receive.Pid1VisibleKept) (machine : Receive.ReachedMachineInv) :
    AttestCompletions MachineInv := by
  intro h s w d u es inv mi site kind step
  have atSite : siteAt h s = .attest := gateSite_parent_of_ne_launch site (by decide)
  -- First establish that PID 1 is not in user mode (so `enterSite s = none` and `scrubContext s = none`)
  have hnotUser : (s.external.task? pid1).any (fun t => t.phase.isUser) = false := by
    rcases kind with ⟨⟨answers, rfl⟩, cur⟩ | ⟨answers, rfl⟩
    · cases hfound : s.external.task? pid1 with
      | none => rfl
      | some task =>
        cases hph : task.phase with
        | user =>
          rw [VM.engine_reply_user answers cur hfound hph] at step; cases step
        | _ => simp [hph, Task.Phase.isUser]
    · cases hfound : s.external.task? pid1 with
      | none => rfl
      | some task =>
        cases hph : task.phase with
        | user =>
          have clear : ∀ v, s.external.task? pid1 = some v → ∀ en wt, v.phase ≠ .blocked en wt := by
            intro v hv _ _
            obtain rfl := Option.some.inj (hv.symm.trans hfound)
            rw [hph]; intro h; cases h
          rw [VM.engine_resume_notBlocked pid1 answers clear] at step; cases step
        | _ => simp [hph, Task.Phase.isUser]
  have hclear : enterSite s = none := by
    simp [enterSite, hnotUser]
  have hhidden : Control.scrubContext s = none := by
    rcases kind with ⟨⟨answers, rfl⟩, cur⟩ | ⟨answers, rfl⟩
    · cases hfound : s.external.task? pid1 with
      | none => simp [Control.scrubContext, hfound]
      | some task =>
        cases hph : task.phase with
        | user => simp [hfound, hph, Task.Phase.isUser] at hnotUser
        | parked _ =>
          have hnone : s.external.pendingSyscall? pid1 = none := by
            cases hp : s.external.pendingSyscall? pid1 with
            | none => rfl
            | some p =>
              have h1 : p.task = task := Option.some.inj ((Option.get_mem p.present).symm.trans hfound)
              have h2 := (Contracts.Attempt.ref_task p).2.1
              rw [h1, hph] at h2; cases h2
          simp [Engine.step, cur, hnone, hfound, hph] at step
        | _ => simp [Control.scrubContext, hfound, hph]
    · cases hfound : s.external.task? pid1 with
      | none => simp [Control.scrubContext, hfound]
      | some task =>
        cases hph : task.phase with
        | blocked _ _ => simp [Control.scrubContext, hfound, hph]
        | _ =>
          have clear : ∀ v, s.external.task? pid1 = some v → ∀ en wt, v.phase ≠ .blocked en wt := by
            intro v hv _ _
            obtain rfl := Option.some.inj (hv.symm.trans hfound)
            rw [hph]; intro h; cases h
          rw [VM.engine_resume_notBlocked pid1 answers clear] at step; cases step
  obtain ⟨task, entry, found, phase, retPC⟩ :=
    Receive.attest_hidden_pending_nr coverage onlyStart replyFrame resumeFrame
      liveFrames retAligned visibleKept machine inv atSite hclear hhidden
  rcases kind with ⟨⟨answers, rfl⟩, cur⟩ | ⟨answers, rfl⟩
  · -- `d = .reply answers` with `s.external.current = some pid1`
    cases hpend : s.external.pendingSyscall? pid1 with
    | none => simp [Engine.step, cur, hpend, found, phase] at step
    | some p =>
      have hfoundP : s.external.task? pid1 = some p.task := Option.get_mem p.present
      have hpTask : p.task = task := Option.some.inj (hfoundP.symm.trans found)
      have hpEntry : p.entry = entry := by
        have hp := (Contracts.Attempt.ref_task p).2.1
        rw [hpTask, phase] at hp
        exact (Task.Phase.syscall.inj hp).symm
      obtain ⟨res0, hcall0⟩ : ∃ res0, (Edge.mk s (.reply answers) u es).call = some
          ⟨pid1, (Engine.syscallNumber p.entry.context).toNat, Engine.syscallArguments p.entry.context, res0⟩ := by
        simp [Edge.call, cur, hpend]
      let c0 : Call := ⟨pid1, (Engine.syscallNumber p.entry.context).toNat,
        Engine.syscallArguments p.entry.context, res0⟩
      have htid0 : c0.tid = pid1 := rfl
      have hnr0 : c0.nr = (Engine.syscallNumber p.entry.context).toNat := rfl
      obtain ⟨r, ran, complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step hcall0 htid0
      rw [hnr0, hpEntry] at ran
      rcases retPC with ⟨_, h16⟩ | ⟨_, h318⟩
      · -- NSM ioctl (nr = 16)
        have hnr16 : c0.nr = 16 := by rw [hnr0, hpEntry, h16]; rfl
        have hran16 : Syscalls.execute s.external 16 c0.args answers (Engine.cpuInfo P) = .ok r := by
          simpa [h16, c0, hpEntry] using ran
        obtain ⟨table, lookup, fd, named, target, _⟩ :=
          attest_nsm_descriptor_projection mi.fds _ p (hpEntry ▸ h16) rfl
        have hsite : NsmDescriptorAt c0.args s.external :=
          ⟨table, fd, 2, lookup, named.symm, target⟩
        have hes : es = [] := Contracts.Reply.ioctl_reply_events inv hsite hran16 complete
        refine ⟨hes, fun c hc => ?_, fun _ => ⟨c0, hcall0, hnr16⟩⟩
        obtain rfl := Option.some.inj (hc.symm.trans hcall0)
        exact .inl hnr16
      · -- getrandom (nr = 318)
        have hnr318 : c0.nr = 318 := by rw [hnr0, hpEntry, h318]; rfl
        have hran318 : Syscalls.execute s.external 318 c0.args answers (Engine.cpuInfo P) = .ok r := by
          simpa [h318, c0, hpEntry] using ran
        have hes : es = [] := Contracts.Reply.getrandom_reply_events inv hran318 complete
        have hlog : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
          obtain ⟨tasks, _, v, hout⟩ := Files.getrandom_dispatch_processes hran318
          have hquiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false :=
            fun t ht => inv.endpoint.pid1Quiet.not_pending (by simpa [KernelData.task?, tasks] using ht)
          have hval := (Cleanup.completed_reply_value hout hquiet complete).2.2.2
          exact hval.trans (getrandom_dispatch_nsmRequests hran318)
        refine ⟨hes, fun c hc => ?_, fun hne => (hne hlog).elim⟩
        obtain rfl := Option.some.inj (hc.symm.trans hcall0)
        exact .inr hnr318
  · -- `d = .resume pid1 answers` is impossible because `task.phase = .syscall entry`!
    have clear : ∀ v, s.external.task? pid1 = some v → ∀ en wt, v.phase ≠ .blocked en wt := by
      intro v hv _ _
      obtain rfl := Option.some.inj (hv.symm.trans found)
      rw [phase]; intro h; cases h
    rw [VM.engine_resume_notBlocked pid1 answers clear] at step; cases step

theorem attest_census_of_region
    (coverage : CallSetup.GateTransferCoverage)
    (onlyStart : Receive.Pid1OnlyStartEntersMain)
    (replyFrame : Receive.Pid1ReplyFrame) (resumeFrame : Receive.Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    (visibleKept : Receive.Pid1VisibleKept) (machine : Receive.ReachedMachineInv) :
    AttestSiteSteps MachineInv :=
  attest_census_of_completions
    (attest_completions_of_region coverage onlyStart replyFrame resumeFrame
      liveFrames retAligned visibleKept machine)

end ProvableZdr.Gate.Proof
