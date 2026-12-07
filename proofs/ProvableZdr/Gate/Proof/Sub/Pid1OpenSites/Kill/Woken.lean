import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.Phase
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.SleepDefs
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Observe
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.SleepResume

/-! # `SleepWoken`: the session collects after the deadline sleep

At the sleep's continuation `0x40384e` with a nonnegative `rax`, `SleepReturn` names the edge `e`
recording PID 1's saved `clock_nanosleep` with that result, and no PID-1 call after it.

* The result is 0, and `e` is the expiry resume (`woken_edge`): a reply to the sleep returns
  only negative errnos (`SealSite.reply_sleep_result`), and a resume of PID 1's blocked call
  numbered 230 is the expiry of its sleep, which returns 0 (`SealSite.resume_sleep_result`),
  emits nothing and keeps the NSM log (`HandlerWalks.sleep_resume_frame`).
* At `e`'s source the session waits to kill and the call sleeps to the attempt's kill deadline
  (`SleepSite`). The phase carries the same deadline (`SealSite.monAt_dlOk`), so the
  monitor's wake at it (`Launch.sleep_woken_outcome`) moves the session to `.collecting`.
* The later edges record no PID-1 call, so they keep the session (`session_tail`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup
open NoChild

/-- The wake at the kill deadline moves a session waiting to kill to collecting. -/
theorem wake_collects {S : Session} {k i ka r} (w : S.phase = .waitingToKill k i ka r) :
    (step S (.wake ka)).phase = .collecting k i r := by
  obtain ⟨life, ph, bytes, actions⟩ := S
  cases w
  simp! only [step, Nat.lt_irrefl, ite_false]
  rfl

/-- Copy of the wait cases of `SealSite.resume_sleep_result`: a blocked PID-1 call numbered 230
waits on a sleep. -/
theorem sleep_wait {h s t entry wait} (mi : MachineInv s) (stop : Extra.KernelStop h s)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (num : (Engine.syscallNumber entry.context).toNat = 230) : ∃ timer, wait = .sleep timer := by
  have args := Extra.KernelStop.pid1WaitArgs stop found phase
  cases wait with
  | sleep timer => exact ⟨timer, rfl⟩
  | socket sk =>
    exfalso
    cases sk <;> (try (rename_i v; cases v)) <;> (try simp only [Extra.KernelStop.ParentWaitArgs] at args) <;>
      first
        | exact absurd ((mi.pid1Ctx.blocked_send_number found phase).symm.trans num) (by decide)
        | exact SealSite.number_ne num args (by decide)
        | exact SealSite.number_ne num args.1 (by decide)
  | _ =>
    exfalso
    (try simp only [Extra.KernelStop.ParentWaitArgs] at args) <;>
      first
        | exact SealSite.number_ne num args (by decide)
        | exact SealSite.number_ne num args.1 (by decide)

/-- A recorded PID-1 call numbered 230 with a nonnegative result returned 0, emitted nothing and
kept the NSM log: it is the expiry resume of the sleep. -/
theorem woken_edge {h w} {e : Edge} {c : Call} {n : Int} (inv : Invariant installed h e.before w)
    (src : SourceFacts h e.before) (ran : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (tid : c.tid = pid1) (nr : c.nr = 230) (res : c.result = some n)
    (nonneg : 0 ≤ n) :
    n = 0 ∧ e.events = [] ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
  rcases e with ⟨b, d, a, es⟩
  dsimp only at inv src ran call ⊢
  cases d with
  | reply answers =>
    have neg := SealSite.reply_sleep_result src.machine ran call tid nr res
    omega
  | resume t0 answers =>
    obtain ⟨t, entry, wait, found, phase, ct, cnr⟩ := SealSite.call_resume call
    rw [tid] at ct
    subst ct
    have num : (Engine.syscallNumber entry.context).toNat = 230 := cnr ▸ nr
    obtain ⟨timer, rfl⟩ := sleep_wait src.machine src.extra.stop found phase num
    obtain ⟨_, quiet, nsm, _⟩ := HandlerWalks.sleep_resume_frame inv src.machine found phase num ran
    exact ⟨SealSite.resume_sleep_result src.machine src.extra.stop ran call tid nr res, quiet, nsm⟩
  | _ => simp [Edge.call] at call

/-- `SleepWoken` at a state with source facts, from the completion behind the sleep's
continuation (`SleepReturn`) and the monitor's stage at the saved sleep (`SleepSite`), both asked
at states with source facts. -/
theorem sleepWoken_at (ret : Launch.SleepReturnAt) (site : Launch.SleepSiteAt) :
    Launch.SleepWokenAt := by
  intro h s w inv src sel pc msb
  obtain ⟨pre, e, tail, v, task, entry, split, before, saved, call, quiet⟩ := ret inv src sel pc
  have srcB : SourceFacts pre e.before := srcBefore src split
  have ran : Engine.step P e.before e.decision = .next e.after e.events :=
    (last_segment (e := e) (split ▸ inv.reached)).1
  obtain ⟨keys, j, k, r, i, q, t, killAt, replyAt, active, phase, time, deadlines, clock, absolute,
    timer⟩ := site before srcB saved
  obtain ⟨zero, events, nsm⟩ := woken_edge before srcB ran call rfl rfl rfl
    (BitVec.toInt_nonneg_of_msb_false msb)
  -- the phase carries the sampled kill deadline
  have dl := (SealSite.monAt_dlOk pre).dl before.endpoint.monitor i q active.1 active.2
  obtain ⟨t0, time0, deadlines0⟩ := SealSite.dl_of_wtk phase dl
  obtain rfl := Option.some.inj (time.symm.trans time0)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (deadlines.symm.trans deadlines0))
  -- the monitor wakes the session at the deadline
  have silent : Launch.Silent pre e _ i q := ⟨⟨call, rfl, active⟩, by rw [events]; rfl, nsm⟩
  have check : Launch.SleepCheck (monAt installed pre) e
      ⟨pid1, 230, Engine.syscallArguments entry.context, some (s.regValue .rax).toInt⟩ q killAt :=
    ⟨⟨keys, j, killAt, replyAt, phase⟩, ⟨t, replyAt, time, deadlines⟩, clock, absolute, timer⟩
  have fed := (Launch.sleep_woken_outcome silent rfl rfl check zero).session_fed
  refine ⟨keys, j, replyAt, ?_⟩
  rw [split, show pre ++ e :: tail = (pre ++ [e]) ++ tail by simp, session_tail _ tail quiet, fed]
  exact wake_collects phase

/-- `SleepWoken` from source facts at every reachable state, the completion behind the sleep's
continuation (`SleepReturn`) and the monitor's stage at the saved sleep (`SleepSite`). -/
theorem sleepWoken_of (facts : Facts) (ret : Launch.SleepReturn) (site : Launch.SleepSite) :
    Launch.SleepWoken := fun inv sel pc msb =>
  sleepWoken_at (fun inv _ => ret inv) (Launch.SleepSite.at site) inv (facts inv) sel pc msb

/-- `KillPhaseAt` with `SleepWoken` discharged. -/
theorem killPhase_at_of_sleep (ret : Launch.SleepReturnAt) (site : Launch.SleepSiteAt) :
    Launch.KillPhaseAt :=
  killPhase_at (sleepWoken_at ret site)

/-- `KillPhase` with `SleepWoken` discharged. -/
theorem killPhase_of_sleep (facts : Facts) (ret : Launch.SleepReturn) (site : Launch.SleepSite) :
    Launch.KillPhase :=
  killPhase_of facts (sleepWoken_of facts ret site)

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
