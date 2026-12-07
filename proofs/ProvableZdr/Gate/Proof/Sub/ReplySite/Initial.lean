import ProvableZdr.Gate.Proof.Sub.ReplySite.Coverage
import ProvableZdr.Gate.Contracts.Reply.SleepEvents
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult
import ProvableZdr.Gate.Proof.WriteReleaseSleep

namespace ProvableZdr.Gate.Proof.Sub.ReplySite
open Spec Spec.Gate LinuxUser Contracts.Wire

open LinuxUser.Syscalls

/-- Both outcomes keep the NSM log through stack growth and syscall completion. -/
private theorem initial_log {s u answers es c} (mi : MachineInv s)
    (ran : Engine.step P s (.reply answers) = .next u es)
    (hc : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 230) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  obtain ⟨t0, caller, cur, pend, ct, cnr, _⟩ := SealSite.call_reply hc
  rw [pid] at ct
  subst ct
  cases KernelFrame.reply mi ran with
  | @syscall t call r pending handler _ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    obtain ⟨curT, _, _⟩ := pendingSyscall_lookup call
    rw [cur] at curT
    cases Option.some.inj curT
    rw [pend] at pending
    cases Option.some.inj pending
    have raw : Engine.syscallNumber caller.entry.context = 230 := BitVec.eq_of_toNat_eq (cnr.symm.trans nr)
    rw [raw] at handler
    have route : catalog.lookup 230 = some (fun args => growingStacks (Time.Nanosleep.execute (.decode args))) := rfl
    apply (congrArg (fun k : KernelData => k.drivers.nsmRequests) stored.fields).trans
    obtain ⟨last, body, _, _, _⟩ := Cleanup.OpenEvents.dispatch_outcome_release route handler
    have shape := KernelFrame.stack_retries (Q := fun out _ => (∃ v, out = .returns v) ∨ out = .blocked)
      (fun _ run => SealSite.sleep_run_shape _ run) body
    rcases shape with ⟨v, returned⟩ | blocked
    · have growth := Extra.KernelStop.catalog_return_growth route mi.pid1.noKvm
        (fun run => (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReturn
          ProvableZdr.Gate.Proof.Extra.KernelStop.sleep_return_kernel) _ run) handler returned
      have log := congrArg (fun k : KernelData => k.drivers.nsmRequests) (Extra.KernelStop.CopyGrowth.kernel_after_growth growth)
      exact log
    · obtain ⟨grown, _, growth, fields, _, _⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReply
        ProvableZdr.Gate.Proof.Extra.KernelStop.sleep_handler_rows) caller handler blocked
      have sleepLog := congrArg (fun k : KernelData => k.drivers.nsmRequests) fields
      have grownLog := congrArg (fun k : KernelData => k.drivers.nsmRequests) (Extra.KernelStop.CopyGrowth.kernel_after_growth growth)
      exact sleepLog.trans grownLog
  | exit _ current found phase | start current found phase =>
    obtain ⟨curT, foundT, phT⟩ := pendingSyscall_lookup caller
    rw [curT] at current
    cases Option.some.inj current
    rw [foundT] at found
    cases Option.some.inj found
    rw [phT] at phase
    cases phase

/-- Arming the clock emits no event. An emitting initial handler step must have
returned a negative errno, even when the user timespec was well formed. -/
theorem initial_result {h s w answers u es c} (inv : Invariant installed h s w)
    (ran : Engine.step P s (.reply answers) = .next u es) (emit : Emitting h s (.reply answers))
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 230) :
    es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ ∃ n, c.result = some n ∧ n < 0 := by
  have mi := reached_machineInv inv
  obtain ⟨r, dispatch, complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process ran call pid
  rw [nr] at dispatch
  have empty := Contracts.Reply.sleep_reply_events inv dispatch complete
  have log := initial_log mi ran call pid nr
  refine ⟨empty, log, ?_⟩
  cases result : c.result with
  | some n => exact ⟨n, rfl, SealSite.reply_sleep_result mi ran call pid nr result⟩
  | none =>
    subst es
    have record : c = ⟨pid1, 230, c.args, none⟩ := by cases c; simp_all
    have silent := release_sleep_arm_silent (h := h) (call.trans (congrArg some record)) log
    have emits : ¬ NoEmission h s (.reply answers) u [] := by simpa only [Emitting, ran] using emit
    exact (emits silent).elim

/-- The remaining handler effect at REP has a negative return, empty events and an unchanged NSM log. -/
def ErrorReply : Prop :=
  ∀ {h s w answers u c n}, Invariant installed h s w → siteAt h s = .reply →
    Engine.step P s (.reply answers) = .next u [] → Emitting h s (.reply answers) →
    (Edge.mk s (.reply answers) u []).call = some c → c.tid = pid1 → c.nr = 230 →
    c.result = some n → n < 0 → u.external.drivers.nsmRequests = s.external.drivers.nsmRequests →
    DecisionCoverage h s w (.reply answers) (SendCall h w)

theorem sleep_reply (error : ErrorReply) : SleepReply := by
  intro h s w answers u es c inv owner ran emit call pid nr
  obtain ⟨rfl, log, n, result, neg⟩ := initial_result inv ran emit call pid nr
  exact error inv owner ran emit call pid nr result neg log

end ProvableZdr.Gate.Proof.Sub.ReplySite
