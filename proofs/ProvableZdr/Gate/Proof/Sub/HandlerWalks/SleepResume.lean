import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Assembly
import ProvableZdr.Gate.Contracts.Reply.ReleaseQuiet

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs
open Pid1OpenSites.Launch

/-- The single clock_nanosleep entry in the measured binary has its RET at 0x40034b. -/
theorem sleep_ret {s : KernelState} {t entry timer} (mi : MachineInv s)
    (row : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry (.sleep timer))
    (number : (Engine.syscallNumber entry.context).toNat = 230) : entry.returnPoint.rip = 0x40034b := by
  obtain ⟨pc,ret,regs,_⟩ := mi.pid1Ctx.blocked row phase
  have exactPC : ∀ r ∈ Coverage.syscallRows, r.2 = 230 → r.1 = 0x400349 := by decide
  have position := exactPC _ regs.row number
  rw [ret, BitVec.eq_of_toNat_eq (y := 0x400349) position]
  rfl

/-- An actual timer expiry parks the original wrapper context, changes only the timer and
parent task, and preserves both the low-memory cut and the machine control invariant. -/
theorem sleep_resume_frame {h s w u es answers t entry timer} (inv : Invariant installed h s w)
    (mi : MachineInv s) (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry (.sleep timer))
    (number : (Engine.syscallNumber entry.context).toNat = 230)
    (ran : Engine.step P s (.resume pid1 answers) = .next u es) :
    WrapperFrame h ⟨s,.resume pid1 answers,u,es⟩ ∧ es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (∀ tid, tid ≠ pid1 → u.external.task? tid = s.external.task? tid) ∧
      (∀ pid, u.external.process? pid = s.external.process? pid) := by
  have off := pid1_resume_off_cpu found phase ran
  have ret := sleep_ret mi found phase number
  obtain ⟨packet,_,machine,_,_⟩ := Contracts.Reply.release_wake_control inv rfl found phase off ret number ran
  obtain ⟨time,post,quiet⟩ := Contracts.Reply.release_sleep_kernel inv rfl found phase off ran
  let ctx := entry.complete 0
  have parked : u.external.task? pid1 = some {t with phase := .parked ctx} := by
    simp [post,task?_setTask,ctx]
  have away : u.external.current ≠ some pid1 := by rw [post]; exact off
  refine ⟨⟨⟨fun selected => (away selected.1).elim, fun current => (away current).elim, ?_, ?_⟩,
    fun a lo hi => (packet.gateByte a).trans (inv.endpoint.memory.lowPagesClear a lo hi), machine⟩,
    quiet, packet.nsm, packet.peers, packet.groups⟩
  · intro task after present saved
    cases Option.some.inj (parked.symm.trans present)
    cases Task.Phase.parked.inj saved
    change entry.returnPoint.rip.toNat ∈ wrapperRets
    rw [ret]
    decide
  · intro task en present saved
    cases Option.some.inj (parked.symm.trans present)
    rcases saved with impossible | ⟨_,impossible⟩ <;> cases impossible

/-- The known timer retry, identified by its actual wait and saved entry. -/
def TimerRetry (e : Edge) : Prop :=
  ∃ answers t entry timer, e.decision = .resume pid1 answers ∧ e.before.external.task? pid1 = some t ∧
    t.phase = .blocked entry (.sleep timer) ∧ (Engine.syscallNumber entry.context).toNat = 230

theorem TimerRetry.frame {h s w d u es} (timer : TimerRetry ⟨s,d,u,es⟩)
    (inv : Invariant installed h s w) (mi : MachineInv s) (step : Engine.step P s d = .next u es) :
    WrapperFrame h ⟨s,d,u,es⟩ ∧ es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      (∀ tid, tid ≠ pid1 → u.external.task? tid = s.external.task? tid) ∧
      (∀ pid, u.external.process? pid = s.external.process? pid) := by
  obtain ⟨a,t,en,tm,decision,found,phase,number⟩ := timer
  change d = .resume pid1 a at decision
  subst d
  exact sleep_resume_frame inv mi found phase number step

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
