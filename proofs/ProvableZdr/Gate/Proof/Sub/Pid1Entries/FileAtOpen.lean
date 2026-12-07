import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtLoad
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtReply
import ProvableZdr.Gate.Contracts.Receive.LoadMemcpy
import ProvableZdr.Gate.Contracts.Receive.LoadMonitor
import ProvableZdr.Gate.Proof.Sub.KfFields.PendingCurrent

/-! # The model file at the record point: the creating open

The edges while PID 1's saved entry is LOAD's creating open (`CreateOpenFrame`):

* PID 1 is selected while its call is pending (`PendingCurrent.of_prefix`), so every decision
  other than the reply keeps PID 1's task (`pending_nonreply_frame`) and is idle
  (`idleFrame`): the monitor keeps its creating phase;
* the reply returns to the wrapper's RET `0x4003c8` with PID 1 selected
  (`create_reply_not_eintr`); the monitor feeds `.fileResult (n ≥ 0)` and enters
  `.weights kw keys 0` exactly when the value is non-negative (`create_reply_fields`); the open
  is not a fork or a wait, so no child appears.

That an accepted returned descriptor is the created model file is the premise
`CreateResultFile`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census

/-- `CreateResultFile` with source facts at both ends of the reply. -/
def CreateResultFileSrc : Prop :=
  ∀ {h s w answers u es v c}, Invariant installed h s w → SourceFacts h s →
    Invariant installed (h ++ [⟨s, .reply answers, u, es⟩]) u v →
    SourceFacts (h ++ [⟨s, .reply answers, u, es⟩]) u →
    Engine.step P s (.reply answers) = .next u es → Creating h →
    (Edge.mk s (.reply answers) u es).call = some c → c.tid = pid1 → c.nr = 2 →
    c.args.arg1 = 0x4070ef → c.args.arg2 = 0x800c1 → c.args.arg3 = 0o444 →
    c.result = some (u.regValue .rax).toInt → Control.selected u →
    (u.regValue .rax).toNat ≤ 0x7fffffff → Created u (u.regValue .rax).toNat

/-- The machine invariant at the source of every earlier edge. -/
theorem machines_of {h s} (src : SourceFacts h s) : ∀ x ∈ h, MachineInv x.before := by
  intro x mem
  obtain ⟨pre, tail, split⟩ := List.append_of_mem mem
  exact (src.past split).1.1

/-- The reply to the creating open. -/
theorem create_reply (result : CreateResultFileSrc)
    {h s w answers u es v task entry}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (invU : Invariant installed (h ++ [⟨s, .reply answers, u, es⟩]) u v)
    (srcU : SourceFacts (h ++ [⟨s, .reply answers, u, es⟩]) u) (step : Engine.step P s (.reply answers) = .next u es)
    (cur : s.external.current = some pid1)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
    (ret : entry.returnPoint.rip = 0x4003c8) (entryOk : OpenEntry entry) (creating : Creating h) :
    Control.selected u ∧ u.RIP = 0x4003c8 ∧
      Opened (h ++ [⟨s, .reply answers, u, es⟩]) u (u.regValue .rax) := by
  obtain ⟨nr, a1, a2, a3⟩ := entryOk
  obtain ⟨esNil, selU, uRIP, _, _, _, nsm, _, _⟩ :=
    Receive.create_reply_not_eintr inv src.machine srcU.machine cur found phase nr a1 a2 a3 ret
      step
  refine ⟨selU, uRIP, ?_⟩
  obtain ⟨c, call, pid, cnr, cargs⟩ :=
    reply_call (answers := answers) (u := u) (es := es) cur found phase
  obtain ⟨caller, pending, _, _⟩ := pendingSyscall?_of cur found phase
  have value := reply_result cur pending call selU
  have nr2 : c.nr = 2 := by rw [cnr, nr]; rfl
  have c1 : c.args.arg1 = 0x4070ef := by rw [cargs]; exact a1
  have c2 : c.args.arg2 = 0x800c1 := by rw [cargs]; exact a2
  have c3 : c.args.arg3 = 0o444 := by rw [cargs]; exact a3
  refine ⟨?_, fun kw' keys' j' after => ?_⟩
  · rw [outstandingChild_snoc, noChild_creating inv creating]
    simp [childAfter, call, pid, nr2, value]
  · obtain ⟨kw, keys, phaseH⟩ := creating
    have fields := Receive.create_reply_fields (m := installed) (h := h)
      (e := ⟨s, .reply answers, u, es⟩) phaseH (Receive.creating_idle phaseH)
      (inv.endpoint.memory.sendPending.creating phaseH) (by rw [esNil]; rfl)
      (nsm_silent (e := ⟨s, .reply answers, u, es⟩) nsm) call pid nr2 c2 value
    have sess := fields.1
    change (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session = _ at sess
    rw [sess] at after
    by_cases nonneg : (u.regValue .rax).toInt ≥ 0
    · simp only [nonneg, decide_true, ↓reduceIte] at after
      cases after
      refine ⟨rfl, fun small => ⟨selU, ?_⟩⟩
      exact result inv src invU srcU step ⟨_, _, phaseH⟩ call pid nr2 c1 c2 c3 value selU small
    · simp only [nonneg, decide_false, Bool.false_eq_true, ↓reduceIte] at after
      cases after

/-- `CreateOpenFrameSrc`. -/
theorem createOpenFrame (result : CreateResultFileSrc) : CreateOpenFrameSrc := by
  intro h s w d u es v task entry inv src invU srcU step found phase ret entryOk creating
  have mi := src.machine
  have cur := Sub.KfFields.PendingCurrent.of_prefix inv (machines_of src) found phase
  by_cases reply : ∃ answers, d = .reply answers
  · obtain ⟨answers, rfl⟩ := reply
    exact .inr (create_reply result inv src invU srcU step cur found phase ret entryOk creating)
  · have other : ∀ answers, d ≠ .reply answers := fun answers eq => reply ⟨answers, eq⟩
    obtain ⟨_, same, _⟩ := pending_nonreply_frame cur found phase other step
    have notOwn : ∀ i, d = .run i → ¬ Control.selected s := by
      intro i eq _
      subst eq
      rw [VM.engine_run_pending i cur found phase] at step
      contradiction
    have noCall : (Edge.mk s d u es).call = none := by
      cases d with
      | reply answers => exact (other answers rfl).elim
      | resume tid answers =>
        rw [VM.engine_resume_pending tid answers cur found phase] at step
        contradiction
      | _ => simp [Edge.call]
    have idle := idleFrame inv mi (noChild_creating inv creating) step notOwn noCall
    obtain ⟨kw, keys, phaseH⟩ := creating
    exact .inl ⟨same, kw, keys, by rw [idle.session]; exact phaseH⟩

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
