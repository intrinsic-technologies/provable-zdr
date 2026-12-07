import ProvableZdr.Gate.Proof.Sub.ChildAssembly.WaitSite
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitStatus
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov
open Sub.Kept Sub.Pid1OpenSites.Launch

local macro "lastWaitFact%" n:ident : term => do
  let full := `ProvableZdr.Gate.Proof.Sub.ChildAssembly.WaitSiteProof ++ n.getId
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Gate.Proof.Sub.ChildAssembly.WaitSite full))

/-- The source part of ChildAssembly.waitSite, generalized to a saved wait at any
site. The issue and the carried entry name the same child because no intervening
edge completes a PID-1 call. Adapted from `ChildAssembly/WaitSite`. -/
theorem waitOperands {h s w task entry} (inv : Invariant installed h s w) (mi : MachineInv s)
    (found : s.external.task? pid1 = some task) (saved : Saved task.phase entry)
    (number : (Engine.syscallNumber entry.context).toNat = 61) :
    ∃ i q tid, Active h i q ∧ q.child = some tid ∧
      (Engine.syscallArguments entry.context).arg1 = BitVec.ofNat 64 tid.val ∧
      (Engine.syscallArguments entry.context).arg3 = 0 := by
  have measured : Coverage.MeasuredEntry entry := by
    rcases saved with ph | ⟨wait, ph⟩
    · exact mi.pid1Ctx.pending found ph
    · exact mi.pid1Ctx.blocked found ph
  obtain ⟨site, ret, regs, _⟩ := measured
  have opts := (regs.wait number).1
  obtain ⟨pre, first, rest, span⟩ :=
    Contracts.Reply.entry_interval inv.reached ⟨task, found, saved⟩
  obtain ⟨v, prior⟩ := inv_split inv span.split
  have siteEq : site = 0x400270 :=
    BitVec.eq_of_toNat_eq (by
      have := (by decide +kernel : ∀ x ∈ Coverage.syscallRows, x.2 = 61 → x.1 = 0x400270) _ regs.row
        number
      simpa using this)
  obtain ⟨ip, record, origin⟩ := span.issuedSaved prior prior.sourceFacts.machine
  have eq : ip = site := (BitVec.add_left_inj (2 : BitVec 64)).mp (origin.symm.trans ret)
  obtain ⟨inputs, run, selected, pc⟩ := parentInstruction_source record
  have atWait : first.before.RIP = 0x400270 := pc.trans (eq.trans siteEq)
  obtain ⟨actual, en, row, phase, issued, _⟩ := stepSpec_of_syscall (pc := 0x400270) (by decide +kernel)
    prior selected atWait (run ▸ span.step)
  have args : Engine.syscallArguments entry.context =
      Engine.syscallArguments (ThreadContext.capture first.before) := by
    obtain ⟨t, hit, pending | ⟨_, blocked⟩⟩ := span.after
    · cases Option.some.inj (row.symm.trans hit)
      cases Task.Phase.syscall.inj (phase.symm.trans pending)
      exact issued.arguments
    · cases Option.some.inj (row.symm.trans hit)
      rw [phase] at blocked
      cases blocked
  obtain ⟨tid, out, rdi⟩ := ChildAssembly.WaitSiteProof.issue_child prior selected atWait
  have quiet : ∀ x ∈ rest, ∀ c, x.call = some c → c.tid = pid1 → c.result = none ∨ c.nr = 62 := by
    intro x mem c call who
    left
    obtain ⟨_, _, _, _, _, result⟩ := (lastWaitFact% call_entry) call who
    obtain ⟨t, hit, ph⟩ := (span.continuous x mem).2
    rw [result]
    rcases ph with ph | ⟨_, ph⟩ <;> simp [Contracts.Attempt.callValue, hit, ph]
  have outH : outstandingChild h = some tid := by
    rw [span.split]
    unfold outstandingChild
    rw [List.foldl_append, List.foldl_cons,
      (lastWaitFact% childAfter_keep) (fun c call _ => by rw [(lastWaitFact% call_none_of_run) run] at call; cases call),
      (lastWaitFact% foldl_keep) rest quiet]
    exact out
  rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor] at outH
  obtain ⟨i, q, act, att, child⟩ : ∃ i q, (monAt installed h).active = some i ∧
      (monAt installed h).attempts[i]? = some q ∧ q.child = some tid := by
    unfold Launch.activeChild at outH
    cases hA : (monAt installed h).active with
    | none => simp [hA] at outH
    | some i =>
      cases hQ : (monAt installed h).attempts[i]? with
      | none => simp [hA, hQ] at outH
      | some q =>
        simp only [hA, hQ, Option.bind_some] at outH
        split at outH
        · cases outH
        · exact ⟨i, q, rfl, hQ, outH⟩
  refine ⟨i, q, tid, ⟨act, att⟩, child, ?_, opts⟩
  rw [args]
  exact rdi

/-- The wait status pointer at all four call sites lies inside the writable BSS. -/
theorem waitStatusBound {h s w task entry} (inv : Invariant installed h s w) (mi : MachineInv s)
    (found : s.external.task? pid1 = some task) (saved : Saved task.phase entry)
    (number : (Engine.syscallNumber entry.context).toNat = 61) :
    HandlerWalks.StatusInBss (Engine.syscallArguments entry.context).arg2 :=
  Extra.KernelStop.wait4_saved_arguments inv mi (Pid1Prov.sourceFrameArchive inv.sourceFacts)
    inv.sourceFacts.extra.transfers ⟨task,found,saved⟩ (BitVec.eq_of_toNat_eq number) (fun args => HandlerWalks.StatusInBss args.arg2)
    (fun source history frames machines on pc _ =>
      (privconst% ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitStatus
        ProvableZdr.Gate.Proof.Sub.HandlerWalks.status_at_issue) source history frames machines on pc)

end ProvableZdr.Gate.Proof.Sub.EmitCuts
