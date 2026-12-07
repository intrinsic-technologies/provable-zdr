import ProvableZdr.Gate.Contracts.Cleanup.Close
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.Proof.Files.Reply
import ProvableZdr.Gate.Proof.Files.CloseHistory
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents
import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsCore

/-! # Boot ledger: PID 1 closes a regular file

`close_file_reply`: the reply to a PID-1 `close` whose descriptor, if present, selects a
regular file returns a value, emits no event and keeps the NSM log. The proof follows the
pipe case of the launch contract (`Sub.HandlerWalks.close_dispatch`), with the regular-file target
in place of the pipe (a regular file is never a socket and is not a KVM object). -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

namespace K2a

private theorem returning_body {k nr args answers cpu r body}
    (route : catalog.lookup nr = some (Handler.returning body))
    (raw : Syscalls.execute k nr args answers cpu = .ok r) :
    ∃ value last, (body args).run ⟨k, answers, [], none, cpu⟩ = .ok (value,last) ∧
      r.outcome = .returns value ∧ r.events = last.events ∧ (VM.NoKvm last.kernel → r.kernel = last.kernel) := by
  obtain ⟨last, ran, events, _, same⟩ := Cleanup.OpenEvents.dispatch_outcome_release route raw
  unfold Handler.returning at ran
  rw [StateT.run_map] at ran
  cases h : (body args).run ⟨k,answers,[],none,cpu⟩ with
  | error err => rw [h] at ran; contradiction
  | ok choice =>
    obtain ⟨v,ctx⟩ := choice
    rw [h] at ran
    obtain ⟨out, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    exact ⟨v, _, rfl, out.symm, events, same⟩

/-- A regular file's release passes the epoll scan check whenever the checked close accepts. -/
private theorem file_ready {k : KernelData} {id f x}
    (atFile : k.openFiles.openFiles.get? id = some f) (target : f.target = .file x)
    (gap : k.watchedReleaseGap? id = none) : VM.QuietCloseFile k id := by
  have held : k.openFileHeld id = k.openFileHeldByDescriptorOrWait id := by
    simp only [Std.TreeMap.get?_eq_getElem?] at atFile
    simp [KernelData.openFileHeld, KernelData.openFileHeldByDriver, KernelData.openFileHeldByKvm,
      KernelData.openFileHeldByVcpuMapping, KernelData.openFileHeldByKvmRun, atFile, target,
      OpenTarget.testKvmObject]
  refine ⟨?_, ?_⟩
  · intro opened found _ isPipe _
    cases Option.some.inj (atFile.symm.trans found)
    rw [target] at isPipe
    cases isPipe
  · intro opened found sid socket
    cases Option.some.inj (atFile.symm.trans found)
    rw [target] at socket
    contradiction

/-- An accepted close of a missing, dangling or regular-file descriptor. -/
theorem close_dispatch_file {k : KernelData} {args answers cpu r} {task : Task}
    (cur : k.currentTask? = some task) (safe : VM.NoKvm k)
    (file : ∀ table entry f, k.currentFileTable? = some table →
      table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry →
      k.openFiles.openFiles.get? entry.openFileId = some f → ∃ x, f.target = .file x)
    (raw : Syscalls.execute k 3 args answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ r.events = [] ∧ VM.CloseOutcome k args v r.kernel := by
  have route : catalog.lookup 3 = some (Handler.returning fun raw => Close.execute (.decode raw)) := rfl
  obtain ⟨v,last,ran,out,events,done_⟩ := returning_body route raw
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  let fd := (args.arg1.setWidth 32).toNat
  change (Close.execute (Close.Arguments.decode args)).run ctx = .ok (v,last) at ran
  rw [Close.execute_eq] at ran
  unfold Close.executeE Close.Arguments.decode at ran
  have one := Transfers.run_get_bind ran
  obtain ⟨table, c1, getTable, cont⟩ := run_bind_ok one
  obtain ⟨rfl, files⟩ := Transfers.run_getFileTable getTable
  obtain ⟨d, c2, desc, tail⟩ := run_bind_ok cont
  have missing (lookup : (descriptorContext? k table fd).run ctx = pure (none,ctx))
      (absent : ∀ entry, table.descriptors.get? fd = some entry → k.openFiles.openFiles.get? entry.openFileId = none) :
      ∃ n, r.outcome = .returns n ∧ r.events = [] ∧ VM.CloseOutcome k args n r.kernel := by
    change (descriptorContext? k table fd).run ctx = .ok (d,c2) at desc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (lookup.symm.trans desc))
    have eq : (Errno.EBADF.result,ctx) = (v,last) := Except.ok.inj tail
    obtain ⟨val, state⟩ := Prod.mk.inj eq
    have same : r.kernel = k := (done_ (state ▸ safe)).trans (congrArg Context.kernel state.symm)
    exact ⟨_, out.trans (congrArg Syscalls.Outcome.returns val.symm), events.trans (congrArg Context.events state.symm),
      same.symm ▸ VM.CloseOutcome.badf files absent⟩
  cases descriptor : table.descriptors.get? fd with
  | none =>
    exact missing (VM.descriptorContext_run_none k table fd ctx descriptor)
      (fun _ slot => by rw [descriptor] at slot; cases slot)
  | some entry =>
    cases opened : k.openFiles.openFiles.get? entry.openFileId with
    | none =>
      exact missing (VM.descriptorContext_run_dangling k table fd entry ctx descriptor opened)
        (fun _ slot => Option.some.inj (descriptor.symm.trans slot) ▸ opened)
    | some f =>
      obtain ⟨x, atFile⟩ := file table entry f files descriptor opened
      have lookup := VM.descriptorContext_run k table fd entry f ctx descriptor opened
      change (descriptorContext? k table fd).run ctx = .ok (d,c2) at desc
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (lookup.symm.trans desc))
      obtain ⟨caller,c3,callerRun,body⟩ := run_bind_ok tail
      obtain ⟨rfl,which⟩ := run_getCurrentTask callerRun
      cases Option.some.inj (cur.symm.trans which)
      dsimp only at body
      split at body
      · obtain ⟨_, _, bad, _⟩ := run_bind_ok body
        cases bad
      · rename_i gap
        let closed := k.modifyFileTable task.fileTable (·.erase fd)
        have noGap : closed.watchedReleaseGap? entry.openFileId = none := by
          cases g : closed.watchedReleaseGap? entry.openFileId with
          | none => rfl
          | some reason => exact (gap reason g).elim
        have q : VM.QuietCloseFile closed entry.openFileId := file_ready (k := closed) opened atFile noGap
        have ready : VM.CloseReady k args := ⟨⟨task, table, cur, files, fun row slot => by
          cases Option.some.inj (descriptor.symm.trans slot)
          exact ⟨by rw [opened]; rfl, q⟩⟩, safe⟩
        rcases VM.close_every_of_ready (cpu := cpu) k args answers ready with ⟨err, stop⟩ | ⟨value,k',how,run⟩
        · change Syscalls.execute k 3 args answers cpu = _ at stop
          rw [raw] at stop
          contradiction
        · cases Except.ok.inj (raw.symm.trans run)
          exact ⟨value, rfl, rfl, how⟩

theorem close_log {k u : KernelData} {args v} (safe : VM.NoKvm k)
    (how : VM.CloseOutcome k args v u) : u.drivers.nsmRequests = k.drivers.nsmRequests := by
  cases how with
  | badf => rfl
  | closed => exact (privconst% ProvableZdr.Gate.Contracts.Cleanup.Close
      ProvableZdr.Gate.Proof.Cleanup.close_log) safe _ _ _

/-- The reply to PID 1's `close` of a regular file (or of no description): it returns, emits no
event and keeps the NSM log. -/
theorem close_file_reply {h s w u es c answers} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 3)
    (file : ∀ f, (Edge.mk s (.reply answers) u es).callFile c = some f → ∃ x, f.target = .file x) :
    ∃ r, Syscalls.execute s.external 3 c.args answers (Engine.cpuInfo P) = .ok r ∧
      Engine.completeSyscall P s pid1 r = .next u es ∧ (∃ v, r.outcome = .returns v) ∧
      es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  obtain ⟨ref, pending, number, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  revert ref pending number args
  rw [who]
  intro p pending number args
  have present : s.external.task? pid1 = some p.task := (Contracts.Attempt.ref_task p).1
  have selected : s.external.current = some pid1 := p.selected
  have current : s.external.currentTask? = some p.task := by simp [KernelData.currentTask?, selected, present]
  obtain ⟨r, ran, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen who
  rw [nr] at ran
  obtain ⟨v, out, events, how⟩ := close_dispatch_file current inv.endpoint.noKvm (args := c.args)
    (by
      intro table entry f tbl slot opened
      apply file f
      have row : s.external.fileTable? p.task.fileTable = some table := by
        simpa [KernelData.currentFileTable?, current] using tbl
      simp only [Edge.callFile, who, descriptorFile?, Option.bind_eq_bind, present, row, slot, opened, Option.bind_some]) ran
  have tasks := (how.kept inv.endpoint.noKvm).2.1
  have same : r.kernel.task? pid1 = s.external.task? pid1 := by simp only [KernelData.task?, tasks]
  obtain ⟨_, _, afterEvents, log⟩ := Cleanup.completed_reply_value out
    (fun t row => inv.endpoint.pid1Quiet.not_pending (same ▸ row)) done_
  exact ⟨r, ran, done_, ⟨v, out⟩, afterEvents.trans events,
    log.trans (close_log inv.endpoint.noKvm how)⟩

end K2a
end ProvableZdr.Gate.Proof.Boot
