import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeReadRows
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeGrowthEdges
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkReply
import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateLive
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOthersProof
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeReadDrain
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.KfFields Sub.CatalogFrames

private theorem lift_source {k m u : KernelData} {fd out}
    (grown : SinkRWRows.Grown k m) (row : ReadRow fd m u out) : ReadRow fd k u out := by
  intro id changed
  have same := pbytes_congr grown.pipes id
  obtain ⟨⟨tab, entry, opened, tableRow, slot, file, target⟩, count, tasks⟩ := row id (fun eq => changed (eq.trans same))
  have look : m.task? = k.task? := funext fun tid => by simp [KernelData.task?, grown.tasks]
  refine ⟨⟨tab, entry, opened, ?_, slot, ?_, target⟩, count, tasks.trans grown.tasks⟩
  · simpa only [KernelData.currentFileTable?, KernelData.currentTask?, KernelData.fileTable?,
      look, grown.current, grown.fileTables] using tableRow
  · simpa only [grown.openFiles] using file

private theorem transfer {s : KernelState} {nr : BitVec 64} {raw answers cpu r}
    {body : SysM Outcome} (mi : MachineInv s) (op : ∃ handler, catalog.lookup nr = some handler ∧
      handler raw = growingStacks body)
    (row : ∀ {ctx last : Context} {out}, OnlyVsockSockets ctx.kernel → Files.DeliveryReady ctx.kernel →
      body.run ctx = .ok (out,last) → ReadRow (raw.arg1.setWidth 32).toNat ctx.kernel last.kernel out)
    (ran : Syscalls.execute s.external nr raw answers cpu = .ok r) :
    ReadRow (raw.arg1.setWidth 32).toNat s.external r.kernel r.outcome := by
  obtain ⟨handler, which, eq⟩ := op
  apply SinkReply.dispatch_out which ?_ ?_ ran
  · intro last out run
    rw [eq] at run
    exact ProvableZdr.Gate.Proof.Walk.retry_exit
      (P := fun k => SinkRWRows.Grown s.external k ∧ Files.DeliveryReady k)
      (Q := fun out k => ReadRow (raw.arg1.setWidth 32).toNat s.external k out)
      (fun _ _ _ _ _ _ h => ⟨h.1.grow .., SinkRWRows.ready_grow h.2 ..⟩)
      (fun h accepted => lift_source h.1 (row h.1.sockets h.2 accepted))
      ⟨⟨rfl,rfl,rfl,rfl,rfl,mi.sockets⟩, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions⟩ run
  · intro mid u out before pipes tasks id changed
    obtain ⟨desc, value, prior⟩ := before id (fun eq => changed ((pbytes_congr pipes id).trans eq))
    exact ⟨desc, value, tasks.trans prior⟩

theorem raw_read {s : KernelState} {nr : BitVec 64} {raw answers cpu r} (mi : MachineInv s)
    (num : nr = 0 ∨ nr = 19) (ran : Syscalls.execute s.external nr raw answers cpu = .ok r) :
    ReadRow (raw.arg1.setWidth 32).toNat s.external r.kernel r.outcome := by
  rcases num with rfl | rfl
  · exact transfer mi ⟨_, rfl, rfl⟩ (fun sockets _ run => read _ sockets run) ran
  · exact transfer mi ⟨_, rfl, rfl⟩ (fun sockets ready run => readv _ sockets ready run) ran

/-- A completed read that changed this queue identifies its original descriptor and its recorded positive result. -/
theorem reply {h : List Edge} {s u : KernelState} {w answers es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) {c : Call} {id : PipeId}
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (nr : c.nr = 0 ∨ c.nr = 19)
    (step : Engine.step P s (.reply answers) = .next u es) (changed : Changed id s.external u.external) :
    ∃ file n, (Edge.mk s (.reply answers) u es).callFile c = some file ∧ file.target = .pipe id ∧
      c.result = some n ∧ 0 < n := by
  obtain ⟨ref, pending, number, args, _⟩ := Contracts.Attempt.call_reply rfl seen
  change s.external.pendingSyscall? c.tid = some ref at pending
  have cur : s.external.current = some c.tid := ref.selected
  have allow : Engine.seccompVerdict s.external ref = .allow := by
    simp [Engine.seccompVerdict, src.machine.seccomp c.tid ref.task (Option.get_mem ref.present)]
  simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
    pending, Engine.replySyscall, allow] at step
  cases ran : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
      (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok r =>
    rw [ran] at step
    have stored := KernelFrame.handler_storage_all src.machine ref pending ran step
    have pipes := congrArg KernelData.pipes stored.fields
    change u.external.pipes = r.kernel.pipes at pipes
    have nums : Engine.syscallNumber ref.entry.context = 0 ∨ Engine.syscallNumber ref.entry.context = 19 :=
      nr.imp (fun eq => BitVec.eq_of_toNat_eq (number.symm.trans eq)) (fun eq => BitVec.eq_of_toNat_eq (number.symm.trans eq))
    obtain ⟨⟨table, entry, file, tab, slot, opened, target⟩, ⟨n, pos, bound, out⟩, tasks⟩ :=
      raw_read src.machine nums ran id (fun eq => changed ((pbytes_congr pipes id).trans eq))
    have quiet : ref.task.signalPending = false := by
      by_cases init : c.tid = pid1
      · exact inv.endpoint.pid1Quiet.not_pending (init ▸ (Option.get_mem ref.present))
      · exact KfSigkill.pending_quiet_src KfSigkill.pid1ResumeOthers inv src ref init
    have recorded := (Cleanup.completed_reply_observation seen out (fun task found => by
      have prior : s.external.task? c.tid = some task := by simpa only [KernelData.task?, tasks] using found
      cases Option.some.inj ((Option.get_mem ref.present).symm.trans prior)
      exact quiet) step).1
    refine ⟨file, _, callFile_of_table rfl cur rfl tab (args ▸ slot) opened, target, recorded, ?_⟩
    have sign : (BitVec.ofNat 64 n).toInt = (n : Int) := by
      have nn : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [nn]; omega), nn]
    rw [sign]
    omega

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeReadDrain
