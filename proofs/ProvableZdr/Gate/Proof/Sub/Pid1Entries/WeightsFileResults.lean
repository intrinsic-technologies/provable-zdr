import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsOutcomes
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.Seal

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files CallSetup

/-- A valid regular-file descriptor makes the final model close return zero. -/
theorem closeFile7_zero {h s w answers u es c f} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 3)
    (opened : (Edge.mk s (.reply answers) u es).callFile c = some f) (target : f.target = .file 7) :
    c.result = some 0 ∧ u.regValue .rax = 0 := by
  have cur : s.external.current = some pid1 := (Files.actor_of_call seen).trans (congrArg some pid)
  change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = some f at opened
  rw [pid] at opened
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at opened
  obtain ⟨task, found, tab, fileTab, ent, desc, ofd⟩ := opened
  have curTask : s.external.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
  have curTab : s.external.currentFileTable? = some tab := by simp [KernelData.currentFileTable?, curTask, fileTab]
  have quiet : ∀ ent', tab.descriptors.get? (c.args.arg1.setWidth 32).toNat = some ent' →
      (s.external.openFiles.openFiles.get? ent'.openFileId).isSome = true ∧
      VM.QuietCloseFile (s.external.modifyFileTable task.fileTable (·.erase (c.args.arg1.setWidth 32).toNat))
        ent'.openFileId := by
    intro en eq
    obtain rfl := Option.some.inj (desc.symm.trans eq)
    refine ⟨by rw [ofd]; rfl, ?_⟩
    constructor <;> intro file hget _ bad <;>
      (simp only [KernelData.modifyFileTable] at hget; rw [ofd] at hget; cases hget; rw [target] at bad; cases bad)
  obtain ⟨r, ran, complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
  rw [nr] at ran
  rcases VM.close_every (cpu := Engine.cpuInfo P) s.external c.args answers task tab curTask curTab
      quiet inv.endpoint.noKvm with ⟨_, bad⟩ | ⟨v, k, how, eq⟩
  · change Syscalls.execute s.external Close.number c.args answers (Engine.cpuInfo P) = .ok r at ran
    rw [ran] at bad
    contradiction
  · obtain rfl := Except.ok.inj (eq.symm.trans ran)
    have zero : v = 0 := by
      cases how with
      | badf which absent =>
        obtain rfl := Option.some.inj (curTab.symm.trans which)
        exact absurd (ofd.symm.trans (absent ent desc)) (by simp)
      | closed => rfl
    subst zero
    have tasks := (how.kept inv.endpoint.noKvm).2.1
    obtain ⟨user, rax, _, _⟩ := Cleanup.completed_reply_value (v := 0) rfl (fun t atTask =>
      inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?, tasks] using atTask)) complete
    exact ⟨Cleanup.observed_completed_result seen (pid ▸ user) rax, rax⟩

/-- The pending final close installs the READY result under the writing session's actual keys.
All gate bytes, including both session key slots, survive the reply. -/
theorem closeReply {h s w answers u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) (site : siteAt h s = .weights)
    (pending : Receive.WeightsClosePending h s) :
    Control.selected u ∧ u.RIP = 0x400234 ∧ u.regValue .rax = 0 ∧
    (∀ a, Control.gateByte u a = Control.gateByte s a) ∧
    ∃ kw k j, (monAt installed h).session.phase = .writing kw k j ∧
      (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session.phase =
      match sealReady k with | some f => .sending f (.ready k 0) | none => .sending fail .paused := by
  obtain ⟨kw, k, j, fd, opened, task, entry, md, sz, ps, lastChunk, fdBound, target, cur, found,
    syscall, setup, proc, _, fromIssue, nr3, arg1, fdOpen, _, _, _, phase, full⟩ := pending
  obtain ⟨c, seen, pid, cNr, cArgs⟩ := FileAt.reply_call (u := u) (es := es) (answers := answers) cur found syscall
  have gsite : gateSite h s (.reply answers) = .weights := by simp [gateSite, actor, cur, site]
  have nr : c.nr = 3 := by rw [cNr, nr3]; decide
  have fd32 : (c.args.arg1.setWidth 32).toNat = fd := by rw [cArgs, arg1]; simp [BitVec.toNat_ofNat]; omega
  have callFile : (Edge.mk s (.reply answers) u es).callFile c =
      some {opened with offset := j * chunkSize 0 + chunkSize j} := by
    change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = _
    rw [pid, fd32]; exact fdOpen
  obtain ⟨zero, rax⟩ := closeFile7_zero inv step seen pid nr callFile target
  obtain ⟨post, esNil, sel, pc, keep, _⟩ := Receive.weights_close_reply_post machineInv_step inv mi
    step gsite seen pid nr found syscall setup proc fromIssue fdBound (cArgs.symm ▸ arg1) fdOpen target
    lastChunk phase full
  refine ⟨sel, pc, rax, keep, kw, k, j, phase, ?_⟩
  exact weightsCloseOutcome phase (inv.endpoint.memory.sendPending.writing phase) (by subst esNil; rfl)
    (FileAt.nsm_of_post step post) seen pid nr callFile target lastChunk full zero

/-- The authenticated LOAD that introduced the writing phase fixes the reply key size. -/
theorem writingRepSize {h kw k j} (phase : (monAt installed h).session.phase = .writing kw k j) :
    k.rep.size = 16 := by
  obtain ⟨⟨g, pinv, _⟩, _⟩ := Contracts.Reply.monInv_all h
  have writing : Contracts.Reply.cls (Contracts.Reply.cutMon h).session.phase = .writing kw k j := by
    change Contracts.Reply.cls (monAt installed h).session.phase = _
    rw [phase]; rfl
  rcases pinv with done | ⟨cs, _, stage⟩
  · rw [writing] at done; cases done
  rw [writing] at stage
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, opening⟩, _, _⟩ := stage
  exact Sub.Pid1OpenSites.NoChild.openLoad_rep opening

/-- At the model close reply the monitor sends the sealed READY frame for the writing keys. -/
theorem closeReady {h s w answers u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) (site : siteAt h s = .weights)
    (pending : Receive.WeightsClosePending h s) :
    ∃ kw k j f, (monAt installed h).session.phase = .writing kw k j ∧ sealReady k = some f ∧
      (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session.phase = .sending f (.ready k 0) := by
  obtain ⟨_, _, _, _, kw, k, j, writing, result⟩ := closeReply inv mi step site pending
  obtain ⟨f, encrypted⟩ := sealReady_some (writingRepSize writing)
  rw [encrypted] at result
  exact ⟨kw, k, j, f, writing, encrypted, result⟩

/-- A signed failure at the write wrapper's reply immediately installs FAIL. A successful short
write cannot reach this arm because the returned byte count fits within one chunk. -/
theorem writeReplyResult {h s w answers u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) (site : siteAt h s = .weights)
    (pending : Receive.WeightsWritePending h s) :
    u.RIP = 0x400170 ∧ ((u.regValue .rax = 0 ∨ (u.regValue .rax).msb = true) →
    (monAt installed (h ++ [⟨s, .reply answers, u, es⟩])).session.phase = .sending fail .paused) := by
  obtain ⟨kw, k, j, fd, opened, plain, fb, task, entry, md, sz, ps, jBound, fdBound, target,
    writable, plainSize, fbLt, cur, found, syscall, setup, proc, dom, fromIssue, nr1, arg1, arg2,
    arg3, _, plainAt, fdOpen, metadata, fileReady, store, phase, back, bytes⟩ := pending
  obtain ⟨c, seen, pid, cNr, cArgs⟩ := FileAt.reply_call (u := u) (es := es) (answers := answers) cur found syscall
  have gsite : gateSite h s (.reply answers) = .weights := by simp [gateSite, actor, cur, site]
  have nr : c.nr = 1 := by rw [cNr, nr1]; decide
  obtain ⟨post, esNil, sel, pc, _, _, out⟩ := Receive.weights_write_reply_post machineInv_step inv mi
    step gsite seen pid nr found syscall setup proc fromIssue dom jBound plainSize fbLt fdBound
    (cArgs.symm ▸ arg1) (cArgs.symm ▸ arg2) (cArgs.symm ▸ arg3) fdOpen target writable rfl metadata
    fileReady store plainAt phase back bytes
  refine ⟨pc, fun sign => ?_⟩
  have bound : chunkSize j ≤ 1048576 := by unfold chunkSize; split <;> decide
  rcases out with ⟨neg, ne4⟩ | ⟨n, _, _, _, nPos, nLe, rax, _⟩
  · obtain ⟨caller, late, _, _⟩ := pendingSyscall?_of cur found syscall
    have fd32 : (c.args.arg1.setWidth 32).toNat = fd := by rw [cArgs, arg1]; simp [BitVec.toNat_ofNat]; omega
    have callFile : (Edge.mk s (.reply answers) u es).callFile c =
        some {opened with offset := j * chunkSize 0 + fb} := by
      change descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = _
      rw [pid, fd32]; exact fdOpen
    have nz : c.args.arg3 ≠ 0 := by
      rw [cArgs, arg3]
      intro zero
      have val : (BitVec.ofNat 64 (chunkSize j - fb)).toNat = 0 := by rw [zero]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at val
      omega
    have noRetry : (u.regValue .rax).toInt ≠ -4 := by
      intro eq
      apply ne4
      apply BitVec.eq_of_toInt_eq
      rw [eq]; decide
    exact congrArg Session.phase (Receive.write_neg_reply_fields phase (Receive.writing_idle phase)
      (inv.endpoint.memory.sendPending.writing phase) (by subst esNil; rfl) (FileAt.nsm_of_post step post)
      seen pid nr callFile target nz (FileAt.reply_result cur late seen sel) neg noRetry).1
  · rcases sign with zero | sign
    · rw [rax] at zero
      have val := congrArg BitVec.toNat zero
      change n % 2^64 = 0 at val
      omega
    · rw [rax, BitVec.msb_eq_decide] at sign
      simp only [BitVec.toNat_ofNat, decide_eq_true_eq] at sign
      omega

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
