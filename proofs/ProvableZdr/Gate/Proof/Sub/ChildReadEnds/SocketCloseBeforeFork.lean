import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketClose
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupLow
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Sub.Kept Sub.Pid1FdSources Sub.Pid1OpenSites

/-- Only descriptor 1 of PID 1 can resolve to a socket. -/
private theorem socket_slot_one {s : KernelState} {fd id file sid}
    («slots» : Pid1FdsSlots s) (slot : descriptorId s pid1 fd = some id)
    (opened : s.external.openFiles.openFiles.get? id = some file)
    (socket : file.target = .socket sid) : fd = 1 := by
  have held : descriptorFile? s pid1 fd = some file := by
    have lookup := congrArg (fun oid : Option OpenFileId => oid.bind s.external.openFiles.openFiles.get?) slot
    simpa [descriptorId, descriptorFile?, Option.bind_assoc] using lookup.trans opened
  obtain ⟨nsm, _, model, p3, p4, p5, p6, p7, high⟩ := «slots»
  have small : fd < 8 := Nat.lt_of_not_ge fun large => by
    rw [high fd large] at held
    contradiction
  have casesFd : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ fd = 3 ∨ fd = 4 ∨ fd = 5 ∨ fd = 6 ∨ fd = 7 := by omega
  rcases casesFd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have kind := KernelFrame.slot_target nsm held
    simp [socket] at kind
  · rfl
  · have kind := KernelFrame.slot_target model held
    simp [socket] at kind
  all_goals
    have pipe : ∃ p, file.target = .pipe p := KernelFrame.slot_target (by assumption) held
    simp [socket] at pipe

/-- The ACTIVE store precedes every observed PID-1 fork, including a failed fork. -/
private theorem activated_of_fork {h s w e c} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (mem : e ∈ h) (called : e.call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 57) : Activated h := by
  obtain ⟨pre, tail, cut⟩ := List.append_of_mem mem
  obtain ⟨v, prior⟩ := inv_at inv cut
  have before := src_at src cut
  have saved : ∃ task en, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase en ∧
      (Engine.syscallNumber en.context).toNat = 57 := by
    rcases Contracts.Attempt.call_cases called with ⟨_, d, _⟩ | ⟨_, d⟩
    · obtain ⟨ref, _, num, _⟩ := Contracts.Attempt.call_reply d called
      obtain ⟨_, got, ph⟩ := pendingSyscall_lookup ref
      exact ⟨_, _, pid ▸ got, .inl ph, num.symm.trans nr⟩
    · obtain ⟨_, t, en, wait, got, ph, num, _⟩ := Contracts.Attempt.call_resume d called
      exact ⟨t, en, pid ▸ got, .inr (.inl ⟨wait, ph⟩), num.symm.trans nr⟩
  obtain ⟨t, en, found, carries, num⟩ := saved
  have rows := (complete_row before.machine found carries 0).1
  have only : ∀ row ∈ Coverage.syscallRows, row.2 = 57 → row.1 = 0x400214 := by decide +kernel
  have pc : (Pid1Prov.savedIssueContext en).RIP.toNat = 0x400214 := only _ rows num
  have here : Here e.before (Pid1Prov.savedIssueContext en) := .inr ⟨t, en, found, carries, rfl⟩
  obtain ⟨store, earlier, ran⟩ := activated_on_arm prior before here
    ⟨⟨0x400200, 0x400216, []⟩, by decide, pc ▸ (by decide : 0x400200 ≤ 0x400214),
      pc ▸ (by decide : 0x400214 ≤ 0x400216), List.nil_prefix⟩
  exact ⟨store, cut ▸ List.mem_append_left _ earlier, ran⟩

/-- A pending socket close rules out every earlier PID-1 fork observation. -/
theorem noForkAtSocketClose {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 3)
    {id file sid} (slot : descriptorId s pid1 ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some id)
    (opened : s.external.openFiles.openFiles.get? id = some file) (socket : file.target = .socket sid)
    {e c} (mem : e ∈ h) (called : e.call = some c) (pid : c.tid = pid1) (fork : c.nr = 57) : False := by
  have active := activated_of_fork inv src mem called pid fork
  have bss : BssFdStepSrc := SlotLoose.bssFdSlotsStep_of_spill_src Pid1Prov.outputSpill
  have agree : SourceAgreement := fun prior old => Sub.Pid1Table.ledgerAgrees_of_history prior old.prefixMachine
  have earlier : EarlierLow h := fun _ prior old act => activated_held_of_agreement agree bss prior old act
  have bound := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CleanupLow
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.close_after_activation_of_agreement) agree bss inv src active earlier call nr
  rw [socket_slot_one src.machine.fds.1 slot opened socket] at bound
  contradiction

theorem lastSocketCloseBeforeFork_of_source {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 3) :
    let fd := ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
    ∀ id file sid, descriptorId s pid1 fd = some id →
      s.external.openFiles.openFiles.get? id = some file → file.target = .socket sid →
      (∀ n, descriptorId s pid1 n = some id → n = fd) → AttemptPriorForksFail h := by
  dsimp only
  intro id file sid slot opened socket _ e mem c called pid fork
  exact (noForkAtSocketClose inv src call nr slot opened socket mem called pid fork).elim

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
