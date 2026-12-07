import ProvableZdr.Gate.Proof.Machine.Extra.ChildPostReply
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitFrame
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPark
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackStep

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

theorem track_child_reply {h s w u answers es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h)
    (old : ChildTrack rules h s) (other : tid ≠ pid1) (call : KernelData.PendingSyscall s.external tid)
    (step : Engine.step P s (.reply answers) = .next u es)
    (advance : ∀ {pre f tail p ph v}, Birth pre f tid p →
      Invariant installed pre f.before v → MachineInv f.before →
      Engine.step P f.before f.decision = .next f.after f.events → Walk rules tid p f.after tail ph s →
      ∃ next, Changes tid ph ⟨s,.reply answers,u,es⟩ next ∧ Holds rules tid p next u) :
    ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  apply track_child_event (d := .reply answers) inv mi machines past old other
    (TaskBound.of_domain inv.endpoint.refined.lifetime.domain tid call.task other (Option.get_mem call.present))
    (fun _ eq => nomatch eq) _ step advance
  intro c seen
  obtain ⟨actual,_,_,_,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply answers,u,es⟩) rfl seen
  exact Option.some.inj (actual.selected.symm.trans call.selected)

/-- Only setup can hold one of the pre-exec calls outside the reporter's
three wrappers. Pending entries expose the real low 32 bits of RAX. -/
theorem setup_of_pending {s tid p ph n} (held : Holds rules tid p ph s)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = BitVec.ofNat 64 n)
    (small : n < 2^32) (other : ∀ w ∈ failWrappers, w.nr ≠ n)
    (gate : childExecutable s tid ≠ some 4) : ∃ j, ph = .setup j := by
  let r : Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have saved : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  cases ph with
  | setup j => exact ⟨j,rfl⟩
  | reporter j =>
    rcases held.1.1.1 r saved with ⟨bad,_⟩ | ⟨w,mem,_,_,_,⟨bad,_⟩ | ⟨_,_,nr⟩⟩
    · cases bad
    · cases bad
    · have low := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.low32_of_number) small number
      exact (other w mem (nr.symm.trans low)).elim
  | engine => exact (gate held.2).elim
  | retired => cases held.2.symm.trans (Option.get_mem call.present)
  | engineExit | loaderDeath | killed | reporterExit => cases held.2.symm.trans saved

/-- A child's dup2 reply extends its actual fork walk, including failed
duplication and fatal default signal delivery at the syscall return. -/
theorem track_dup_reply {h s w u answers es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h)
    (old : ChildTrack rules h s) (other : tid ≠ pid1) {call : KernelData.PendingSyscall s.external tid}
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 33)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    have allowed := (mi.childCalls.engine.pending tid other call engine).1.allowed
    rw [nr] at allowed
    exact (by decide : 33 ∉ Llama2c.allowedNumbers) allowed
  apply track_child_reply inv mi machines past old other call step
  intro pre f tail p ph v birth before mf ran walk
  obtain ⟨j,rfl⟩ := setup_of_pending walk.last call (n := 33) nr (by decide) (by decide) gate
  rcases dup_reply mi walk.last (birth.statusFd_bounds before mf ran).1 pending nr step with
    ⟨n,held,change,_⟩ | ⟨dead,_⟩
  · exact ⟨.setup n,change,held⟩
  · exact ⟨.killed,trivial,dead⟩

/-- At a saved call the measured wrapper table identifies the only number
that can return to 0x400192. This excludes the dup row for a different call. -/
theorem return_ne_dup {entry : SyscallEntry} (measured : ChildWrapperEntry entry)
    (other : (Engine.syscallNumber entry.context).toNat ≠ 33) : entry.returnPoint.rip.toNat ≠ 0x400192 := by
  intro pc
  obtain ⟨issue,ip,row⟩ := measured.row
  have onlyDup : ∀ row ∈ Coverage.syscallRows, (BitVec.add (BitVec.ofNat 64 row.1) 2).toNat = 0x400192 → row.2 = 33 :=
    by decide +kernel
  apply other (onlyDup _ row ?_)
  change (BitVec.add (BitVec.ofNat 64 issue.toNat) 2).toNat = 0x400192
  rw [show BitVec.ofNat 64 issue.toNat = issue by simp,←ip]
  exact pc

theorem dupNumber_of_other_pending {s tid} (call : KernelData.PendingSyscall s.external tid)
    (measured : ChildWrapperEntry call.entry) (other : (Engine.syscallNumber call.entry.context).toNat ≠ 33) :
    DupNumber s tid := by
  let r : Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have saved : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  intro next atTask where_
  cases Option.some.inj (saved.symm.trans atTask)
  rcases where_ with ⟨bad,_⟩ | ⟨_,pc⟩
  · cases bad
  · exact (return_ne_dup measured other pc).elim

private theorem track_returning_post {h s w u answers es tid} (svc : ChildService) (family : svc.region = .post)
    (inv : Invariant installed h s w) (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before)
    (past : PriorTransfers h) (old : ChildTrack rules h s) (other : tid ≠ pid1)
    {call : KernelData.PendingSyscall s.external tid} (pending : s.external.pendingSyscall? tid = some call)
    (number : (Engine.syscallNumber call.entry.context).toNat = svc.wrapper.nr)
    (handler : ∀ {result}, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result →
      ∃ v, result.outcome = .returns v ∧ ReturnFrame s.external result.kernel ∧ Files.DeliveryReady result.kernel ∧
        Procs.TaskLeaders result.kernel)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have distinct : svc.wrapper.nr ∉ Llama2c.allowedNumbers ∧ svc.wrapper.nr ≠ 33 ∧
      ∀ w ∈ failWrappers, w.nr ≠ svc.wrapper.nr := by cases svc <;> first | decide | contradiction
  have gate : childExecutable s tid ≠ some 4 := fun engine =>
    distinct.1 (number ▸ (mi.childCalls.engine.pending tid other call engine).1.allowed)
  have dup := dupNumber_of_other_pending call (mi.childCalls.gate.pending tid other call gate) (fun eq => distinct.2.1 (number.symm.trans eq))
  apply track_child_reply inv mi machines past old other call step
  intro pre f tail p ph v birth before mf ran walk
  have word : Engine.syscallNumber call.entry.context = BitVec.ofNat 64 svc.wrapper.nr := by rw [←number]; simp
  obtain ⟨j,rfl⟩ := setup_of_pending walk.last call word (by cases svc <;> decide) distinct.2.2 gate
  obtain ⟨stage,ip,ret,mem,slot⟩ := pending_post svc family walk.last dup call number
  subst j
  rcases post_reply svc family mi walk.last pending number ip mem slot handler step with ⟨_,held,_⟩ | ⟨dead,_⟩
  · exact ⟨.setup 3,.inl rfl,held⟩
  · exact ⟨.killed,trivial,dead⟩

/-- After either credential reply the last stack slot identifies the return
instruction in the measured post-dup table. -/
theorem track_credential_reply {h s w u answers es tid} (kind : Syscalls.Setresid.Kind)
    (inv : Invariant installed h s w) (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before)
    (past : PriorTransfers h) (old : ChildTrack rules h s) (other : tid ≠ pid1)
    {call : KernelData.PendingSyscall s.external tid} (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = setresNumber kind)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  apply track_returning_post (credentialService kind) (by cases kind <;> rfl) inv mi machines past old other pending
    (by rw [nr]; cases kind <;> rfl) _ step
  intro result raw
  rw [nr] at raw
  obtain ⟨v,out,effect⟩ := credentials_dispatch kind mi.pid1.noKvm call raw
  exact Exists.intro v (And.intro out (credentials_frame mi call effect))

/-- A pending prlimit64 with no output pointer and a readable input pair only
updates process limits. The prior walk supplies the actual return slot. -/
theorem track_limit_reply {h s w u answers es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h)
    (old : ChildTrack rules h s) (other : tid ≠ pid1) {call : KernelData.PendingSyscall s.external tid}
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 302)
    (zero : (Engine.syscallArguments call.entry.context).arg4 = 0)
    (readable : (Engine.syscallArguments call.entry.context).arg3 ≠ 0 →
      VM.AccessOk s.external .read (Engine.syscallArguments call.entry.context).arg3.toNat 16)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  apply track_returning_post .limit rfl inv mi machines past old other pending (by rw [nr]; rfl) _ step
  intro result raw
  rw [nr] at raw
  exact limit_dispatch (raw := Engine.syscallArguments call.entry.context) mi zero readable raw

/-- A saved reporter syscall is outside both the dup2 site and the
post-dup wrappers. The setup phase cannot own this task's physical entry. -/
theorem reporter_of_saved {s tid p ph n} (held : Holds rules tid p ph s) {entry : SyscallEntry}
    (saved : taskResume? s tid = some ⟨true,entry.returnPoint.rip.toNat,entry.context⟩)
    (off : entry.returnPoint.rip.toNat ≠ 0x400192) (number : Engine.syscallNumber entry.context = BitVec.ofNat 64 n)
    (small : n < 2^32) (other : ∀ w ∈ postWrappers, w.nr ≠ n) (gate : childExecutable s tid ≠ some 4) :
    ∃ j, ph = .reporter j := by
  cases ph with
  | reporter j => exact ⟨j,rfl⟩
  | setup j =>
    rcases held.1.1 _ saved with ⟨bad,_⟩ | ⟨_,_,_,pc,_⟩ | ⟨_,region⟩
    · cases bad
    · exact (off pc).elim
    · rcases region with ⟨bad,_⟩ | ⟨w,mem,_,_,_,⟨bad,_⟩ | ⟨_,_,nr⟩⟩
      · cases bad
      · cases bad
      · have low := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.low32_of_number) small number
        exact (other w mem (nr.symm.trans low)).elim
  | engine => exact (gate held.2).elim
  | retired => simp [taskResume?,held.2] at saved
  | engineExit | loaderDeath | killed | reporterExit => cases held.2.symm.trans saved

theorem track_pause_reply {h s w u answers es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h)
    (old : ChildTrack rules h s) (other : tid ≠ pid1) {call : KernelData.PendingSyscall s.external tid}
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 34)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    have allowed := (mi.childCalls.engine.pending tid other call engine).1.allowed
    rw [nr] at allowed
    exact (by decide : 34 ∉ Llama2c.allowedNumbers) allowed
  have off := return_ne_dup (mi.childCalls.gate.pending tid other call gate) (by rw [nr]; decide)
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  apply track_child_reply inv mi machines past old other call step
  intro pre f tail p ph v birth before mf ran walk
  obtain ⟨j,rfl⟩ := reporter_of_saved (n := 34) walk.last saved off nr (by decide) (by decide) gate
  exact ⟨.reporter j,rfl,(pause_reply_row walk.last mi pending nr step).1⟩

/-- Dispatch the returning setup calls and the blocking pause handled by
the child-track preservation lemmas above. -/
theorem track_setup_reply {h s w u answers es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h)
    (old : ChildTrack rules h s) (other : tid ≠ pid1) {call : KernelData.PendingSyscall s.external tid}
    (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context ∈ ([33,117,119,34] : List (BitVec 64)))
    (step : Engine.step P s (.reply answers) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at number
  rcases number with dup | uid | gid | pause
  · exact track_dup_reply inv mi machines past old other pending dup step
  · exact track_credential_reply .user inv mi machines past old other pending uid step
  · exact track_credential_reply .group inv mi machines past old other pending gid step
  · exact track_pause_reply inv mi machines past old other pending pause step

end ProvableZdr.Gate.Proof.Extra.ChildTrack
