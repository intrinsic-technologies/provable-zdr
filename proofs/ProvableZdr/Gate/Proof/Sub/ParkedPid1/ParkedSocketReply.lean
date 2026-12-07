import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocketExec
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocketExit

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
open Spec Spec.Gate LinuxUser LinuxUserProofs KfSigkill.ConfigFd Extra.KernelStop

private theorem exitReleased {h s tid t work} {u : KernelState} {ch : SessionFd} (src : SourceFacts h s)
    (found : s.external.task? tid = some t) (off : tid ≠ pid1)
    (release : KernelFrame.ExitRelease s.external u.external tid t work)
    (live : ch.live installed s) : (u.external.socket? ch.socket).isSome = true := by
  obtain ⟨v,b,events,growth,rfl,released,_⟩ := release
  let base : KernelData := {v.modifyTask tid (fun t => {t with phase := .exiting {work with stage := .notify}}) with current := none}
  have valid : ReleaseTables base := (releaseGrowth growth (releaseSource src)).frame rfl rfl rfl rfl
  have sameTask : base.task? pid1 = s.external.task? pid1 := by
    change (v.modifyTask tid _).task? pid1 = _
    simp only [task?_modifyTask, off, ite_false]
    exact congrArg (fun ts => ts[pid1]?) growth.quiet.tasks
  have sep (p) (hit : base.task? pid1 = some p) : p.fileTable ≠ t.fileTable := by
    rw [sameTask] at hit
    exact Ne.symm (src.machine.childFds.own tid t p off found hit)
  have fds := (ForkHistory.Pid1FdsEq.releaseDeparted (k := base) sep valid.noKvm valid.protocols released).1
  obtain ⟨desc,f,file,id,_⟩ := live
  obtain ⟨p,was,tab,tabled,ent,slot,key⟩ :
      ∃ p, s.external.task? pid1 = some p ∧ ∃ tab, s.external.fileTable? p.fileTable = some tab ∧
        ∃ ent, tab.descriptors.get? ch.fd = some ent ∧ ent.openFileId = ch.ofd := by
    simpa only [descriptorId, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] using desc
  have tableBase : base.fileTable? p.fileTable = some tab := by
    change v.fileTable? p.fileTable = some tab
    simpa only [KernelData.fileTable?,growth.quiet.tables] using tabled
  have openEq : v.openFiles = s.external.openFiles := by
    apply growth.induct_state (A := fun g => g.openFiles = s.external.openFiles) rfl
    intro _ _ _ _ _ _ old; unfold StackGrowth.grow; split <;> exact old
  have openBase : base.openFiles.openFiles.get? ent.openFileId = some f := by
    change v.openFiles.openFiles.get? ent.openFileId = some f
    rwa [key,openEq]
  obtain ⟨now,row,_,kept⟩ := fds.openForth p tab ch.fd ent f (sameTask.trans was) tableBase slot openBase
  have target := target_of_live id
  exact present_of_file (release_departed_files valid released).tables.files
    ⟨now,key ▸ row,(kept.eq (by simp [target,PlainTarget])).trans target⟩

theorem reply {h s w u answers es ctx} {ch : SessionFd} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (shown : Control.scrubContext s = some ctx) (live : ch.live installed s) :
    (u.external.socket? ch.socket).isSome = true := by
  cases KernelFrame.reply src.machine step with
  | @syscall tid call r _ ran completed _ _ _ _ _ _ _ _ _ _ _ _ stored _ exec group _ =>
    have child : tid ≠ pid1 := by
      rintro rfl
      obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
      simp [Control.scrubContext,found,phase] at shown
    by_cases special : (Engine.syscallNumber call.entry.context).toNat ∈ [59,231]
    · have post : ReleaseResult s.external r.kernel ∧ FilesKept s.external r.kernel := by
        rcases (by simpa using special : _ = 59 ∨ _ = 231) with n | n
        · have nr := BitVec.eq_of_toNat_eq (y := 59#64) n
          exact ⟨execTables src call child nr ran,exec nr⟩
        · have nr := BitVec.eq_of_toNat_eq (y := 231#64) n
          exact ⟨groupTables src call child nr ran,(group nr).files⟩
      have file := file_after_child_call inv src call child ran post.2 live
      have present := post.1.present (u := {s with external := r.kernel}) live file
      have frame := congrArg KernelData.sockets stored.fields
      have sockets : u.external.sockets = r.kernel.sockets := frame
      simpa only [KernelData.socket?,sockets] using present
    · exact ordinary inv src call child special ran completed stored live
  | @exit tid t work r current found phase ran _ _ released notified stored _ _ _ =>
    have child : tid ≠ pid1 := by rintro rfl; simp [Control.scrubContext,found,phase] at shown
    have finish (same : u.external.sockets = s.external.sockets) : (u.external.socket? ch.socket).isSome = true := by
      obtain ⟨_,sock,_,row,_⟩ := live_peer live
      simpa only [KernelData.socket?,same] using (Option.isSome_of_eq_some row)
    cases stage : work.stage with
    | cleanup =>
      obtain ⟨_,_,_,_,body⟩ := Extra.KernelStop.cleanup_outcome (answers := answers) inv src.extra.stop src.machine
        current found phase stage
      apply finish
      have same := congrArg KernelData.sockets stored.fields
      simp only [Syscalls.runOutcome,body] at ran
      cases answers <;> cases ran
      exact same
    | release => exact exitReleased src found child (released stage) live
    | notify =>
      obtain ⟨v,_,_,growth,_,same | same⟩ := notified stage
      all_goals
        apply finish
        rw [same]
        exact ((privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerReply
          ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.retired_sockets) v tid t.process).trans
          ((privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerReply
            ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.grew_sockets) growth)
  | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

end ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
