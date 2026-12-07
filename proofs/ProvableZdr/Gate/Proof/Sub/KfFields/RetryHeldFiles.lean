import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryRelease

namespace ProvableZdr.Gate.Proof.Sub.KfFields.RetryHeldFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame LinuxUser.Syscalls Walk

private def Present (file : OpenFileId) (k : KernelData) := (k.openFiles.openFiles.get? file).isSome = true

private instance (file : OpenFileId) : RetryWalk.BodyProperty (Present file) where
  tables h _ _ _ _ _ _ opened _ := (opened file).trans h
  task h _ _ _ _ _ := h
  stores h st := by cases Procs.MemoryFrame.of_stores st; exact h
  queue _ _ h := h
  fatal {k} pid proc status members h := by
    have frame := congrArg KernelData.openFiles (Stored.groupExit k pid proc status members).fields
    change (VM.startGroupExitMembers k pid proc status members).openFiles = k.openFiles at frame
    simpa only [Present,frame] using h
  reap _ _ _ h := h
  grow _ h := by unfold StackGrowth.grow; split <;> exact h

/-- A checked release keeps any other file which a task still holds. The resource
sweep erases the closing file and may update epoll payloads at surviving keys. -/
private theorem one_file {k u : KernelData} {closing events fd} (free : VM.NoKvm k)
    (sockets : OnlyVsockSockets k) (held : k.openFileHeld fd = true) (old : Present fd k)
    (release : k.releaseOpenFileCheckedE closing = .ok (u,events)) : Present fd u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok release
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact old
  · rename_i unused
    have kept := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorEntry
      ProvableZdr.Gate.Proof.KernelFrame.EntriesKept.released_present) free (closing := closing) (id := fd)
      (fun eq => unused (eq ▸ held)) old
    split
    all_goals exact kept

private def WaitLive (fd : OpenFileId) (k : KernelData) : Prop :=
  VM.NoKvm k ∧ OnlyVsockSockets k ∧ ∀ id t e w, k.task? id = some t → t.phase = .blocked e w →
    fd ∈ w.references → Present fd k

private theorem release_many {k u : KernelData} {fd ids events} (old : WaitLive fd k)
    (ran : k.releaseOpenFilesChecked ids = .ok (u,events)) : WaitLive fd u := by
  have one {k u : KernelData} {id ev} (h : WaitLive fd k)
      (release : k.releaseOpenFileCheckedE id = .ok (u,ev)) : WaitLive fd u := by
    have frame := release_checked_storage h.1 h.2.1 release
    refine ⟨frame.free,frame.sockets,?_⟩
    intro i t e w found phase mem
    have before : k.task? i = some t := by simpa only [KernelData.task?,frame.tasks] using found
    exact one_file h.1 h.2.1 (Procs.Retry.held_by_wait before phase mem) (h.2.2 i t e w before phase mem) release
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  exact KernelData.releaseFold_rec (WaitLive fd) old (fun g file v h gap e => by
    subst e
    exact one (u := g.releaseOpenFile file) (ev := KernelData.releaseOutputs g (g.releaseOpenFile file)) h
      (KernelData.releaseOpenFileCheckedE_of_gap gap)) fold

private theorem raw {g m : KernelData} {tid t e wait fd} (start : RetryWalk.State (Present fd) g)
    (gate : GateWait wait) (row : g.task? tid = some t) (trace : Resume.RetryTrace g m tid t e wait) :
    WaitLive fd m := by
  obtain @⟨body,c,last,out,committed,events,pick,src,ran,rec,release⟩ := trace
  have current : RetryWalk.State (Present fd) {g with current := some tid} :=
    ⟨start.1,⟨start.2.1.root,start.2.1.init,start.2.1.actions⟩,⟨start.2.2.1.files,start.2.2.1.vms⟩,start.2.2.2⟩
  have st : RetryWalk.State (Present fd) c.kernel := by
    rw [src]
    exact (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk.setTask)
      current row rfl {t with phase := .syscall e} rfl
  have kept := RetryWalk.chosen gate pick st ran
  have committedRows : Present fd committed ∧ VM.NoKvm committed ∧ OnlyVsockSockets committed := by
    cases rec <;> exact ⟨kept.1,⟨kept.2.2.1.files,kept.2.2.1.vms⟩,kept.2.2.2⟩
  let final := {committed with current := Resume.restoredSelection g committed out}
  exact release_many (k := final) ⟨⟨committedRows.2.1.files,committedRows.2.1.vms⟩,committedRows.2.2,
    fun _ _ _ _ _ _ _ => committedRows.1⟩ release

private theorem completed {fd tid c last value} (start : RetryWalk.State (Present fd) c.kernel)
    (waits : ∀ t e w, c.kernel.task? tid = some t → t.phase = .blocked e w → GateWait w)
    (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .ok (value,last)) :
    WaitLive fd last.kernel := by
  unfold withDriverReleaseOnCompletion at ran
  have tail := Transfers.run_get_bind ran
  split at tail
  rotate_left
  · cases tail
  obtain ⟨_,mid,act,tail⟩ := run_bind_ok tail
  obtain ⟨t,e,w,found,phase,_,_,trace⟩ := Resume.resumeStep_trace start.2.1 start.2.2.2 waits act
  have h := raw start (waits _ _ _ found phase) found trace
  have tail := Transfers.run_get_bind tail
  split at tail
  · obtain ⟨_,next,sweep,fin⟩ := run_bind_ok tail
    cases fin
    change Kvm.releaseUnheld _ mid = .ok (_,_) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ h.1.allKvmReferenced] at sweep
    cases sweep; exact h
  · cases tail; exact h

/-- Every file present before a retry still resolves when any surviving blocked
task references it. This includes files held exclusively by a wait. -/
theorem present_of_blocked {s u tid answers es fd} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es)
    (old : (s.external.openFiles.openFiles.get? fd).isSome = true)
    {id t e w} (found : u.external.task? id = some t) (phase : t.phase = .blocked e w) (held : fd ∈ w.references) :
    (u.external.openFiles.openFiles.get? fd).isSome = true := by
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,last,body,eq⟩ := Resume.run_value ran
  suffices h : WaitLive fd r.kernel from h.2.2 _ _ _ _ found phase held
  rw [eq]
  unfold Syscalls.resume at body
  apply stack_retries (Q := fun _ k => WaitLive fd k) _ body
  intro c last v grows action
  obtain ⟨_,facts⟩ := mi.procs
  have start := grows.induct_state (A := RetryWalk.State (Present fd))
    ⟨old, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩ (by
      intro k i a n reg bound prev
      unfold StackGrowth.grow; split <;> exact ⟨prev.1,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,
        ⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩)
  exact completed start ((facts.waits.of_tasks grows.quiet.tasks) tid) action

end ProvableZdr.Gate.Proof.Sub.KfFields.RetryHeldFiles
