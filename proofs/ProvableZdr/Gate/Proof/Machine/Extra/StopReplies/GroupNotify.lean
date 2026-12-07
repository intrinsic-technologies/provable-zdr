import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.Held
import ProvableZdr.Gate.Proof.Machine.Extra.NotifyStep
import ProvableZdr.Gate.Proof.Machine.ProcessExitStages

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug Procs

private abbrev retiredWait := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.NotifyStep ProvableZdr.Gate.Proof.Extra.KernelStop.retiredWait)
private structure NotifyStorage (k u : KernelData) : Prop where
  files : u.openFiles = k.openFiles
  pipes : u.pipes = k.pipes
  sockets : u.sockets = k.sockets
  ident : u.nextPidIdentity = k.nextPidIdentity
  spaces : u.spaces = k.spaces
  fs : u.fileSystem = k.fileSystem

private theorem storage (k : KernelData) (tid : Tid) :
    NotifyStorage k (VM.retireExitTask k tid tid.toProcessId) := by
  unfold VM.retireExitTask KernelData.rememberLeader KernelData.retireSignalTarget
  repeat' first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | split | dsimp only [Id.run]

/-- Notification only retains the parent. Reaping may rewrite its wait target,
preserving the saved entry and return arguments of the same wait4. -/
private theorem notify_record {h s u d es tid} (stop : KernelStop h s) (signals : ∀ id t p, u.external.task? id = some t → u.external.process? t.process = some p →
      ∀ i : Signal.Info, i ∈ t.pendingSignals ∨ i ∈ p.sharedPending → Signal.defaultAction i.number ≠ .stop)
    (idle : u.external.current = none) (keep : NotifyStorage s.external u.external)
    (rows : ∀ id t, u.external.task? id = some t → id = pid1 ∧
      ∃ old, s.external.task? id = some old ∧ retiredWait tid old t) :
    KernelStop (h ++ [⟨s,d,u,es⟩]) u := by
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_, by
    simpa only [SocketOwnership, SocketIdsBelowNext, KernelData.socket?, keep.files,keep.sockets] using stop.ownership⟩
  · apply debug_of_saved
    · intro id t row
      obtain ⟨_,old,was,rfl | ⟨e,a,r,phase,rfl⟩⟩ := rows _ _ row
      · exact saved_of_stop stop _ _ was
      · have before := saved_of_stop stop _ _ was
        rw [phase] at before
        exact before
    · intro _ _ _ _ selected; rw [idle] at selected; cases selected
  · intro id t e row saved
    obtain ⟨_,old,was,shape⟩ := rows _ _ row
    have prior : entryOf old.phase = some e := by
      rcases shape with rfl | ⟨_,_,_,phase,rfl⟩
      · exact saved
      · rw [phase]; exact saved
    exact issued_next (stop.issue _ _ _ was prior) _ ⟨_,was,prior⟩ ⟨_,row,saved⟩
  · simpa only [usableFiles,KernelData.pipe?,KernelData.socket?,keep.files,keep.pipes,keep.sockets] using stop.files
  · apply List.all_eq_true.mpr
    rintro ⟨id,t⟩ mem
    have row : u.external.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    obtain ⟨_,old,was,rfl | ⟨_,_,_,_,rfl⟩⟩ := rows _ _ row
    · have prior := List.all_eq_true.mp stop.sockets.1 (id,old) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
      simpa only [keep.files,keep.sockets,keep.ident] using prior
    · rfl
  · simpa only [socketErrors,KernelData.socket?,keep.sockets] using stop.sockets.2
  · intro id t w row held
    obtain ⟨_,old,was,rfl | ⟨e,a,r,phase,rfl⟩⟩ := rows _ _ row
    · simpa only [retainedFile,keep.files] using stop.held _ _ _ was held
    · cases held; intro _ impossible; cases impossible
  · intro id t e w row blocked _
    obtain ⟨rfl,old,was,rfl | ⟨entry,a,r,phase,rfl⟩⟩ := rows _ _ row
    · obtain ⟨args,reset,roles⟩ := stop.blocked _ _ _ _ was blocked (.inl rfl)
      refine ⟨waitArgs_of_space (by simp only [KernelData.space?,keep.spaces]) keep.fs args,?_,roles⟩
      simpa only [resetError,keep.sockets,keep.files] using reset
    · cases blocked
      obtain ⟨args,_,_⟩ := stop.blocked _ _ _ _ was phase (.inl rfl)
      obtain ⟨p,n,status,usage,zero,bounds,child,small,pos,word,_⟩ := args
      refine ⟨⟨p,n,status,usage,zero,bounds,child,small,pos,word,.inr rfl⟩,?_,(fun ne => (ne rfl).elim),fun _ => ⟨n,status,usage⟩⟩
      trivial
  · exact signals
  · intro id t row
    obtain ⟨_,old,was,rfl | ⟨_,_,_,_,rfl⟩⟩ := rows _ _ row
    · exact stop.exitWork _ _ was
    · exact ⟨(stop.exitWork _ _ was).1,fun _ eq => by cases eq⟩

theorem notify_stage {h s} {c last : Context} {child tid task work clear out}
    (active : ExitGroupCall.Active child c.kernel) (held : Held h s c.kernel) (off : tid ≠ pid1)
    (sel : c.kernel.current = some tid) (row : c.kernel.task? tid = some task)
    (stage : work.stage = .notify) (ran : (Exit.advance work clear).run c = .ok (out,last)) : Held h s last.kernel := by
  have facts := active.handler.facts
  obtain ⟨_,status,reported,events,ret,finish⟩ := exit_notify_exact facts off sel row stage ran
  rw [facts.leaders tid task row] at ret finish
  have choices := ret.finish_choices facts active.init active.quiet active.handler.ready.actions off finish
  have pub := ret.publish status reported
  have support {id old} (prior : c.kernel.task? id = some old) (other : tid ≠ id) : id = pid1 := by
    have member {i t} (hit : c.kernel.task? i = some t) := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit)
    rcases facts.domain.task id (member prior) with parent | tracked
    · exact parent
    · exact (other (Option.some.inj ((facts.domain.task tid (member row)).resolve_left off |>.trans tracked.symm))).elim
  have rows (id t) (hit : last.kernel.task? id = some t) : id = pid1 ∧
      ∃ old, c.kernel.task? id = some old ∧ retiredWait tid old t := by
    rcases choices with eq | eq <;> rw [eq] at hit
    · rw [pub.task] at hit
      split at hit
      · contradiction
      · exact ⟨support hit (by assumption),t,hit,.inl rfl⟩
    · obtain ⟨old,was,shape⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.NotifyStep
        ProvableZdr.Gate.Proof.Extra.KernelStop.reaped_row) hit
      rw [pub.task] at was
      split at was
      · contradiction
      · exact ⟨support was (by assumption),old,was,shape⟩
  have apart : tid.toProcessId ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid eq)
  have group : last.kernel.process? .namespaceInit = c.kernel.process? .namespaceInit := by
    rcases choices with eq | eq <;> rw [eq]
    · exact pub.other _ apart
    · letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
      change (Std.TreeMap.erase _ tid.toProcessId).get? ProcessId.namespaceInit = _
      rw [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase,
        ite_eq_right (fun eq => apart (Std.LawfulEqCmp.eq_of_compare eq))]
      exact pub.other _ apart
  have data := storage c.kernel tid
  have keep : NotifyStorage (paused s c.kernel).external (paused s last.kernel).external := by
    rcases choices with eq | eq <;> rw [eq] <;> exact ⟨data.files,data.pipes,data.sockets,data.ident,data.spaces,data.fs⟩
  refine ⟨collapse (m := paused s c.kernel) (a := []) (b := []) (es := []) (fs := [])
    (notify_record held.stop ?_ rfl keep rows),?_⟩
  · intro id t p hit proc i queued
    obtain ⟨rfl,old,prior,shape⟩ := rows id t hit
    rcases shape with rfl | ⟨_,_,_,_,rfl⟩
    all_goals
      have was : c.kernel.process? old.process = some p := by
        rw [facts.leaders _ _ prior]
        change last.kernel.process? old.process = some p at proc
        rw [facts.leaders _ _ prior] at proc
        exact group.symm.trans proc
      exact held.stop.signals _ _ _ prior was i queued
  · intro id t ctx addr hit
    obtain ⟨_,old,prior,rfl | ⟨_,_,_,_,rfl⟩⟩ := rows id t hit
    · exact held.noStart _ _ _ _ prior
    · exact nofun

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
