import ProvableZdr.Gate.Proof.Machine.Extra.ExitNotify
import ProvableZdr.Gate.Proof.Machine.Extra.ExitCleanup

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

private def retiredWait (tid : Tid) (t u : Task) : Prop :=
  t = u ∨ ∃ e a r, t.phase = .blocked e (.child (.pid tid) a r) ∧ u = {t with phase := .blocked e (.child .stalePid a r)}

private theorem reaped_row {k : KernelData} {tid id : Tid} {u}
    (hit : (k.reapProcess tid.toProcessId).task? id = some u) :
    ∃ t, k.task? id = some t ∧ retiredWait tid t u := by
  simp only [KernelData.task?,KernelData.reapProcess,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at hit
  obtain ⟨t,before,rfl⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨t,before,?_⟩
  unfold retiredWait
  split
  · split
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      exact .inr ⟨_,_,_,by assumption,rfl⟩
    · exact .inl rfl
  · exact .inl rfl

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

private theorem notify_record {h s u d es tid} (stop : KernelStop h s) (mi : MachineInv u)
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
  · intro id t p row group info queued
    obtain ⟨rfl,_⟩ := rows _ _ row
    obtain ⟨_,procs⟩ := mi.procs
    have leader := procs.leaders _ _ row
    rw [leader] at group
    rcases queued with priv | shared
    · rw [(mi.pid1.pid1Quiet.task _ row).1] at priv; cases priv
    · rw [mi.pid1.pid1Quiet.group _ group] at shared; cases shared
  · intro id t row
    obtain ⟨_,old,was,rfl | ⟨_,_,_,_,rfl⟩⟩ := rows _ _ row
    · exact stop.exitWork _ _ was
    · exact ⟨(stop.exitWork _ _ was).1,fun _ eq => by cases eq⟩

theorem exit_notify_step {h s u tid task work answers r es} (mi : MachineInv s) (target : MachineInv u) (stop : KernelStop h s)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work) (stage : work.stage = .notify)
    (raw : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨_,facts⟩ := mi.procs
  have child : tid ≠ pid1 := by
    rintro rfl
    have good := (mi.pid1.settled _ found).phase
    simp [phase,GoodPhase] at good
  obtain ⟨next,st,events,shape,body⟩ := notify_outcome (answers := answers) mi child selected found stage
  simp only [runOutcome,body] at raw
  cases answers <;> cases raw
  have external := KernelFrame.completed_exit rfl done_
  obtain ⟨proc,group⟩ := Procs.row_process facts.tasks found
  rw [facts.leaders tid task found] at group
  have ret := Procs.Retirement.retire _ _ _ _ found group
  have pub := ret.publish st work.status
  have support {id old} (row : s.external.task? id = some old) (other : tid ≠ id) : id = pid1 := by
    have member {i t} (hit : s.external.task? i = some t) := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit)
    rcases facts.domain.task id (member row) with parent | tracked
    · exact parent
    · exact (other (Option.some.inj ((facts.domain.task tid (member found)).resolve_left child |>.trans tracked.symm))).elim
  apply notify_record stop target
  · rcases shape with rfl | rfl <;> exact external ▸ pub.idle
  · have k := storage s.external tid
    rcases shape with rfl | rfl <;> exact external ▸ ⟨k.files,k.pipes,k.sockets,k.ident,k.spaces,k.fs⟩
  · intro id t row
    rw [external] at row
    rcases shape with rfl | rfl
    · rw [pub.task] at row
      split at row
      · contradiction
      · exact ⟨support row (by assumption),t,row,.inl rfl⟩
    · obtain ⟨old,was,shape⟩ := reaped_row row
      rw [pub.task] at was
      split at was
      · contradiction
      · exact ⟨support was (by assumption),old,was,shape⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
