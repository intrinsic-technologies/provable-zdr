import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.Held
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseStep
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkRelease
import ProvableZdr.Gate.Proof.Machine.ProcessExitStages

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

private abbrev notifyBase := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseStep
  ProvableZdr.Gate.Proof.Extra.KernelStop.notifyBase)

/-- The in-handler release has the same table and task updates as a standalone
release. Its intermediate kernel carries the socket and KVM facts directly. -/
private theorem release_record {h s u d es tid task work events} (stop : KernelStop h s) (net : OnlyVsockSockets s.external) (free : VM.NoKvm s.external)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (idle : u.external.current = none)
    (released : (notifyBase s.external tid work).releaseDepartedE [task] = .ok (u.external,events)) :
    KernelStop (h ++ [⟨s,d,u,es⟩]) u := by
  let base := notifyBase s.external tid work
  let bumped := {task with phase := Task.Phase.exiting {work with stage := .notify}}
  have tables : ReleaseTables base :=
    ⟨stop.files,stop.ownership.1,stop.ownership.2,net,⟨free.files,free.vms⟩⟩
  have release := release_departed_files tables released
  have spaces := KernelFrame.release_spaces tables.noKvm tables.protocols released
  have baseRow {id t} (hit : u.external.task? id = some t) : base.task? id = some t := by
    simpa only [KernelData.task?,release.tasks] using hit
  have splitRow {id t} (hit : base.task? id = some t) :
      (id = tid ∧ t = bumped) ∨ s.external.task? id = some t := by
    change (s.external.modifyTask tid _).task? id = some t at hit
    by_cases eq : tid = id
    · subst id
      exact .inl ⟨rfl,by simpa [task?_modifyTask,found,bumped] using hit.symm⟩
    · exact .inr (by simpa [task?_modifyTask,eq] using hit)
  have heldPrior {id t w} (row : base.task? id = some t) (held : t.heldWait = some w) :
      s.external.task? id = some t := by
    rcases splitRow row with ⟨_,rfl⟩ | prior
    · change none = some w at held; cases held
    · exact prior
  have group (p) : u.external.process? p = s.external.process? p := by
    change u.external.processes.get? p = base.processes.get? p
    rw [spaces.groups]
  refine ⟨?_,?_,release.tables.files,⟨?_,?_⟩,?_,?_,?_,?_,⟨release.tables.ownership,release.tables.bound⟩⟩
  · apply debug_of_saved
    · intro id t row
      rcases splitRow (baseRow row) with ⟨_,rfl⟩ | prior
      · trivial
      · exact saved_of_stop stop _ _ prior
    · intro _ _ _ _ selected; rw [idle] at selected; cases selected
  · intro id t e row saved
    rcases splitRow (baseRow row) with ⟨_,rfl⟩ | prior
    · cases saved
    · exact issued_next (stop.issue _ _ _ prior saved) _ ⟨_,prior,saved⟩ ⟨_,row,saved⟩
  · apply List.all_eq_true.mpr
    rintro ⟨id,t⟩ member
    have row : u.external.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    cases held : t.heldWait with
    | none => simp [held]
    | some w =>
      have was := heldPrior (baseRow row) held
      have ok := List.all_eq_true.mp stop.sockets.1 (id,t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
      cases w <;> simp only [held] at ok ⊢ <;> try rfl
      case socket sw =>
        obtain ⟨v,rfl⟩ := wait_vsock net ok
        exact release.vsock_valid tables (baseRow row) v held ok
  · intro sid sock hit
    exact stop.sockets.2 sid sock (release.sockets sid sock hit)
  · intro id t wait row held fd member
    have was := heldPrior (baseRow row) held
    obtain ⟨f,atFile,flags⟩ := stop.held id t wait was held fd member
    exact ⟨f,(release.files _ _ _ _ (baseRow row) held member).trans atFile,flags⟩
  · intro id t e wait row blocked scope
    have held : t.heldWait = some wait := by simp [Task.heldWait,blocked]
    have prior := heldPrior (baseRow row) held
    have space : u.external.space? t.space = s.external.space? t.space :=
      spaces.held id t (baseRow row) (by simp [Task.holdsResources,Task.exitWork,blocked])
    have exe : childExecutable u id = childExecutable s id := by
      simp only [childExecutable,row,prior,Option.bind_some,space]
    obtain ⟨args,-,child,parent⟩ := stop.blocked id t e wait prior blocked (exe ▸ scope)
    -- lean-x86: `resetError` is `True` (a reset moves the socket to `.failed`).
    exact ⟨waitArgs_of_space space spaces.fs args,trivial,child,parent⟩
  · intro id t p row proc i queued
    rcases splitRow (baseRow row) with ⟨rfl,rfl⟩ | prior
    · exact stop.signals _ task p found ((group _).symm.trans proc) i queued
    · exact stop.signals id t p prior ((group _).symm.trans proc) i queued
  · intro id t row
    rcases splitRow (baseRow row) with ⟨rfl,rfl⟩ | prior
    · obtain ⟨robust,store⟩ := stop.exitWork _ task found
      refine ⟨robust,?_⟩
      intro exitWork eq
      change some {work with stage := .notify} = some exitWork at eq
      cases eq
      exact store work (by simp [Task.exitWork,phase])
    · exact stop.exitWork _ _ prior

theorem release_stage {h s} {c last : Context} {child tid task work clear out}
    (active : Procs.ExitGroupCall.Active child c.kernel) (held : Held h s c.kernel)
    (sel : c.kernel.current = some tid) (row : c.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (stage : work.stage = .release)
    (ran : (Exit.advance work clear).run c = .ok (out,last)) : Held h s last.kernel := by
  obtain ⟨_,events,released⟩ := KernelFrame.exit_release_raw sel row stage ran
  let base := notifyBase c.kernel tid work
  have rel : base.releaseDepartedE [task] = .ok (last.kernel,events) := released
  have off := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.NetworkRelease ProvableZdr.Gate.Proof.Extra.EngineReplay.releaseCurrent)
    (k := base) active.sockets rel
  change last.kernel.current = none at off
  have eq : (paused s last.kernel).external = last.kernel := by
    change {last.kernel with current := none} = _
    rw [← off]
  refine ⟨collapse (m := paused s c.kernel) (a := []) (b := []) (es := []) (fs := [])
    (release_record held.stop active.sockets ⟨active.handler.noKvm.files,active.handler.noKvm.vms⟩ row phase rfl (by rw [eq]; exact rel)),?_⟩
  have tables := (Procs.exit_release_body active.handler active.sockets sel row phase stage ran).2.2.2.1
  intro id t ctx addr found
  change last.kernel.tasks.get? id = some t at found
  rw [tables] at found
  change (c.kernel.modifyTask tid _).task? id = some t at found
  rw [task?_modifyTask] at found
  split at found
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp found
    exact nofun
  · exact held.noStart _ _ _ _ found

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
