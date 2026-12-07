import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseProgress
import ProvableZdr.Gate.Proof.Machine.Extra.Network
import ProvableZdr.Gate.Proof.Machine.Extra.ExitCleanup
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown
import ProvableZdr.Gate.Proof.Machine.Quiet.StepSafe

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

private def notifyBase (k : KernelData) (tid : Tid) (work : Task.ExitWork) : KernelData :=
  {k.modifyTask tid (fun t => {t with phase := .exiting {work with stage := .notify}}) with current := none}

private theorem release_outcome {h s tid task work answers} (stop : KernelStop h s) (mi : MachineInv s)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some task) (stage : work.stage = .release) :
    ∃ u events, (notifyBase s.external tid work).releaseDepartedE [task] = .ok (u,events) ∧
      (advanceExit work).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ =
        .ok (.exits,⟨u,answers,events,none,Engine.cpuInfo P⟩) := by
  have tables : ReleaseTables (notifyBase s.external tid work) :=
    ⟨stop.files,stop.ownership.1,stop.ownership.2,mi.sockets,⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩⟩
  obtain ⟨u,events,released⟩ := departed_progress tables
  refine ⟨u,events,released,?_⟩
  obtain ⟨ran,rfl⟩ := KernelData.releaseDepartedE_ok released
  have ran' : (VM.finishExitStage s.external tid work .notify).releaseDeparted [task] = .ok u := ran
  let c : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  refine VM.growingStacks_run_ok (Exit.advance work) c ⟨u,answers,_,some [],Engine.cpuInfo P⟩ .exits ?_
  show (Exit.advance work none).run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ = _
  rw [VM.exit_release_run s.external tid task work none answers [] (some []) (Engine.cpuInfo P) selected found stage,
    ran']
  -- The goal's events are `releaseOutputs (notifyBase …) u` unfolded; `notifyBase` keeps the sockets.
  first
    | rfl
    | (have same := KernelData.releaseOutputs_congr (before' := notifyBase s.external tid work)
          (before := s.external) (after := u) rfl
       unfold KernelData.releaseOutputs at same
       rw [same]
       rfl)

/-- The only stopped exit-release packet is a rejected surplus answer. -/
theorem exit_release_stop {h s tid task work answers why} (stop : KernelStop h s) (mi : MachineInv s)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some task) (stage : work.stage = .release)
    (failed : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  obtain ⟨u,events,_,ran⟩ := release_outcome (answers := answers) stop mi selected found stage
  simp only [runOutcome,ran] at failed
  cases answers <;> cases failed
  exact .input _

private theorem release_record {h s u d es tid task work events} (stop : KernelStop h s) (mi : MachineInv s)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (idle : u.external.current = none)
    (released : (notifyBase s.external tid work).releaseDepartedE [task] = .ok (u.external,events)) :
    KernelStop (h ++ [⟨s,d,u,es⟩]) u := by
  let base := notifyBase s.external tid work
  let bumped := {task with phase := Task.Phase.exiting {work with stage := .notify}}
  have tables : ReleaseTables base :=
    ⟨stop.files,stop.ownership.1,stop.ownership.2,mi.sockets,⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩⟩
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
        obtain ⟨v,rfl⟩ := wait_vsock mi.sockets ok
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

/-- The exiting task keeps its exit work and enters notification. Every blocked
peer retains its saved entry, socket, open file, and address space. -/
theorem exit_release_step {h s u tid task work answers r es} (stop : KernelStop h s) (mi : MachineInv s)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work) (stage : work.stage = .release)
    (raw : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨k,events,released,body⟩ := release_outcome (answers := answers) stop mi selected found stage
  simp only [runOutcome,body] at raw
  cases answers <;> cases raw
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source mi.childCalls.rseq,ite_true] at done_
  split at done_ <;> try contradiction
  rename_i allowed
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj done_
  apply release_record stop mi found phase _ released
  cases selected' : k.current with
  | none => rfl
  | some t => simp [selected'] at allowed

end ProvableZdr.Gate.Proof.Extra.KernelStop
