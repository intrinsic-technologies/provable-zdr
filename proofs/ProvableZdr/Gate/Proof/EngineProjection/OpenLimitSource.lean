import ProvableZdr.Gate.Proof.EngineProjection.EngineWindow
import ProvableZdr.Gate.Proof.EngineProjection.LaunchImage
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitWalkStep
import ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.EngineOpen
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.ChildTrack Extra.EngineReplay Sub.KfFields.ExecLimits

private def Deployed (s : KernelState) (tid : Tid) : Prop :=
  ∀ proc, s.external.process? tid.toProcessId = some proc →
    (Open.nofileLimit proc).toOption = some Llama2c.nofileLimit

private theorem loadedLimits {loaded tid l lim body sys user ports pid proc}
    (ready : Llama2c.LaunchFor engineElf loaded tid l lim body sys user ports)
    (row : loaded.external.process? pid = some proc) : proc.limits = l.keptLimits := by
  obtain ⟨exe,ch,_,_,built⟩ := ready.loaded
  obtain ⟨interpreter,eq⟩ := VM.load_eq_build exe _ l ch tid built
  rw [eq] at row
  let group : Process := {Process.afterExec l.keptLimits l.inherited.ignoredSignals with
    externalParent := l.inherited.parentTgid.map .pid, childSubreaper := l.inherited.childSubreaper
    unkillableCleared := l.inherited.unkillableCleared && tid.toProcessId == ProcessId.namespaceInit}
  change ((∅ : Std.TreeMap ProcessId Process).insert tid.toProcessId group).get? pid = some proc at row
  rw [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert] at row
  split at row
  · rw [←Option.some.inj row]; rfl
  · contradiction

private theorem deployed {lim root sys user nr} (p : Process)
    (limits : p.limits = (Llama2c.deployment lim root sys user nr).keptLimits) :
    (Open.nofileLimit p).toOption = some Llama2c.nofileLimit := by
  rw [kept_of_nonsecure _ rfl] at limits
  change p.limits = Llama2c.limits lim at limits
  have row : (Llama2c.limits lim)[RLIMIT_NOFILE]? = some (fixedLimit Llama2c.nofileLimit) := by
    simp only [Llama2c.limits,Std.TreeMap.getElem?_insert]
    rfl
  change ((p.limits[RLIMIT_NOFILE]?).map (·.soft.toNat)) = _
  rw [limits,row]
  rfl

private theorem atLaunch {b req weights run loaded joint} (mi : MachineInv joint)
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some joint) :
    Deployed joint run.tid := by
  obtain ⟨_,stand,seen⟩ := launch
  rw [started] at seen
  obtain ⟨projected,project,view,_⟩ := seen
  obtain ⟨_,jt,st,_,_,jp,sp,jrow,_,_,jg,sg,limits,_⟩ := view
  unfold projectStart at project
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at project
  obtain ⟨_,_,task,found,proc,group,a,_,tab,_,fs,_,reader,_,rfl⟩ := project
  let c : ChildKernel.Child := ⟨run.tid,task,proc,a,tab,fs⟩
  change (c.kernel joint.external pid1.toProcessId reader.1 run.source run.sink).task? run.tid = some jt at jrow
  rw [ChildBridge.task?_kernel,ite_eq_left (rfl : c.tid = run.tid)] at jrow
  rw [← Option.some.inj jrow] at jg
  change ((∅ : Std.TreeMap ProcessId Process).insert task.process
    {proc with parentThread := none,externalParent := some (.pid (BitVec.ofNat 32 pid1.toProcessId.val))}).get? task.process = some jp at jg
  simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert_self,Option.some.injEq] at jg
  subst jp
  intro p atP
  have leader := mi.procs.choose_spec.leaders _ _ found
  rw [leader] at group
  cases Option.some.inj (group.symm.trans atP)
  exact deployed _ (limits.trans (loadedLimits stand sg))

private theorem step {h s w u d es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (child : tid ≠ pid1) (accepted : Engine.step P s d = .next u es)
    (noFork : ∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (outside : Outside s tid) : Back tid.toProcessId s.external u.external := by
  by_cases replying : ∃ a, d = .reply a
  · obtain ⟨answers,rfl⟩ := replying
    cases KernelFrame.reply mi accepted with
    | @syscall actor call r pending ran _ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
      apply Back.trans _ (.stored stored)
      by_cases root : actor = pid1
      · subst actor
        apply parent _ inv mi call ran
        intro nr
        obtain ⟨_,_,_,_,seen,_⟩ := fork_return_rows inv mi pending nr accepted
        exact (noFork _ _ seen rfl rfl rfl).elim
      · apply child_raw tid.toProcessId mi call root ran
        all_goals first | (intro nr ip sp out same) | (intro nr same)
        all_goals
          obtain rfl : tid = actor := congrArg ProcessId.leaderTid same
          obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
          have image : childExecutable s tid = some 4 := (outside _ row).resolve_right (by
            rintro ⟨work,exiting⟩; rw [phase] at exiting; contradiction)
          have allowed := (mi.childCalls.engine.pending _ child call image).1.allowed
          first
            | rw [show Engine.syscallNumber call.entry.context = 302 by assumption] at allowed
            | rw [show Engine.syscallNumber call.entry.context = 59 by assumption] at allowed
          exact absurd allowed (by decide)
    | @start _ _ _ _ _ _ _ _ _ _ _ _ _ _ groups stored _ _ => exact (Back.tables groups).trans (.stored stored)
    | @exit _ _ _ _ cur row phase ran done_ _ _ _ _ _ _ _ => exact exit_reply _ mi cur row phase ran done_
  · exact other_step mi _ accepted (fun a eq => replying ⟨a,eq⟩)

/-- The selected engine retains the five-descriptor soft limit installed before exec. -/
theorem nofileAt {h s w i q run joint b req weights loaded t} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
    (launch : runqLaunch gateElf b req weights run loaded) (row : s.external.task? run.tid = some t)
    {proc : Process} (group : s.external.process? t.process = some proc) :
    (Open.nofileLimit proc).toOption = some Llama2c.nofileLimit := by
  have h := engineWindow (fun u => Deployed u run.tid) inv src rec cur row
    (fun _ _ => .inl (launchImage launch rec.started))
    (fun mi => atLaunch mi launch rec.started) (by
      intro g x v y d es old mi off actual noFork outside deployed p found
      have prior := step old mi off actual noFork outside p.limits (by rw [found]; rfl)
      obtain ⟨before,atGroup,equal⟩ := Option.map_eq_some_iff.mp prior
      simpa only [Open.nofileLimit,← equal] using deployed before atGroup)
  apply h
  rwa [←src.machine.procs.choose_spec.leaders _ _ row]

end ProvableZdr.Gate.Proof.EngineProjectionCases.EngineOpen
