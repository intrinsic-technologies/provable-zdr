import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SiteImage
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsFrame
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackEngine
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackExit
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Exec
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitFrame
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReadCredentials
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Sub.KfFields.LaunchSettings
import ProvableZdr.Gate.LinuxLemmas.LoadInit
import ProvableZdr.Gate.Contracts.Boot.Image
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The joint engine's `cap_mmap_addr` inputs at a recorded syscall site

lean-x86 reads `KernelData.capMmapFloor`: 0 when the current task has `CAP_SYS_RAWIO`,
otherwise the DAC `vm.mmap_min_addr`. At every recorded engine site (`ChildSyscallSiteSrc`) the
joint engine task lacks `CAP_SYS_RAWIO` and the joint kernel's DAC setting is the deployed 4096.

* The DAC setting is the boot configuration's (`deployLaunch`), which no accepted edge changes
  (`HostSettings.step` keeps all host facts).
* The credential bit is carried along the engine's recorded incarnation (`ChildTrack.Walk`): the
  committed exec installs `execCredentials`, whose capability set is empty, and every later
  engine-phase edge keeps the engine's credentials (`SeedCreds.Kernel` frames) or leaves it in exit
  or absent. The engine's own calls are the allowed numbers of its image, so no setter or second
  exec occurs, and `exit_group` only starts its exit. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-! ## The DAC `vm.mmap_min_addr` -/

private def DacFloor (k : KernelData) : Prop := k.dacMmapMinAddr = .known 4096

private theorem dacFloor_of_host {k u : KernelData} (frame : u.hostFacts = k.hostFacts)
    (old : DacFloor k) : DacFloor u := by
  simpa only [DacFloor,KernelData.dacMmapMinAddr,frame] using old

/-- The boot configuration sets the deployed DAC floor. -/
private theorem dacFloor_boot {b s} (loaded : sBoot installed gateElf b = some s) : DacFloor s.external := by
  rw [LinuxLemmas.sBoot_eq Qemu.read_image] at loaded
  rw [LinuxLemmas.loadInit_build_static Qemu.image_static loaded]
  rfl

private theorem dacFloor_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    DacFloor s.external :=
  SourceFacts.carried (X := fun _ s => DacFloor s.external) (fun _ loaded => dacFloor_boot loaded)
    (fun prior facts old edge => dacFloor_of_host (Sub.KfFields.HostSettings.step prior facts.machine edge) old)
    inv src

/-! ## The engine's `CAP_SYS_RAWIO` bit -/

/-- A live (not exiting) task at `q` lacks `CAP_SYS_RAWIO`. -/
private def Unprivileged (q : Tid) (k : KernelData) : Prop :=
  ∀ t, k.task? q = some t → (∀ w, t.phase ≠ .exiting w) → t.credentials.capabilities.sysRawio = false

/-- Kept credentials carry the bit; a task that was exiting stays exiting or departs. -/
private theorem unprivileged_kept {q : Tid} {k u : KernelData} (old : Unprivileged q k)
    (kept : SeedCreds.Kernel.KeptAt q k u)
    (exits : ∀ o work, k.task? q = some o → o.phase = .exiting work →
      ∀ t, u.task? q = some t → ∃ w, t.phase = .exiting w) : Unprivileged q u := by
  intro t found live
  cases row : k.task? q with
  | none => exact absurd kept (by simp [SeedCreds.Kernel.KeptAt,found,row])
  | some o =>
    have same : t.credentials = o.credentials := by
      simpa [SeedCreds.Kernel.KeptAt,found,row] using kept
    rw [same]
    apply old o row
    intro w phase
    obtain ⟨w',phase'⟩ := exits o w row phase t found
    exact live w' phase'

/-- Nothing to show once the task is gone or in exit. -/
private theorem unprivileged_gone {q : Tid} {k : KernelData}
    (gone : k.task? q = none ∨ ∃ t w, k.task? q = some t ∧ t.phase = .exiting w) : Unprivileged q k := by
  intro t found live
  rcases gone with none_ | ⟨t',w,row,phase⟩
  · rw [found] at none_
    cases none_
  · cases Option.some.inj (found.symm.trans row)
    exact (live w phase).elim

/-- `execve` installs an empty capability set. -/
private theorem execCredentials_rawio (c : Credentials) :
    (Sub.ExecIsolation.execCredentials c).capabilities.sysRawio = false := by
  first
  | rfl
  | (simp only [Sub.ExecIsolation.execCredentials]; decide)
  | simp [Sub.ExecIsolation.execCredentials,Capabilities.sysRawio,Capabilities.empty]

/-- The committed exec of `tid` gives it `execCredentials` of the caller's row. -/
private theorem exec_edge {s d u es tid} (mi : MachineInv s) (hit : executed ⟨s,d,u,es⟩ tid = true)
    (edge : Engine.step P s d = .next u es) : Unprivileged tid u.external := by
  obtain ⟨answers,decided⟩ := Quiet.executed_reply hit
  change d = .reply answers at decided
  subst decided
  obtain ⟨task,found⟩ := Sub.ChildExec.ImageParts.executed_present hit
  obtain ⟨call,r,ip,sp,pend,nr,ran,out,completed⟩ := KernelFrame.executed_handler mi edge hit found
  obtain ⟨v,_,_,holds⟩ := Sub.ExecIsolation.exec_read (S := fun _ => True) mi call nr ran out trivial
    (fun _ _ _ => trivial)
  have handled := (KernelFrame.handlerKept mi pend ran).1
  have kept := SeedCreds.Kernel.completionAt tid handled.2.1 handled.2.2 completed
  intro t row _
  have same : t.credentials = v.fresh.credentials := by
    simpa [SeedCreds.Kernel.KeptAt,row,holds.installed.1] using kept
  rw [same,Sub.ExecIsolation.fresh_credentials holds]
  exact execCredentials_rawio _

/-- One accepted edge from a state where the outstanding child `q` runs the engine image. -/
private theorem engine_edge {h s w d u es q} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : outstandingChild h = some q) (other : q ≠ pid1) (image : childExecutable s q = some 4)
    (edge : Engine.step P s d = .next u es) (old : Unprivileged q s.external) : Unprivileged q u.external := by
  have mi := src.machine
  have exits := Sub.ChildExec.ExitFrames.exitFrame inv mi other edge
  have keep : SeedCreds.Kernel.KeptAt q s.external u.external → Unprivileged q u.external :=
    fun kept => unprivileged_kept old kept exits
  cases d with
  | run i => exact keep (SeedCreds.Kernel.runAt q (KernelFrame.run mi edge).edits)
  | resume tid answers => exact keep (SeedCreds.Kernel.resumeAt q mi edge)
  | schedule tid => exact keep (SeedCreds.Kernel.scheduleAt q mi edge)
  | network id ev => exact keep (SeedCreds.Kernel.networkAt q mi edge)
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at edge
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_,facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at edge
    contradiction
  | reply answers =>
    rcases Coverage.reply_cases mi.seccomp edge with ⟨_,_,notify,_⟩ | ⟨tid,cur,branch⟩
    · obtain ⟨_,facts⟩ := mi.procs
      simp [KernelData.notifyParent,facts.noNotification] at notify
    rcases branch with ⟨call,r,pend,ran,completed⟩ | ⟨t,work,r,found,phase,ran,done_⟩ |
      ⟨t,r,found,phase,ran,done_⟩ | ⟨t,ctx,addr,r,found,phase,ran,done_⟩
    · by_cases root : tid = pid1
      · subst tid
        have handled := (KernelFrame.handlerKept mi pend ran).1
        apply keep
        apply Eq.trans (SeedCreds.Kernel.completionAt q handled.2.1 handled.2.2 completed)
        apply SeedCreds.Kernel.parentAt q inv mi call _ ran
        intro nr
        have empty := Extra.ChildTrack.empty_at_pending_fork inv mi src.extra.transfers src.prefixMachine call nr
        rw [index] at empty
        contradiction
      · have who := inv.endpoint.refined.lifetime.domain.task tid
          (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some (pendingSyscall_lookup call).2.1))
        have same : tid = q := Option.some.inj ((who.resolve_left root).trans index)
        subst same
        have allowed := (mi.childCalls.engine.pending _ other call image).1.allowed
        have census : ∀ n ∈ Llama2c.allowedNumbers,
            n ∈ [2,3,8,9,10,11,12,16,33,34,41,158,218,228,293,302,318] ∨ n ∈ [0,1,19,20] ∨ n = 231 := by
          decide
        have handled := (KernelFrame.handlerKept mi pend ran).1
        rcases census _ allowed with ordinary | io | stop
        · exact keep (Eq.trans (SeedCreds.Kernel.completionAt _ handled.2.1 handled.2.2 completed)
            (SeedCreds.Kernel.ordinaryAt _ mi call ordinary ran))
        · exact keep (Eq.trans (SeedCreds.Kernel.completionAt _ handled.2.1 handled.2.2 completed)
            (SeedCreds.Kernel.ioAt _ mi call io ran))
        · exact unprivileged_gone
            (Extra.ChildTrack.exitGroup_target mi other pend (BitVec.eq_of_toNat_eq stop) edge).2
    · have who := inv.endpoint.refined.lifetime.domain.task tid
        (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
      rcases who with rfl | idx
      · obtain ⟨_,hit,_,alive,_⟩ := mi.pid1.pid1Process.task
        cases Option.some.inj (found.symm.trans hit)
        simp [Task.exitWork,phase] at alive
      · have same : tid = q := Option.some.inj (idx.trans index)
        subst same
        intro t' row live
        obtain ⟨w',phase'⟩ := exits _ work found phase t' row
        exact (live w' phase').elim
    · exact (KernelFrame.noExecPhase mi found phase).elim
    · exact keep (SeedCreds.Kernel.startAt q mi ran done_)

/-- Along the recorded incarnation: the engine phase begins at the committed exec and every
later edge stays in the engine phase. -/
private theorem walk_unprivileged {base : List Edge} {tid p start tail ph s}
    (walk : ChildTrack.Walk ChildTrack.rules tid p start tail ph s) (other : tid ≠ pid1)
    (archive : ∀ {xs e rest}, tail = xs ++ e :: rest →
      ∃ w, Invariant installed (base ++ xs) e.before w ∧ SourceFacts (base ++ xs) e.before ∧
        outstandingChild (base ++ xs) = some tid) :
    ph = .engine → Unprivileged tid s.external := by
  induction walk with
  | born => intro bad; cases bad
  | @step xs a b e prev edge change _ ih =>
    intro engine
    subst engine
    obtain ⟨w,inv,src,index⟩ := archive (xs := xs) (e := e) (rest := []) rfl
    cases a with
    | engine =>
      have old : Unprivileged tid e.before.external := by
        apply ih _ rfl
        intro early x post cut
        apply archive (rest := post ++ [e])
        simp [cut]
      exact engine_edge inv src index other prev.last.2 edge old
    | setup k =>
      exact exec_edge (s := e.before) (d := e.decision) (u := e.after) (es := e.events) src.machine
        (show k.val = 3 ∧ executed e tid = true from change).2 edge
    | reporter j => cases (show ChildTrack.Phase.engine = .reporter j from change)
    | engineExit => cases (show ChildTrack.Phase.engine = .engineExit from change)
    | loaderDeath => cases (show ChildTrack.Phase.engine = .loaderDeath from change)
    | killed => cases (show ChildTrack.Phase.engine = .killed from change)
    | reporterExit => cases (show ChildTrack.Phase.engine = .reporterExit from change)
    | retired => cases (show ChildTrack.Phase.engine = .retired from change)

private theorem resume_of_syscall {s : KernelState} {tid t entry} (found : s.external.task? tid = some t)
    (phase : t.phase = .syscall entry) : ∃ r, taskResume? s tid = some r := by
  cases resume : taskResume? s tid with
  | some r => exact ⟨r,rfl⟩
  | none => simp [taskResume?,found,phase] at resume

/-- The task a `run` decision executes is the current user task. -/
private theorem resume_of_run {k u : KernelState} {i es tid} (cur : k.external.current = some tid)
    (step : Engine.step P k (.run i) = .next u es) : ∃ r, taskResume? k tid = some r := by
  simp only [Engine.step,cur,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
  cases user : k.external.userExecution? tid with
  | none => simp [user] at step
  | some task =>
    have row : k.external.task? tid = some task.task := Option.get_mem task.present
    have phase : task.task.phase = .user := by
      have isUser : task.task.phase.isUser = true := task.user
      generalize task.task.phase = ph at isUser ⊢
      cases ph <;> first | rfl | simp [Task.Phase.isUser] at isUser
    cases resume : taskResume? k tid with
    | some r => exact ⟨r,rfl⟩
    | none => simp [taskResume?,row,phase,cur] at resume

/-- A task pending a syscall after a `run` was resumable before it. -/
private theorem resume_before_run {k u : KernelState} {i es tid t entry} (mi : MachineInv k)
    (step : Engine.step P k (.run i) = .next u es) (found : u.external.task? tid = some t)
    (phase : t.phase = .syscall entry) : ∃ r, taskResume? k tid = some r := by
  rcases (KernelFrame.run mi step).tasks with kept | ⟨_,mid,caller,_,cur,kept,_,eq⟩
  · obtain ⟨old,was,keeps⟩ := kept.tasks _ _ found
    exact resume_of_syscall was (keeps.2.2.1 _ phase)
  · rw [eq,task?_setTask] at found
    split at found
    · rename_i same
      subst same
      exact resume_of_run cur step
    · obtain ⟨old,was,keeps⟩ := kept.tasks _ _ found
      exact resume_of_syscall was (keeps.2.2.1 _ phase)

/-- At the recorded source, a resumable engine lacks `CAP_SYS_RAWIO`. -/
private theorem atRecord {run loaded j s r} (record : RecordedReplySource run loaded j s)
    (resume : taskResume? j run.tid = some r) :
    ∃ h w, Invariant installed h j w ∧ SourceFacts h j ∧ outstandingChild h = some run.tid ∧
      run.tid ≠ pid1 ∧ childExecutable j run.tid = some 4 ∧ Unprivileged run.tid j.external := by
  obtain ⟨h,w,_,_,_,_,_,_,_,inv,src,rec,cur,_,_,_⟩ := record
  have lo := ((inv.endpoint.refined.attempts.processes _ _ rec.attempt).child run.tid rec.channels.1).1
  have other : run.tid ≠ pid1 := fun eq => Nat.ne_of_gt lo (congrArg Tid.val eq)
  obtain ⟨t,found⟩ : ∃ t, j.external.task? run.tid = some t := by
    cases row : j.external.task? run.tid with
    | some t => exact ⟨t,rfl⟩
    | none => simp [taskResume?,row] at resume
  have live : t.exitWork = none := by
    cases phase : t.phase with
    | exiting work => simp [taskResume?,found,phase] at resume
    | _ => simp [Task.exitWork,phase]
  have image := currentImageAtSource inv src rec cur found live
  obtain ⟨pre,f,tail,p,cut,_,alive,walk⟩ :=
    ChildTrack.record_engine_of_resume inv src.machine src.extra.childTrack other image resume
  refine ⟨h,w,inv,src,cur.2.1,other,image,?_⟩
  apply walk_unprivileged (base := pre ++ [f]) walk other _ rfl
  intro xs e rest split
  have cut' : h = ((pre ++ [f]) ++ xs) ++ e :: rest := by simp [cut,split]
  obtain ⟨⟨v,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut'
  exact ⟨v,before,facts,by simpa [split] using alive xs.length (by simp [split])⟩

/-! ## The site -/

/-- The two `cap_mmap_addr` inputs of the joint engine at a recorded site: its task lacks
`CAP_SYS_RAWIO` and the joint kernel's DAC `vm.mmap_min_addr` is the deployed 4096. -/
theorem jointCapInputs {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e) :
    jt.credentials.capabilities.sysRawio = false ∧ j.external.dacMmapMinAddr = .known 4096 := by
  have found := site.joint.found
  have phase := site.joint.phase
  have alive : ∀ w, jt.phase ≠ .exiting w := fun w bad => by rw [phase] at bad; cases bad
  have origin := site.origin
  cases origin with
  | source record =>
    obtain ⟨_,resume⟩ := resume_of_syscall found phase
    obtain ⟨_,_,inv,src,_,_,_,clear⟩ := atRecord record resume
    exact ⟨clear jt found alive,dacFloor_source inv src⟩
  | @afterRun j0 s0 input _ _ events record step _ =>
    have mi : MachineInv j0 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_⟩ := record
      exact src.machine
    obtain ⟨_,resume⟩ := resume_before_run mi step found phase
    obtain ⟨_,_,inv,src,index,other,image,clear⟩ := atRecord record resume
    exact ⟨engine_edge inv src index other image step clear jt found alive,
      dacFloor_of_host (Sub.KfFields.HostSettings.step inv src.machine step) (dacFloor_source inv src)⟩
  | @afterNetwork j0 _ socket event _ events record step =>
    obtain ⟨tasks,_⟩ := network_child_tables step
    have row : j0.external.task? run.tid = some jt := by
      simpa only [KernelData.task?,tasks] using found
    obtain ⟨_,resume⟩ := resume_of_syscall row phase
    obtain ⟨_,_,inv,src,_,_,_,clear⟩ := atRecord record resume
    exact ⟨clear jt row alive,
      dacFloor_of_host (Sub.KfFields.HostSettings.step inv src.machine step) (dacFloor_source inv src)⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
