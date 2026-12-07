import ProvableZdr.Gate.Proof.EngineProjection.ScalarReadQuiet
import ProvableZdr.Gate.Proof.EngineProjection.ReadvQuiet
import ProvableZdr.Gate.Proof.EngineProjection.WritevQuiet
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.SocketCloseBeforeFork
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.ExitGroup
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.WritePiece
import ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedStep
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketSite
import ProvableZdr.Gate.Proof.Sub.ChildFit.FitAt
import ProvableZdr.Gate.Contracts.Reply.OpenEvents
import ProvableZdr.Gate.Proof.Machine.ProcessOpen
import ProvableZdr.Gate.Contracts.Reply.MmapEvents
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessSeek
import ProvableZdr.Gate.Proof.Sub.ChildFit.Stages
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvScalar
import ProvableZdr.Gate.Proof.Machine.ProcessMappings
import ProvableZdr.Gate.Proof.EngineProjection.ReplyStops
import ProvableZdr.Gate.Proof.EngineProjection.Quiet
import ProvableZdr.Gate.Proof.EngineProjection.ReplyArrival
import ProvableZdr.Gate.Proof.EngineProjection.WriterReply
import ProvableZdr.Gate.Proof.EngineProjection.WriterTargets
import ProvableZdr.Gate.Proof.Sub.EmitCuts.Arrival

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open Extra.EngineReplay

private theorem syncLog (k : KernelData) (f : FileId) : (k.syncFile f).drivers.nsmRequests = k.drivers.nsmRequests := by
  have fill (indices) : (k.fillHoles f indices).drivers.nsmRequests = k.drivers.nsmRequests := by
    unfold KernelData.fillHoles
    apply List.foldlRecOn (motive := fun u : KernelData => u.drivers.nsmRequests = k.drivers.nsmRequests) _ _ rfl
    intro u ih _ _
    repeat first | exact ih | split
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fill _

open LinuxUser.Syscalls LinuxUser.Syscalls.Files in
private theorem openLog {k rs req} (choice : Open.Choice k rs req) :
    (Open.effect k rs req choice).kernel.drivers.nsmRequests = k.drivers.nsmRequests := by
  have trunc (file size) : (k.truncateFileContents file size).drivers.nsmRequests = k.drivers.nsmRequests := by
    unfold KernelData.truncateFileContents
    split <;> first | rfl | exact syncLog _ _
  cases choice with
  | openedExisting res _ _ file md _ _ target next got =>
    have same := Files.open_target_kernel got
    subst next
    simp only [Open.effect,Files.truncate_on_open_eq]
    split <;> first | rfl | skip
    change (k.truncateFile _ _ _).drivers.nsmRequests = _
    unfold KernelData.truncateFile
    split <;> first | rfl | exact trunc _ _
  | created => rfl
  | failed err why =>
    cases why <;> try rfl
    case truncation st => cases st <;> first | rfl | exact trunc _ _

open LinuxUser.Syscalls LinuxUser.Syscalls.Files in
private theorem openQuiet {s : KernelState} {raw answers cpu r} (mi : MachineInv s)
    (ran : Syscalls.execute s.external 2 raw answers cpu = .ok r) : QuietResult s r := by
  have route : catalog.lookup 2 = some (Handler.returning fun a => growingStacks (Open.execute (.decode a))) := rfl
  obtain ⟨v,mid,space,post,act,_,sweep,eq⟩ := Files.dispatch_return route ran
  change Kvm.releaseUnheld space mid = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi act)] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  obtain ⟨last,handler,events⟩ := Cleanup.OpenEvents.dispatch_outcome_events route ran
  unfold Handler.returning at handler
  rw [StateT.run_map,act] at handler
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj handler)
  have keeps : Contracts.Reply.HandlerEvents.KeepsEvents (growingStacks (Open.execute (.decode raw))) := Contracts.Reply.HandlerEvents.keepGrowing
    ((privconst% ProvableZdr.Gate.Contracts.Reply.OpenEvents ProvableZdr.Gate.Contracts.Reply.keepOpen) (Open.Arguments.decode raw).toRequest)
  refine ⟨by rw [events,keeps act]; rfl,?_⟩
  rw [eq]
  let S := fun k : KernelData => k.drivers.nsmRequests = s.external.drivers.nsmRequests
  apply Contracts.Sink.growing_stacks_preserves _ S S _ _ rfl act
  · intro ctx v last prior body
    obtain ⟨rs,choice,_,actual,_⟩ := Files.open_run_effect body
    exact actual ▸ (openLog choice).trans prior
  · intro k id start count perm kind prior
    unfold StackGrowth.grow
    split <;> exact prior

private theorem seekOrMappingQuiet {s : KernelState} {nr raw answers cpu r}
    (free : VM.NoKvm s.external) (family : nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12)
    (ran : Syscalls.execute s.external nr raw answers cpu = .ok r) : QuietResult s r := by
  let S := fun k : KernelData => k.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ VM.NoKvm k
  have preserve {k u} (prior : S k) (edit : Procs.MemoryFrame k u) : S u := by
    cases edit
    exact ⟨prior.1,⟨prior.2.files,prior.2.vms⟩⟩
  have finish (body : Syscalls.RawArguments → Syscalls.SysM (BitVec 64))
      (route : Syscalls.catalog.lookup nr = some (Syscalls.Handler.returning body))
      (keeps : Contracts.Reply.HandlerEvents.KeepsEvents (body raw))
      (frame : Files.WriteActions.KernelKeeps S (body raw)) : QuietResult s r := by
    obtain ⟨v,mid,space,post,act,_,sweep,final⟩ := Files.dispatch_return route ran
    have held := frame (ctx := ⟨s.external,answers,[],none,cpu⟩) ⟨rfl,free⟩ act
    change Kvm.releaseUnheld space mid = .ok ((),post) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ held.2.allKvmReferenced] at sweep
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
    obtain ⟨last,handler,events⟩ := Cleanup.OpenEvents.dispatch_outcome_events route ran
    unfold Syscalls.Handler.returning at handler
    rw [StateT.run_map,act] at handler
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj handler)
    exact ⟨by rw [events,keeps act]; rfl,final ▸ held.1⟩
  rcases family with rfl | rfl | rfl | rfl | rfl
  · exact finish _ (by rfl)
      ((privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.EvScalar ProvableZdr.Gate.Proof.KfSigkill.seekBody) _)
      (Procs.Seek.body_preserves (S := S) (fun h found n => ⟨h.1,
        VM.noKvm_setOpenFileOffset h.2 _ _ n (h.2.files _ _ found)⟩) _)
  · apply finish _ (by rfl)
      ((privconst% ProvableZdr.Gate.Contracts.Reply.MmapEvents ProvableZdr.Gate.Contracts.Reply.keepMmap) _)
    apply Procs.MmapCall.body_preserves preserve
    intro k h f
    have rows := BssStep.syncFile_meta k f
    refine ⟨(syncLog k f).trans h.1,⟨?_,?_⟩⟩
    · simpa only [rows.2.2.1] using h.2.files
    · simpa only [rows.2.2.2.2.1] using h.2.vms
  · exact finish _ (by rfl)
      ((privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.EvScalar ProvableZdr.Gate.Proof.KfSigkill.protectBody) _)
      (Procs.protect_body_preserves preserve _)
  · exact finish _ (by rfl)
      ((privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.EvScalar ProvableZdr.Gate.Proof.KfSigkill.unmapBody) _)
      (Procs.unmap_body_preserves preserve _)
  · exact finish _ (by rfl)
      ((privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.EvScalar ProvableZdr.Gate.Proof.KfSigkill.brkBody) _)
      (Procs.break_body_preserves preserve _)

open LinuxUser.Syscalls in
private theorem closeQuiet {h s w tid answers r} (inv : Invariant installed h s w)
    (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 3)
    (ran : execute s.external 3 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    QuietResult s r := by
  let src := inv.sourceFacts
  let mi := src.machine
  let args := Engine.syscallArguments call.entry.context
  let fd := (args.arg1.setWidth 32).toNat
  have valid := (mi.childCalls.engine.pending tid image.1 call image.2).1.args
  rw [number] at valid
  change Llama2c.fdIn args.arg1 [3,4] = true at valid
  simp [Llama2c.fdIn] at valid
  have large : 3 ≤ fd := by
    rcases valid with three | four
    · simp [fd,three]
    · simp [fd,four]
  obtain ⟨sel,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨_,_,⟨table,atTable⟩,_⟩ := KernelFrame.task_resources facts.tasks row
      (by simp [Task.holdsResources,Task.exitWork,phase])
  have current : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,sel,row]
  have tabled : s.external.currentFileTable? = some table := by simp [KernelData.currentFileTable?,current,atTable]
  have ready : VM.CloseReady s.external args := by
    refine ⟨⟨_,_,current,tabled,?_⟩,mi.pid1.noKvm⟩
    dsimp only
    intro e entry
    obtain ⟨f,opened⟩ := Option.isSome_iff_exists.mp
      (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv src.prefixMachine _ _ atTable _ _ entry)
    have seen : descriptorFile? s tid fd = some f := by
      simp only [descriptorFile?,row,atTable,Option.bind_eq_bind,Option.bind_some]
      change (table.descriptors.get? fd).bind _ = _
      rw [entry]; exact opened
    have regular : f.target = .file 7 ∨ f.target = .file 5 := by
      rcases mi.childFds.engine tid fd f image.1 image.2 seen with
        (⟨z,_,_⟩ | ⟨o | t,_,_⟩) | ⟨_,files,_⟩
      · rw [z] at large; contradiction
      · rw [o] at large; contradiction
      · rw [t] at large; contradiction
      · exact files
    refine ⟨Option.isSome_of_eq_some opened,⟨?_,?_⟩⟩
    all_goals intro other found id target
    all_goals change s.external.openFiles.openFiles.get? e.openFileId = some other at found
    all_goals cases Option.some.inj (opened.symm.trans found)
    all_goals rcases regular with one | two <;> simp_all
  change execute s.external Syscalls.Files.Close.number args answers _ = .ok r at ran
  rcases VM.close_every_of_ready (cpu := Engine.cpuInfo P) s.external args answers ready with
    ⟨_,failure⟩ | ⟨value,k,outcome,success⟩
  · rw [ran] at failure; contradiction
  · rw [ran] at success
    cases Except.ok.inj success
    refine ⟨rfl,?_⟩
    cases outcome with
    | badf => rfl
    | @closed t tab e _ _ _ _ _ =>
      let erased := s.external.modifyFileTable t.fileTable (·.erase fd)
      have clean : VM.NoKvm erased := ⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩
      change (if erased.openFileHeld e.openFileId then erased else VM.releasedFileResources erased e.openFileId).drivers.nsmRequests = _
      split <;> try rfl
      unfold VM.releasedFileResources
      rw [VM.releaseDriver_noKvm clean]
      dsimp +zetaHave only
      repeat' first | rfl | split

private theorem lastSocketClose : Extra.KernelStop.Pid1SocketFiles.LastSocketCloseBeforeFork :=
  fun inv call nr => Sub.ChildReadEnds.lastSocketCloseBeforeFork_of_source inv inv.sourceFacts call nr

open Sub.ChildFit Sub.ChildAssembly.GroupWalk LinuxUser.Syscalls Walk in
/-- Copy of the handler walk from ChildAssembly.exitGroupPiece. An engine calling
exit_group is also a lone child and runs the same commit and exit stages. -/
theorem exitGroupQuietOfLastClose (lastClose : Extra.KernelStop.Pid1SocketFiles.LastSocketCloseBeforeFork)
    {h s w tid answers r} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid)
    (ran : execute s.external 231 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    QuietResult s r := by
  let mi := inv.sourceFacts.machine
  let child := image.1
  obtain ⟨init,_,fit⟩ := fit_at (Extra.KernelStop.pid1HoldsSockets_of_site lastClose) inv mi child call.selected
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  have lone := KernelFrame.loneChild mi found child
  have which : catalog.lookup 231 = some (fun raw =>
      growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) := rfl
  refine execute_quiet (T := init.fileTable) which fit.clean (fun {_ mid} body => ?_) ran
  have departs : Departs s.external mid.kernel :=
    Walk.retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
      (Q := fun _ g => Departs s.external g)
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2 sid sock (KernelFrame.grow_socket g id start count permissions kind sid ▸ got)⟩)
      (fun held stage => (lone.exitGroup held.1 held.2 (held.1.current.trans current) stage).1)
      ⟨.refl _, mi.sockets⟩ body
  obtain ⟨side, emits⟩ := growing_side
    (P := fun g => Fit init.fileTable g ∧ Quiet s.external g ∧ OnlyVsockSockets g)
    (fun g id start count permissions kind held =>
      ⟨held.1.same (Calm.grow_frame (T := init.fileTable) g id start count permissions kind).1
          (Calm.grow_frame (T := init.fileTable) g id start count permissions kind).2,
        held.2.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2.2 sid sock (KernelFrame.grow_socket g id start count permissions kind sid ▸ got)⟩)
    (fun held stage =>
      let went := group_went (lone_quiet lone held.2.1) held.1 rfl held.2.2
        (held.2.1.current.trans current) stage
      ⟨went.side, went.emits⟩)
    ⟨fit, .refl _, mi.sockets⟩ body
  exact ⟨side.keeps departs, emits⟩

open LinuxUser.Syscalls in
theorem writeQuietOfLastClose (lastClose : Extra.KernelStop.Pid1SocketFiles.LastSocketCloseBeforeFork)
    {h s w tid answers r} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 1)
    (ran : execute s.external 1 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    QuietResult s r := by
  let mi := inv.sourceFacts.machine
  let args := Engine.syscallArguments call.entry.context
  let fd := (args.arg1.setWidth 32).toNat
  have valid := (mi.childCalls.engine.pending tid image.1 call image.2).1.args
  rw [number] at valid
  change Llama2c.fdIn args.arg1 [1,2] = true at valid
  simp [Llama2c.fdIn] at valid
  have small : fd < 3 := by
    rcases valid with one | two
    · simp [fd,one]
    · simp [fd,two]
  obtain ⟨init,_,fit⟩ := Sub.ChildFit.fit_at (Extra.KernelStop.pid1HoldsSockets_of_site lastClose)
    inv mi image.1 call.selected
  apply Sub.PhaseWindows.write_dispatch Sub.ChildFit.fatal_calm Sub.ChildFit.dispatch_calm
    fit (Sub.PhaseWindows.own_group mi image.1 call.selected) _ ran
  intro table e f current atFd opened
  simp only [KernelData.currentFileTable?,KernelData.currentTask?,call.selected,
    Option.bind_some,Option.bind_eq_some_iff] at current
  obtain ⟨task,found,tabled⟩ := current
  have seen : descriptorFile? s tid fd = some f := by
    change table.descriptors.get? fd = some e at atFd
    simp only [descriptorFile?,found,tabled,Option.bind_eq_bind,Option.bind_some,atFd,opened]
  rcases mi.childFds.engine tid fd f image.1 image.2 seen with
    (⟨_,_,pipe⟩ | ⟨_,_,pipe⟩) | ⟨large,_⟩
  · exact pipe
  · exact pipe
  · exact (Nat.not_le_of_gt small large).elim

/-- A successful syscall handler on an accepted engine reply preserves both peripheral logs. -/
theorem syscallQuiet {h s w answers tid u es} (inv : Invariant installed h s w)
    (safe : Llama2c.PrefixConfined engineElf)
    (step : Engine.step P s (.reply answers) = .next u es) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result)
    (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : QuietResult s r := by
  by_cases control : PipeControl call.entry
  · obtain ⟨q, dispatch⟩ := pipeControlDispatch inv.sourceFacts image call control
    rw [dispatch] at ran
    split at ran
    · cases ran
      exact ⟨rfl, rfl⟩
    · contradiction
  · by_cases startup : Extra.KernelStop.StartupControl call.entry
    · obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
      have noKvm := inv.sourceFacts.machine.pid1.noKvm
      rcases startup with nr | ⟨nr,option⟩
      · rw [nr,VM.setTidAddress_exact _ tid call.task _ answers selected found noKvm] at ran
        split at ran <;> cases ran
        exact ⟨rfl,rfl⟩
      · rw [nr] at ran
        by_cases low : (Engine.syscallArguments call.entry.context).arg2.toNat < Syscalls.Memory.Range.taskSize
        · rw [VM.archPrctl_setFS_exact _ tid call.task call.entry _ answers selected found phase option low noKvm] at ran
          split at ran <;> cases ran
          exact ⟨rfl,rfl⟩
        · have present : s.external.currentTask?.isSome = true := by
            simp [KernelData.currentTask?,selected,found]
          rw [VM.archPrctl_setFS_eperm_exact _ _ answers option (Nat.le_of_not_gt low) noKvm present] at ran
          split at ran <;> cases ran
          exact ⟨rfl,rfl⟩
    · by_cases mapping : Engine.syscallNumber call.entry.context = 8 ∨ Engine.syscallNumber call.entry.context = 9 ∨ Engine.syscallNumber call.entry.context = 10 ∨ Engine.syscallNumber call.entry.context = 11 ∨ Engine.syscallNumber call.entry.context = 12
      · exact seekOrMappingQuiet inv.sourceFacts.machine.pid1.noKvm mapping ran
      · by_cases opened : Engine.syscallNumber call.entry.context = 2
        · rw [opened] at ran
          exact openQuiet inv.sourceFacts.machine ran
        · by_cases close : Engine.syscallNumber call.entry.context = 3
          · rw [close] at ran
            exact closeQuiet inv image call close ran
          · by_cases wrote : Engine.syscallNumber call.entry.context = 1
            · rw [wrote] at ran
              exact writeQuietOfLastClose lastSocketClose inv image call wrote ran
            by_cases exited : Engine.syscallNumber call.entry.context = 231
            · rw [exited] at ran
              exact exitGroupQuietOfLastClose lastSocketClose inv image call ran
            by_cases vector : Engine.syscallNumber call.entry.context = 20
            · rw [vector] at ran
              let mi := inv.sourceFacts.machine
              obtain ⟨_, _, fit⟩ := Sub.ChildFit.fit_at
                (Extra.KernelStop.pid1HoldsSockets_of_site lastSocketClose) inv mi image.1 call.selected
              exact writevQuietOfFit mi fit image call vector ran
            by_cases readv : Engine.syscallNumber call.entry.context = 19
            · rw [readv] at ran
              exact readvQuiet inv.sourceFacts.machine image call ran
            have entry := (inv.sourceFacts.machine.childCalls.engine.pending tid image.1 call image.2).1
            let nr := Engine.syscallNumber call.entry.context
            have arch : nr ≠ 158 := by
              intro h
              have args := entry.args
              change Engine.syscallNumber call.entry.context = 158 at h
              rw [h] at args
              change ((Engine.syscallArguments call.entry.context).arg1 == 0x1002) = true at args
              apply startup
              exact .inr ⟨h, by rw [beq_iff_eq.mp args]; rfl⟩
            have setTid : nr ≠ 218 := fun h => startup (.inl h)
            have ioctl : nr ≠ 16 := fun h => control (.inl h)
            have allowed : nr.toNat ∈ ([0,1,2,3,8,9,10,11,12,16,19,20,158,218,231] : List Nat) := entry.allowed
            simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
            have zero : nr = 0 := by
              simp only [not_or] at mapping
              obtain ⟨_, _, _, _, _⟩ := mapping
              rcases allowed with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
                have eq := congrArg (BitVec.ofNat 64) h <;> simp only [BitVec.ofNat_toNat] at eq
              all_goals first | exact eq | contradiction
            change Engine.syscallNumber call.entry.context = 0 at zero
            rw [zero] at ran
            exact scalarReadQuiet inv.sourceFacts.machine image call ran

/-- A final socket release is impossible while PID 1 retains each socket description.
The history implication is needed only for the close of PID 1's last descriptor. -/
theorem exitQuietOfLastClose (lastClose : Extra.KernelStop.Pid1SocketFiles.LastSocketCloseBeforeFork)
    {h s w answers tid task work r} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some task)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r) :
    QuietResult s r := by
  let mi := inv.sourceFacts.machine
  obtain ⟨_,_,fit⟩ := Sub.ChildFit.fit_at (Extra.KernelStop.pid1HoldsSockets_of_site lastClose)
    inv mi image.1 selected
  exact Sub.ChildFit.exit_quiet fit
    (Sub.ChildFit.Ready.of_lone (KernelFrame.loneChild mi found image.1) selected) ran

/-- A successful exit stage on an accepted engine reply preserves both peripheral logs. -/
theorem exitQuiet {h s w answers tid u es task work r} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es) (image : EngineAt s tid)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r) :
    QuietResult s r := by
  exact exitQuietOfLastClose lastSocketClose inv image selected found ran

/-- The descriptor frame supplied to the recorded child writer walk. -/
theorem writerStep : WriterStep := by
  refine writerStep_of_reply_resume ?_ (fun _ src step => writer_resume src.machine step)
  intro h s w u es answers inv src step
  apply writer_reply_of_targets inv src step
  intro actor r call _ ran _
  exact fun was pipe now => handler_pipeTargets src.machine call ran was pipe now

private theorem replyFrame {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (turn : engineTurn s (.reply answers) = true) (safe : Llama2c.PrefixConfined engineElf)
    (step : Engine.step P s (.reply answers) = .next u es) : ChildFrame ⟨s,.reply answers,u,es⟩ := by
  apply frameOfTurn src.machine src.extra.replay src.extra.prefixRest.noStarting safe turn step
  · rintro tid packet eq image call r pending ran
    cases eq
    exact syscallQuiet inv safe step image call r pending ran
  · rintro tid packet eq image selected task work r found phase ran
    cases eq
    exact exitQuiet inv step image selected found phase ran

set_option linter.unusedVariables false in
/-- Endpoint fields for an emitting reply, evaluated at the source cursor. The same frame
holds for every accepted engine reply. -/
theorem replyArrival {h s w answers u es} (inv : Invariant installed h s w)
    (turn : engineTurn s (.reply answers) = true) (safe : Llama2c.PrefixConfined engineElf)
    (stdio : ∀ c : Child, c.At s.external → PairedDescriptors c s.external)
    (step : Engine.step P s (.reply answers) = .next u es) (emit : Emitting h s (.reply answers))
    (edge : EdgeFacts installed ⟨s,.reply answers,u,es⟩) (target : MachineInv u) :
    Cleanup.ArrivalFacts h w ⟨s,.reply answers,u,es⟩ := by
  have frame := replyFrame inv inv.sourceFacts turn safe step
  exact replyArrival_of_mappings inv turn step frame (replyMonitor writerStep inv turn frame edge)
    edge target (replyParentMappings inv turn step)

theorem acceptedReply {h s w answers u es} (inv : Invariant installed h s w)
    (turn : engineTurn s (.reply answers) = true) (safe : Llama2c.PrefixConfined engineElf)
    (stdio : ∀ c : Child, c.At s.external → PairedDescriptors c s.external)
    (step : Engine.step P s (.reply answers) = .next u es) : ChildFacts h w ⟨s,.reply answers,u,es⟩ := by
  have src := inv.sourceFacts
  have frame := replyFrame inv src turn safe step
  by_cases quiet : NoEmission h s (.reply answers) u es
  · exact quietChildFacts inv src turn step frame quiet
  · have before := edgeFactsBefore inv src step
    have target := MachineInv.step_local inv src step before
    have facts := before.complete target.engineSockets
    have emit : Emitting h s (.reply answers) := by simpa [Emitting,step] using quiet
    have arrived := Cleanup.emitting_arrival inv src.machine target step emit facts
      (replyArrival inv turn safe stdio step emit facts target)
    exact ⟨frame,fun _ seen => childCaller turn seen,facts,replyMonitor writerStep inv turn frame facts,
      arrived.1,overflowOfTurn inv turn,arrived.2,target.pid1.pid1Quiet,target.pid1.pid1Process,target.pid1.noKvm⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases
