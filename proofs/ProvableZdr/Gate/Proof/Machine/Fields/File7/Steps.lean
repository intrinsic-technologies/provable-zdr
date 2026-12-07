import ProvableZdr.Gate.Proof.Sub.KfFields.File7Resume
import ProvableZdr.Gate.Proof.Sub.KfFields.File7ReplySource
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.OtherWriters
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelFileHistory
import ProvableZdr.Gate.Proof.Machine.Extra.Inode7Tail
import ProvableZdr.Gate.Proof.Machine.KernelFrame.MappingGrowth
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import LinuxUserProofs.VM.StackGrowthMerge
import ProvableZdr.Gate.Proof.Machine.Support
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.Proof.Invariant.TimerGenerated
import ProvableZdr.Gate.Proof.Files.DefaultRun
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Contracts.Coverage.Preservation
import ProvableZdr.Gate.Contracts.Coverage.Forward

/-! Forward machine field `Files.File7`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Fields
namespace File7

theorem boot {b s} (ok : BootOk installed gateElf b) (loaded : sBoot installed gateElf b = some s) :
    Files.File7 s.external :=
  Files.File7.boot ok loaded

private theorem run_omits_mapped {s u es inputs} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) (sid : AddressSpaceId) :
    OmitsModel s.external sid → OmitsModel u.external sid := by
  intro old
  let R := fun k v => SpaceMappedOmit k sid → SpaceMappedOmit v sid
  have attempt {v z : KernelState} {t} (i : StepInputs) (task : KernelData.UserExecution v.external t)
      (result : Attempt.run P v task i = .completed z ∨ Attempt.run P v task i = .syscall z ∨
        ∃ trap, Attempt.run P v task i = .trap trap z) : R v.external z.external := by
    apply Files.attempt_relation R (fun a b h => b (a h)) _ _ _ i task result
    · intro v z stamp fault ran
      obtain ⟨_, eq | ⟨_, _, _, _, _, _, eq⟩⟩ :=
        (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame v z stamp fault ran).changes
      all_goals rw [eq]; exact fun h => h
    · intro k v tid trap repair h
      unfold Attempt.repairWrite? at repair
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repair
      obtain ⟨_, _, _, _, _, _, _, _, mid, copy, rfl⟩ := repair
      unfold KernelData.copyFilePage at copy
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
      obtain ⟨_, _, ⟨_, b⟩, _, rfl⟩ := copy
      exact (show SpaceMappedOmit {k with backing := b} sid from h).modify _ _ (fun _ _ prior => prior.setPage _ _)
    · intro k v tid trap fails grow h
      obtain ⟨_, _, _, _, _, _, _, _, outcome, rfl⟩ := growStack?_eq_some grow
      exact stack_mapped h outcome
  have first := mapped_iff.mp old
  have last : SpaceMappedOmit u.external sid := by
    rcases Files.run_relation_or_trapped R (fun i t result => attempt i t result)
        (fun _ _ held => held) step with kept | ⟨_, task, mid, _, ref, _, _, ran, _, kept, edge⟩
    · exact kept first
    · obtain ⟨proc, sig, _, _, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
      have view := (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExit_view)
        mid.external ref.task.process proc (.killed sig true) (mid.external.threadsInOrder ref.task.process)
      have spaces : (VM.startGroupExitMembers mid.external ref.task.process proc (.killed sig true)
          (mid.external.threadsInOrder ref.task.process)).spaces = mid.external.spaces := congrArg Prod.fst view
      intro sp got
      apply kept first sp
      change mid.external.spaces.get? sid = some sp
      rw [← spaces]
      exact got
  exact mapped_iff.mpr last

/-- Instruction retries retain the exclusion of inode 7 from an individual address space. -/
theorem run_omits {h s w u es inputs size pages} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es)
    (found : s.external.fileSystem.contents.get? 7 = some (.known size pages))
    (sid : AddressSpaceId) : OmitsModel s.external sid → OmitsModel u.external sid := by
  exact run_omits_mapped mi step sid

private theorem run_domain_back {s u es inputs} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    ProcessDomain u.external none → ProcessDomain s.external none := by
  let R := fun (k v : KernelData) => ProcessDomain v none → ProcessDomain k none
  have attempt {s v : KernelState} {t} (i : StepInputs) (task : KernelData.UserExecution s.external t)
      (result : Attempt.run P s task i = .completed v ∨ Attempt.run P s task i = .syscall v ∨
        ∃ trap, Attempt.run P s task i = .trap trap v) : R s.external v.external := by
    obtain ⟨_, groups, threads⟩ := Files.attempt_processes ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i task result
    intro domain
    apply ProcessDomain.of_domains domain
    · intro tid present
      obtain ⟨row, was⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp present)
      have same := threads tid
      rw [show s.external.task? tid = some row from was, Option.map_some] at same
      obtain ⟨_, now, _⟩ := Option.map_eq_some_iff.mp same
      exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some now)
    · intro pid present
      rwa [groups]
  have enter {k v t} (caller : KernelData.UserExecution v t) (entry : SyscallEntry)
      (prior : R k v) : R k (v.setTask t {caller.task with phase := .syscall entry}) := by
    intro domain
    exact prior (domain.of_domains (fun _ mem => Std.TreeMap.mem_insert.mpr (.inr mem)) (fun _ mem => mem))
  rcases Files.run_relation_or_trapped R (fun i task result => attempt i task result)
      (fun caller entry prior => enter caller entry prior) step with
    kept | ⟨tid, task, mid, trap, ref, _, _, ran, _, _, edge⟩
  · exact kept
  · obtain ⟨proc, sig, group, child, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
    obtain ⟨after, found, _⟩ := Option.bind_eq_some_iff.mp
      (startGroupExit_commits mid.external group (.killed sig true) (mid.external.threadsInOrder ref.task.process))
    intro domain
    rcases domain.group ref.task.process (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some found)) with init | absent
    · exact (child init).elim
    · cases absent

theorem step_run_of_source {h s w u es inputs} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.run inputs) = .next u es) :
    Files.File7 u.external := by
  let mi := src.machine
  let frames := Timerfd.generated_frames
  have fs := (Files.run_default_frame frames.instruction mi.pid1.pid1Process mi.defaultActions step).filesystem
  have opened := Timerfd.run_files frames.instruction (Timerfd.saved_fp_view frames.fxsave)
    mi.pid1.pid1Process step
  obtain ⟨limits, cursor⟩ := (KernelFrame.run mi step).limits
  refine ⟨?_, ?_, ?_, limits ▸ mi.file7.limits, ?_⟩
  · simpa only [fs] using mi.file7.metadata
  · simpa only [fs] using mi.file7.metadataContents
  · simpa only [fs, opened] using mi.file7.ofd
  · intro size pages found
    rw [fs] at found
    have old := mi.file7.vm size pages found
    refine ⟨⟨fun row => Nat.lt_of_lt_of_le (old.layout.allocated row) cursor, old.layout.unique⟩,
      ?_, run_omits inv mi step found _ old.pid1Unmapped, ?_⟩
    · intro q tail
      cases row : pages[q / BackingStore.pageSize]? with
      | none => exact VM.fileByte_of_hole _ row
      | some p =>
        rw [VM.fileByte_of_page _ row, run_tail_byte_of_source inv src step found row, ← VM.fileByte_of_page _ row]
        exact old.canonical q tail
    · intro domain ⟨sid, sp⟩ member
      have prior := old.noMappings (run_domain_back mi step domain)
      apply run_omits inv mi step found sid _ sp (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
      intro before got
      exact prior (sid, before) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr got)

theorem step_reply_of_source {h s w u es answers} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es) :
    Files.File7 u.external := by
  refine Sub.KfFields.File7Reply.file7_reply_of_source Sub.CatalogFrames.catalogHandlerFrames ?_ inv src step
  intro h s w u es answers tid call inv src
  exact Quiet.Handlers.otherWriterFileEffect call inv src (Pid1Entries.modelFileWhole_holds inv src)

theorem step_resume_of_source {h s w u es tid answers} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    Files.File7 u.external :=
  Sub.KfFields.file7_resume_of_source Sub.CatalogFrames.catalogHandlerFrames inv src step

theorem step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    Files.File7 u.external :=
  (KernelFrame.schedule mi step).file7 mi.file7

theorem step_trigger {h s w u es id answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.trigger id answers) = .next u es) :
    Files.File7 u.external := by
  rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
  contradiction

theorem step_network {h s w u es id event} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Files.File7 u.external := by
  have view := LinuxUserProofs.EngineProjection.network_view step
  have machine := congrArg LinuxUserProofs.EngineProjection.EngineSocketView.machine view
  have fs : u.external.fileSystem = s.external.fileSystem :=
    congrArg (a₁ := (LinuxUserProofs.EngineProjection.engineSocketView u).machine)
      (a₂ := (LinuxUserProofs.EngineProjection.engineSocketView s).machine)
      (fun x : KernelState => x.external.fileSystem) machine
  have backing : u.external.backing = s.external.backing :=
    congrArg (a₁ := (LinuxUserProofs.EngineProjection.engineSocketView u).machine)
      (a₂ := (LinuxUserProofs.EngineProjection.engineSocketView s).machine)
      (fun x : KernelState => x.external.backing) machine
  have spaces : u.external.spaces = s.external.spaces :=
    congrArg (a₁ := (LinuxUserProofs.EngineProjection.engineSocketView u).machine)
      (a₂ := (LinuxUserProofs.EngineProjection.engineSocketView s).machine)
      (fun x : KernelState => x.external.spaces) machine
  have tasks : u.external.tasks = s.external.tasks :=
    congrArg (a₁ := (LinuxUserProofs.EngineProjection.engineSocketView u).machine)
      (a₂ := (LinuxUserProofs.EngineProjection.engineSocketView s).machine)
      (fun x : KernelState => x.external.tasks) machine
  have processes : u.external.processes = s.external.processes :=
    congrArg (a₁ := (LinuxUserProofs.EngineProjection.engineSocketView u).machine)
      (a₂ := (LinuxUserProofs.EngineProjection.engineSocketView s).machine)
      (fun x : KernelState => x.external.processes) machine
  have limits : Files.writerLimits u.external = Files.writerLimits s.external :=
    congrArg (a₁ := (LinuxUserProofs.EngineProjection.engineSocketView u).machine)
      (a₂ := (LinuxUserProofs.EngineProjection.engineSocketView s).machine)
      (fun x : KernelState => Files.writerLimits x.external) machine
  let maskFile (f : OpenFile) : OpenFile :=
    match f.target.testEpoll with
    | .is _ => {f with target := .epoll {}}
    | .isNot | .unknown => f
  have mask_injective {a b : OpenFile} (mapped : maskFile a = b)
      (bFile : b.target = .file 7) : a = b := by
    rcases a with ⟨aTarget, aRest⟩
    rcases b with ⟨bTarget, bRest⟩
    cases bFile
    cases aTarget <;> dsimp [maskFile] at mapped <;> cases mapped <;> rfl
  have writer_source {id : OpenFileId} {file : OpenFile}
      (found : u.external.openFiles.openFiles.get? id = some file)
      (target : file.target = .file 7) :
      ∃ source, s.external.openFiles.openFiles.get? id = some source ∧ source = file := by
    have fileView := congrArg (fun x : LinuxUserProofs.EngineProjection.EngineSocketView => x.file id) view
    change (u.external.openFiles.openFiles.get? id).map maskFile =
      (s.external.openFiles.openFiles.get? id).map maskFile at fileView
    rw [found] at fileView
    have mask_id : maskFile file = file := by
      dsimp [maskFile]
      rw [target]
      rfl
    simp only [Option.map_some, mask_id] at fileView
    have sourceView : (s.external.openFiles.openFiles.get? id).map maskFile = some file := fileView.symm
    cases source : s.external.openFiles.openFiles.get? id with
    | none => rw [source] at sourceView; contradiction
    | some sourceFile =>
      rw [source] at sourceView
      simp only [Option.map_some, Option.some.injEq] at sourceView
      have same : sourceFile = file := mask_injective sourceView target
      exact ⟨sourceFile, rfl, same⟩
  refine mi.file7.transport ?_ ?_ ?_ ?_ ?_
  · intro md found
    apply mi.file7.metadata md
    simpa only [fs] using found
  · intro md found
    have prior : s.external.fileSystem.metadata.get? 7 = some md := by
      simpa only [fs] using found
    have present := mi.file7.metadataContents md prior
    simpa only [fs] using present
  · intro id file md found target writable present
    obtain ⟨source, sourceFound, sourceEq⟩ := writer_source found target
    apply mi.file7.ofd id file md (sourceEq ▸ sourceFound) target writable
    simpa only [fs] using present
  · obtain ⟨lim, oldLimits⟩ := mi.file7.limits
    exact ⟨lim, limits.trans oldLimits⟩
  · intro size pages found
    have oldFound : s.external.fileSystem.contents.get? 7 = some (.known size pages) := by
      simpa only [fs] using found
    obtain ⟨layout, canonical, pid1Unmapped, noMappings⟩ := mi.file7.vm size pages oldFound
    refine ⟨backing ▸ layout, backing ▸ canonical, ?_, ?_⟩
    · intro sp found pair member page named
      apply pid1Unmapped sp
      · simpa only [KernelData.space?, spaces] using found
      · exact member
      · exact named
    · intro domain
      have sourceDomain : ProcessDomain s.external none := by
        apply ProcessDomain.of_domains domain
        · intro t found
          rw [tasks]
          exact found
        · intro p found
          rw [processes]
          exact found
      simpa only [VM.NoFileMappings, spaces] using noMappings sourceDomain

theorem step_reapExternal {h s w u es pid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reapExternal pid) = .next u es) :
    Files.File7 u.external := by
  obtain ⟨_, facts⟩ := mi.procs
  rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
  contradiction

end File7
end Fields

end ProvableZdr.Gate.Proof
