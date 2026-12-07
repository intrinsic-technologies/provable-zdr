import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterRunFrame

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Sub.ChildExecPath KernelFrame CallSetup Census

/-- The reporter's mapped pages remain private to the child and have no file-backed regions. -/
structure PrivateSpace (s : KernelState) (tid : Tid) : Prop where
  mapped : PrivateMappings s tid
  regions : ChildRegions s tid

theorem PrivateSpace.fileFrame {s u tid} (old : PrivateSpace s tid) (mem : ForkMemory s tid)
    (alloc : PageAlloc s.external) (other : tid ≠ pid1) (f : ParentFileMemory s.external u.external) : PrivateSpace u tid :=
  ⟨f.still_private alloc other mem old.regions old.mapped,f.still_regions alloc other mem old.regions⟩

/-- The writer may replace bytes on its own page, and SYSCALL replaces its task record; each
keeps the same virtual mappings. The accepted page frame supplies physical isolation. -/
theorem PrivateSpace.of_spaces {s u tid} (old : PrivateSpace s tid) (pages : PageFrame s.external u.external)
    (spaces : u.external.spaces = s.external.spaces) : PrivateSpace u tid := by
  have prior {t sp} (hit : u.external.task? tid = some t) (atVM : u.external.space? t.space = some sp) :
      ∃ b, s.external.task? tid = some b ∧ s.external.space? b.space = some sp := by
    obtain ⟨b,was,same⟩ := pages.tasks _ _ hit
    exact ⟨b,was,by simpa only [KernelData.space?,spaces,same] using atVM⟩
  refine ⟨?_,?_⟩
  · intro t hit sp vm a m pb mapped back
    obtain ⟨b,was,before⟩ := prior hit vm
    exact (old.mapped _ was _ before a m pb mapped back).of_frame pages
  · intro t hit sp vm
    obtain ⟨b,was,before⟩ := prior hit vm
    exact old.regions _ was _ before

theorem PrivateSpace.self_run {s u tid p i es j} (old : PrivateSpace s tid) (mi : MachineInv s)
    (frame : Frame s tid p) (saved : SavedOperands s tid p) (held : Holds rules tid p (.reporter j) s)
    (owner : KernelData.UserExecution s.external tid) (step : Engine.step P s (.run i) = .next u es)
    (small : p.statusFd < 8) : PrivateSpace u tid ∧ Frame u tid p ∧ SavedOperands u tid p := by
  obtain ⟨⟨next,spaces⟩,args⟩ := self_run_with_spaces held frame saved owner step small
  exact ⟨old.of_spaces ((KernelFrame.run mi step).pages mi.peerPages.2) spaces,next,args⟩

theorem PrivateSpace.schedule {s u tid pick es} (old : PrivateSpace s tid) (mi : MachineInv s)
    (step : Engine.step P s (.schedule pick) = .next u es) : PrivateSpace u tid :=
  let f := KernelFrame.schedule mi step
  old.of_spaces (f.pages mi.peerPages.2) f.stored.spaces

private theorem parentRunFiles {h s w u i es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (parent : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    ParentFileMemory s.external u.external := .of_parent
  ⟨(KernelFrame.run src.machine step).pages,fun _ off => parent_run_space inv src.machine parent step off,
    fun _ pg off bound => (pg.parent_run inv src.machine parent.1 step).2 off bound⟩

/-- An accepted PID-1 instruction preserves the child's private bytes and dormant registers.
The measured PID-1 controls on an ordinary successor supply only the shared processor fields. -/
theorem parent_run {h s w u i es tid p} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (parent : Control.selected s) (old : Frame s tid p) (saved : SavedOperands s tid p)
    (space : PrivateSpace s tid) (step : Engine.step P s (.run i) = .next u es)
    (controls : Control.selected u → ∀ t, u.external.task? tid = some t → VM.ProcessorReady u ∧ VM.SyscallSetup u) :
    Outside u tid ∨ (PrivateSpace u tid ∧ Frame u tid p ∧ SavedOperands u tid p) := by
  cases found : u.external.task? tid with
  | none => exact .inl (fun _ hit => by rw [found] at hit; contradiction)
  | some t =>
    have files := parentRunFiles inv src parent step
    obtain ⟨_,was,_⟩ := (files.pages src.machine.peerPages.2).tasks _ _ found
    have finish (cur : u.external.current = some pid1) (cpu : VM.ProcessorReady u ∧ VM.SyscallSetup u) :
        PrivateSpace u tid ∧ Frame u tid p ∧ SavedOperands u tid p := by
      have same := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.parent_run_task) src.machine other parent.1 cur step
      have stored : taskResume? u tid = taskResume? s tid := by
        cases ph : t.phase <;> simp [taskResume?,found,←same,ph,cur,parent.1,Ne.symm other]
      have read := files.task_read src.machine.peerPages.2 other old.memory space.regions space.mapped found
      refine ⟨space.fileFrame old.memory src.machine.peerPages.2 other files,
        ⟨files.fork_memory src.machine.peerPages.2 other space.regions space.mapped old.memory,
          ⟨fun _ _ => cpu,?_⟩, fun r hr => old.stack r (stored ▸ hr),
          old.session.transport (fun r hr => ⟨r,stored ▸ hr,rfl⟩) (fun _ _ _ => read _)⟩,saved.of_saved stored read⟩
      intro task ht
      have before := old.cpu.thread task (same ▸ ht)
      cases ph : task.phase <;> rw [ph] at before <;> try exact before
      exact fun selected => (other (Option.some.inj (selected.symm.trans cur))).elim
    apply Or.inr
    rcases pid1_run_row_or_syscall inv parent step with row | ⟨_,_,_,_,issued⟩
    · have active : Control.selected u := ⟨row.current.trans parent.1,row.task ▸ parent.2⟩
      exact finish active.1 (controls active _ found)
    · obtain ⟨_,_,states,_⟩ := Pid1Prov.measuredSyscall_pending inv parent issued.site step
      have source := old.cpu.cpu _ was
      apply finish (states ▸ parent.1)
      rw [states]
      exact ⟨(VM.processorReady_afterSyscall source.1 i.bits).external _,⟨source.2.lstar,source.2.sce⟩⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep
