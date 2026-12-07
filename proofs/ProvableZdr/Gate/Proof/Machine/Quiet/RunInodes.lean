import ProvableZdr.Gate.Proof.Machine.Quiet.ResumeInodes

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Retry

/-- A generated write retains all inode bytes and the condition on subsequent writes. -/
def SealedInodes (k u : KernelData) : Prop :=
  FilePagesSealed k → Files.InodeFrame k u ∧ FilePagesSealed u

theorem SealedInodes.refl (k : KernelData) : SealedInodes k k := fun sealed => ⟨.refl k, sealed⟩

theorem SealedInodes.trans {a b c : KernelData} (x : SealedInodes a b) (y : SealedInodes b c) :
    SealedInodes a c := fun sealed =>
  let ⟨f, s⟩ := x sealed
  let ⟨g, t⟩ := y s
  ⟨f.trans g, t⟩

/-- Replacing a task, e.g. trapping the current user task, keeps the files and the seal. -/
theorem SealedInodes.setTask (k : KernelData) (tid : Tid) (t : Task) : SealedInodes k (k.setTask tid t) :=
  fun sealed => ⟨⟨rfl, fun _ _ _ _ => rfl⟩, sealed.same rfl rfl rfl⟩

/-- The two CPU operations called by the engine and by signal-frame creation. -/
structure CpuInodes : Prop where
  step : Files.GeneratedStepRelation SealedInodes
  saveFp {s u : KernelState} {addr} :
    Signal.Frame.saveFpArea P s addr = .ok u → SealedInodes s.external u.external

/-- Kernel user-copy, page-copy and stack-growth facts shared with raw syscall handlers. -/
structure MemoryInodes : Prop where
  stores : SealedStores
  growth : SealedGrowth

private theorem generatedFiles {k u} (one : SealedInodes k u) (frame : Files.GeneratedExternal k u) :
    FileEffect k u := by
  intro pre free
  obtain ⟨io,post⟩ := one pre
  refine ⟨io,post,?_⟩
  obtain ⟨_, same | ⟨_,_,_,_,_,_,same⟩⟩ := frame.changes <;> rw [same] <;> exact ⟨free.files,free.vms⟩

private theorem fileControl (mem : MemoryInodes) (base : KernelData) : Signals.SignalControl (FileEffect base) where
  copy run old := old.trans (.store mem.stores (StoreEdits.copy run))
  cow old := old.trans (.store mem.stores (StoreEdits.pages _ _ _ _))
  growFor := by
    intro k t a n g old
    unfold Signal.Frame.growFor
    split
    · split <;> first | exact old |
        exact old.trans (mem.growth k t.space _ _ _ _ (fun sealed => sealed.accessOutcome_unshared ‹_›))
    · exact old
    · exact old
  modify _ _ old := old.trans (.of_tables rfl)
  set _ _ old := old.trans (.of_tables rfl)
  process _ _ old := old.trans (.of_tables rfl)
  mask := by
    intro k tid mask old
    unfold KernelData.setSignalMask
    simp only [Id.run]
    split <;> try exact old
    split <;> first | exact old.trans (.of_tables rfl)
                    | exact old.trans (.of_tables (ExitEffects.retarget k tid _ _))

private theorem fpFiles (cpu : CpuInodes) (base : KernelData) :
    Signals.SavedFp (FileEffect base) P := by
  intro s u addr saved old
  have keep := cpu.saveFp saved
  letI : X86.Machine.Bindings := P.bindings
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate⟩
  unfold Signal.Frame.saveFpArea at saved
  cases ran : (X86.Instructions.Operations.FXSAVE true s.DS addr 64).run s with
  | mk result after =>
    rw [ran] at saved
    cases result with
    | ok v =>
      cases v; cases saved
      have g := Generated.generated_fp_frame P s u addr ran
      exact old.trans (generatedFiles keep ⟨g.changes,g.cursor⟩)
    | error reason => cases reason <;> contradiction

theorem fatalFiles (mem : MemoryInodes) (base : KernelData) : Signals.FatalView (FileEffect base) := by
  intro s pid status es forced old
  rw [Files.fatal_delivery_eq]
  let first := if forced then s.external.clearUnkillable pid else s.external
  have enter : FileEffect base first := by
    apply old.trans
    unfold first KernelData.clearUnkillable
    repeat first | exact .of_tables rfl | split
  change Signals.ViewPost _ (match Syscalls.runOutcome first [] (Exit.fatal pid status) with
    | .ok r => .next {s with external := r.kernel} (es ++ r.events)
    | .error stop => .ofStop .unsupportedForm stop)
  cases accepted : Syscalls.runOutcome first [] (Exit.fatal pid status) with
  | error stop => cases stop <;> trivial
  | ok r =>
    obtain ⟨c, body, kernel⟩ := Walk.runOutcome_ok accepted
    change FileEffect base r.kernel
    rw [kernel]
    have end_ := ExitEffects.fatal first pid status (ctx := {kernel := first, answers := [], cpu := {}}) (.tables rfl) body
    exact enter.trans (fileEffect_exit mem.stores end_)

theorem deliverFiles (mem : MemoryInodes) (cpu : CpuInodes) {s u : KernelState} {tid es intr g out}
    (step : Engine.deliverSignals P s tid es intr g = .next u out) : FileEffect s.external u.external := by
  letI := fileControl mem s.external
  have post := Signals.deliverSignals (s := s) (I := FileEffect s.external) (.refl _)
    (fpFiles cpu s.external) (fatalFiles mem s.external) tid es intr g
  rw [step] at post
  exact post

theorem enterFiles (mem : MemoryInodes) (cpu : CpuInodes) {s u : KernelState} {tid sig act info es out}
    (step : Engine.enterHandler P s tid sig act info es = .next u out) : FileEffect s.external u.external := by
  letI := fileControl mem s.external
  have post := Signals.enterHandlerGrowing (s := s) (I := FileEffect s.external) (.refl _)
    (fpFiles cpu s.external) (fatalFiles mem s.external) tid sig act info es {}
  change (Engine.enterHandlerGrowing P s tid sig act info es {}).1 = _ at step
  rw [step] at post
  exact post

theorem attemptFiles (mem : MemoryInodes) (cpu : CpuInodes) {s u : KernelState} {tid} (i : StepInputs)
    (owner : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s owner i = .completed u ∨ Attempt.run P s owner i = .syscall u ∨
      ∃ trap, Attempt.run P s owner i = .trap trap u) : FileEffect s.external u.external := by
  apply Files.attempt_relation FileEffect FileEffect.trans (fun s u stamp fault step =>
    generatedFiles (cpu.step s u stamp fault step) (FrameProofs.generatedPlatformFrame s u stamp fault step)) _ _ i owner ran
  · intro k u tid trap repair
    unfold Attempt.repairWrite? at repair
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repair
    obtain ⟨_,_,_,_,_,_,_,_,next,copy,rfl⟩ := repair
    exact (FileEffect.store mem.stores (.page copy)).trans (.of_tables rfl)
  · intro k u tid trap fails grow
    obtain ⟨_,_,task,start,count,perm,kind,_,out,rfl⟩ := growStack?_eq_some grow
    exact (mem.growth k task.space start count perm kind (fun sealed => sealed.outcome_unshared out)).trans
      (.of_tables rfl)

/-- Normal steps, retries, syscall entry and synchronous signal/trap delivery all preserve inodes. -/
theorem runFiles (mem : MemoryInodes) (cpu : CpuInodes) {s u : KernelState} {i es}
    (step : Engine.step P s (.run i) = .next u es) : FileEffect s.external u.external := by
  letI := fileControl mem s.external
  obtain plain | ⟨_,_,after,trap,ref,_,_,_,_,h,delivered⟩ := Files.run_relation_or_trapped FileEffect
    (fun inputs owner => attemptFiles mem cpu inputs owner) (fun _ _ h => h.trans (.of_tables rfl)) step
  · exact plain
  · have post := Signals.trapped h (fpFiles cpu s.external) (fatalFiles mem s.external) ref trap i.failingFrameGrowths
    rw [delivered] at post
    exact post

theorem scheduleFiles (mem : MemoryInodes) (cpu : CpuInodes) {s u : KernelState} {tid es}
    (step : Engine.step P s (.schedule tid) = .next u es) : FileEffect s.external u.external := by
  have switched {k} (sw : Switch s.external k) : FileEffect s.external k := by
    have same := congrArg ExitNotify.resources sw.fields
    exact .of_tables same
  apply KernelFrame.switch_end_of (R := FileEffect s.external) _ step
  constructor
  · exact switched
  · intro v last t events out intr sw ran
    exact (switched sw).trans (deliverFiles mem cpu ran)
  · intro v last pid status out sw ran sel
    have post := fatalFiles mem s.external v pid status [] false (switched sw)
    rw [ran] at post
    exact (show FileEffect s.external last.external from post).trans (.of_tables rfl)

end ProvableZdr.Gate.Proof.Quiet
