import ProvableZdr.Gate.Proof.Machine.Extra.PipeRetryFinish
import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.JointFacts

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The scalar or vector write keeps a blocking open file, a live pipe, and the
caller's readable ranges, including when stack growth repeats the operation. -/
theorem pipe_write_inputs {h s tid t entry wait file bs n done k} (mi : MachineInv s) (field : KernelStop h s)
    (found : s.external.task? tid = some t) (blocked : t.phase = .blocked entry wait)
    (gate : tid = pid1 ∨ childExecutable s tid ≠ some 4) (kind : PipeWriter file wait bs n done)
    (grown : KernelFrame.Grows s.external k) :
    let active := pipeRetryCaller k tid t entry
    let caller := {t with phase := Task.Phase.syscall entry}
    ∃ opened id pipe sp, active.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe id ∧
      active.pipe? id = some pipe ∧ opened.hasFlag Files.OpenFlags.O_NONBLOCK = false ∧
      active.currentSpace? = some sp ∧ PipeFiles file k ∧ copyRanges active caller .read bs done n ∧
      s.external.openFiles.openFiles.get? file = some opened ∧ active.pipeHasReader id = s.external.pipeHasReader id := by
  intro active caller
  obtain ⟨_,facts⟩ := mi.procs
  have valid := (privconst% ProvableZdr.Gate.Proof.MachineProcsSleep ProvableZdr.Gate.Proof.Procs.blocked_valid) facts.tasks found blocked
  have has : (s.external.openFiles.openFiles.get? file).any (fun f => f.target.testPipe matches .is _) = true := by
    cases kind with
    | scalar => exact valid
    | vector => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1).1
  obtain ⟨opened,fileRow,pipeTarget⟩ := (Option.any_eq_true _ _).mp has
  obtain ⟨id,target⟩ : ∃ id, opened.target = .pipe id := by
    cases shape : opened.target <;> simp [shape,OpenTarget.testPipe] at pipeTarget <;> exact ⟨_,rfl⟩
  have live := field.files file opened fileRow
  rw [target] at live
  obtain ⟨pipe,atPipe⟩ := Option.isSome_iff_exists.mp live
  have held := field.held _ _ _ found (show t.heldWait = some wait by simp [Task.heldWait,blocked])
  obtain ⟨actual,atFile,noFlag⟩ := held file (by cases kind <;> simp [Wait.references])
  cases Option.some.inj (fileRow.symm.trans atFile)
  have before := (field.blocked _ _ _ _ found blocked gate).1
  have ranges : copyRanges s.external t .read bs done n := by cases kind <;> exact before
  have moved := CopyGrowth.copyRanges_after_growth grown ranges
  obtain ⟨_,start⟩ := (KernelFrame.task_resources facts.tasks found (by simp [Task.holdsResources,Task.exitWork,blocked])).2.1
  obtain ⟨sp,atSpace⟩ := Option.isSome_iff_exists.mp
    ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry ProvableZdr.Gate.Proof.Extra.KernelStop.growth_space)
      grown (Option.isSome_of_eq_some start))
  have tables := grown.induct_state (A := Contracts.Attempt.SameTables s.external) (.refl _) fun v i a len r _ old =>
    old.trans (Contracts.Attempt.sameTables_grow v i a len r.permissions r.kind)
  have pipes : k.pipes = s.external.pipes := grown.induct_state (A := fun u => u.pipes = s.external.pipes) rfl
    (by intro v i a len r _ old; unfold StackGrowth.grow; split <;> exact old)
  have fileNow : k.openFiles.openFiles.get? file = some opened := by rw [tables.openFiles]; exact fileRow
  have cur : active.currentTask? = some caller := by change (KernelData.setTask _ tid caller).task? tid = _; simp [task?_setTask]
  refine ⟨opened,id,pipe,sp,fileNow,target,?_,noFlag id target,?_,?_,moved,fileRow,?_⟩
  · change k.pipes[id]? = _; rw [pipes]; exact atPipe
  · simp only [KernelData.currentSpace?,cur,Option.bind_some]; exact atSpace
  · refine ⟨⟨opened,id,fileNow,target⟩,?_,Contracts.Attempt.noKvm_of_tables mi.pid1.noKvm tables.openFiles tables.kvm⟩
    intro key op seen ep eq
    rw [tables.openFiles] at seen
    have usable := field.files _ _ seen
    rw [eq] at usable; exact usable
  · change k.pipeHasReader id = _
    simp only [KernelData.pipeHasReader,tables.openFiles,KernelData.pipe?,pipes]

/-- Stack growth keeps the pipe table. -/
theorem _root_.ProvableZdr.Gate.Proof.Extra.PipesInside.growth {s k : KernelData} (inside : Extra.PipesInside s)
    (grown : KernelFrame.Grows s k) : Extra.PipesInside k := by
  have pipes : k.pipes = s.pipes := grown.induct_state (A := fun u => u.pipes = s.pipes) rfl
    (by intro v i a len r _ old; unfold StackGrowth.grow; split <;> exact old)
  intro id q found
  rw [KernelData.pipe?,pipes] at found
  exact inside id q found

/-- The retried write's pipe has no read end outside the model, so the `O_DIRECT` packet gap
(`ProvableZdr.Gate.FrameProofs.PipePass.directGap`) is closed for it. Stack growth keeps the pipe table. -/
theorem pipe_write_outside {s : KernelState} {k tid t entry id pipe} (inside : Extra.PipesInside s.external)
    (grown : KernelFrame.Grows s.external k) (live : (pipeRetryCaller k tid t entry).pipe? id = some pipe) :
    pipe.externalReaders = 0 :=
  inside.growth grown id pipe live

end ProvableZdr.Gate.Proof.Extra.KernelStop
