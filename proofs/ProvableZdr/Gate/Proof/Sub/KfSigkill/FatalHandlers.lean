import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalExitGroup
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalKill
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalIOChild
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalExec
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalGoodSimple
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvHandlers

/-! # Every observed reply handler keeps the child's statuses (`HandlerFamily`)

The caller is PID 1 or the child (the domain). By number (the case structure of `handlerKill_of`,
`ReplyCurrentHandlers.lean`):

* PID 1 (`Pid1CallRegisters`): the scalar handlers (`simple_g`, `ioctl_g`, `socket_g`, `clock_g`),
  its transfers (`transfer_pid1_g`), its `kill` (`kill_g`); its `fork` is excluded by the family;
* the child before its exec (`ChildWrapperEntry`, the eight gate numbers): the scalar handlers, its
  `write` to a pipe with a reader (`write_child_g_when`, from `ChildWriteReader`), its `execve`
  (`execve_g`) and its `exit_group` (`exit_group_g`).

Every handler other than `exit_group` reports no exit (`HandlerExitFree`); only the child's
`execve` can die in the loader. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk

/-- S2, restated (`PreExecWriteReader` with an open descriptor of a pending `write` a pipe): a
pre-exec child's `write` names a descriptor that, if open, is a pipe with a reader; a pipe write
it is blocked in has a reader. -/
def ChildWriteReader : Prop :=
  ∀ {h s w tid}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    childExecutable s tid ≠ some 4 →
    (∀ (call : KernelData.PendingSyscall s.external tid),
      Engine.syscallNumber call.entry.context = 1 → ∀ file,
      descriptorFile? s tid ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat =
        some file → ∃ id, file.target = .pipe id ∧ s.external.pipeHasReader id = true) ∧
    (∀ task entry f b n done file id, s.external.task? tid = some task →
      task.phase = .blocked entry (.pipeWrite f b n done) →
      s.external.openFiles.openFiles.get? f = some file → file.target = .pipe id →
      s.external.pipeHasReader id = true)

private theorem pid1Catalog : ∀ n ∈ [0, 1, 2, 3, 9, 16, 34, 41, 42, 57, 61, 62, 228, 230, 293, 318],
    n ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318] ∨
    n ∈ [0,1,19,20] ∨ n = 16 ∨ n = 41 ∨ n = 57 ∨ n = 62 ∨ n = 228 := by
  decide

private theorem childCatalog : ∀ n ∈ childGateNumbers,
    n ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318] ∨ n = 1 ∨ n = 59 ∨ n = 231 := by
  decide

/-- The child's open descriptor, read through the selected kernel's tables. -/
theorem descriptorFile_of_current {s : KernelState} {tid : Tid} {task : Task} {fd : Nat}
    {table : FileTable} {e : DescriptorEntry} {file : OpenFile}
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (tab : s.external.currentFileTable? = some table) (de : table.descriptors.get? fd = some e)
    (of : s.external.openFiles.openFiles.get? e.openFileId = some file) :
    descriptorFile? s tid fd = some file := by
  have t : s.external.fileTable? task.fileTable = some table := by
    simpa [KernelData.currentFileTable?, KernelData.currentTask?, current, found] using tab
  have de' : table.descriptors[fd]? = some e := by simpa only [Std.TreeMap.get?_eq_getElem?] using de
  have of' : s.external.openFiles.openFiles[e.openFileId]? = some file := by
    simpa only [Std.TreeMap.get?_eq_getElem?] using of
  simp [descriptorFile?, found, t, de', of']

/-- `HandlerFamily`, from the child's write facts. -/
theorem handlerFamily_when {voluntary} (writer : ChildWriteReader) : HandlerFamilyWhen voluntary := by
  intro h s w answers t tid L call r inv src other gate dom current pending ran notFork loaderL permit
  have mi := src.machine
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  have who : t = pid1 ∨ t = tid := by
    rcases dom.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr
        (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
          Option.isSome_of_eq_some found)) with one | child
    · exact .inl one
    · exact .inr (Option.some.inj child)
  have notLoader : Engine.syscallNumber call.entry.context ≠ 59 →
      ¬ HandlerLoader tid t (Engine.syscallNumber call.entry.context) r :=
    fun ne l => ne l.2.1
  by_cases group : (Engine.syscallNumber call.entry.context).toNat = 231
  · have n : Engine.syscallNumber call.entry.context = 231 := BitVec.eq_of_toNat_eq group
    obtain ⟨tt, gs, out, ok⟩ := exit_group_g (L := L) inv mi facts.leaders dom call n ran
    have allowed : voluntary := permit tt n
    have unrestricted : voluntary = True := propext ⟨fun _ => trivial, fun _ => allowed⟩
    subst voluntary
    refine ⟨gs, fun st mem => ⟨out, tt, ok st mem⟩, fun l => ?_⟩
    exact absurd l (notLoader (by rw [n]; decide))
  have quiet := handlerExitFree call inv mi pending group ran
  have noExit : ∀ st, Event.exit tid.toProcessId st ∈ r.events → r.outcome = .exits ∧ t = tid ∧
      (Good ⟨L, voluntary⟩ tid s.external → ConditionalStatus ⟨L, voluntary⟩ st ∧
        ((r.kernel.process? tid.toProcessId).isSome = true →
          (r.kernel.process? tid.toProcessId).bind Process.exitStatus = some st)) :=
    fun st mem => absurd mem (quiet _ st)
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  rcases who with rfl | rfl
  · -- PID 1
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rcases pid1Catalog _ listed with simple | io | ioctl | socket | fork | kill | clock
    · refine ⟨simple_g (.refl _) mi.sockets simple ran, noExit, fun l => absurd l (notLoader ?_)⟩
      intro n59; rw [n59] at simple; simp at simple
    · refine ⟨transfer_pid1_g other current ready mi.sockets (ChildCases.callerTargets mi call) io ran,
        noExit, fun l => absurd l (notLoader ?_)⟩
      intro n59; rw [n59] at io; simp at io
    · have n : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq ioctl
      exact ⟨ioctl_g (.refl _) (ChildCases.ioctlSite mi call n) (n ▸ ran), noExit,
        fun l => absurd l (notLoader (by rw [n]; decide))⟩
    · have n : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq socket
      exact ⟨socket_g (.refl _) (n ▸ ran), noExit, fun l => absurd l (notLoader (by rw [n]; decide))⟩
    · exact absurd fork (notFork rfl)
    · have n : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq kill
      exact ⟨kill_g inv facts.leaders dom call kill (n ▸ ran), noExit,
        fun l => absurd l (notLoader (by rw [n]; decide))⟩
    · have n : Engine.syscallNumber call.entry.context = 228 := BitVec.eq_of_toNat_eq clock
      exact ⟨clock_g (.refl _) (n ▸ ran), noExit, fun l => absurd l (notLoader (by rw [n]; decide))⟩
  · -- the child before its exec
    have resumable : (Extra.taskResume? s t).isSome = true := by
      simp [Extra.taskResume?, found, phase]
    have notEngine := gate resumable
    have listed := (mi.childCalls.gate.pending t other call notEngine).allowed
    rcases childCatalog _ listed with simple | write | exec | exitG
    · refine ⟨simple_g (.refl _) mi.sockets simple ran, noExit, fun l => absurd l (notLoader ?_)⟩
      intro n59; rw [n59] at simple; simp at simple
    · have n : Engine.syscallNumber call.entry.context = 1 := BitVec.eq_of_toNat_eq write
      have reader : ∀ table e file, s.external.currentFileTable? = some table →
          table.descriptors.get? ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat =
            some e →
          s.external.openFiles.openFiles.get? e.openFileId = some file →
          ∃ id, file.target = .pipe id ∧ s.external.pipeHasReader id = true :=
        fun table e file tab de of => (writer inv src other notEngine).1 call n file
          (descriptorFile_of_current current found tab de of)
      exact ⟨write_child_g_when current ready reader (n ▸ ran), noExit,
        fun l => absurd l (notLoader (by rw [n]; decide))⟩
    · have n : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq exec
      obtain ⟨gs, ld⟩ := execve_g (L := ⟨L, voluntary⟩) inv mi call n ran (fun l => loaderL ⟨rfl, n, l⟩)
      exact ⟨gs, noExit, fun l => ld l.2.2⟩
    · exact absurd exitG group

theorem handlerFamily_of (writer : ChildWriteReader) : HandlerFamily := by
  intro h s w answers t tid L call r inv src other gate dom cur pending ran noFork loader
  exact handlerFamily_when (voluntary := True) writer call inv src other gate dom cur pending ran noFork
    loader (fun _ _ => trivial)

/-- `HandlerFamily`. -/
theorem handlerFamily (writer : ChildWriteReader) : HandlerFamily := handlerFamily_of writer

end ProvableZdr.Gate.Proof.KfSigkill
