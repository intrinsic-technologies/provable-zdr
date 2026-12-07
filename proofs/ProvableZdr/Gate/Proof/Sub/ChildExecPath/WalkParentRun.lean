import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkSchedule
import ProvableZdr.Gate.Proof.Pid1Prov.IssueSource
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack KernelFrame CallSetup Census

private def PeerTask (tid : Tid) (k u : KernelData) : Prop :=
  k.current = some pid1 → u.current = some pid1 ∧ u.task? tid = k.task? tid

private theorem attempt_peer {s u : KernelState} {actor tid} (other : tid ≠ pid1)
    (i : StepInputs) (ref : KernelData.UserExecution s.external actor)
    (ran : Attempt.run P s ref i = .completed u ∨ Attempt.run P s ref i = .syscall u ∨ ∃ trap, Attempt.run P s ref i = .trap trap u) :
    PeerTask tid s.external u.external := by
  intro parent
  cases Option.some.inj (parent.symm.trans ref.selected)
  let Q (k : KernelData) := k.current = some pid1 ∧ k.task? tid = s.external.task? tid
  apply Procs.attempt_invariant Q pid1 _ _ _ i ref ran ⟨parent,rfl⟩
  · intro a b stamp fault edge before
    obtain ⟨back,eq | ⟨id,t,trap,cur,_,_,eq⟩⟩ := (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame a b stamp fault edge).changes
    · exact eq ▸ before
    · change a.external.current = some id at cur
      cases Option.some.inj (cur.symm.trans before.1)
      rw [eq]; exact ⟨before.1,by rw [task?_setTask,ite_eq_right (Ne.symm other)]; exact before.2⟩
  · intro k v trap t before row phase repaired
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    obtain ⟨tasks,current⟩ := Procs.copyFilePage_tables copy
    exact ⟨current.trans before.1,by
      rw [task?_modifyTask,ite_eq_right (Ne.symm other)]
      simpa only [KernelData.task?,tasks] using before.2⟩
  · intro k v trap fails t before row phase grown
    obtain ⟨_,_,task,start,count,perm,kind,_,_,rfl⟩ := growStack?_eq_some grown
    obtain ⟨tasks,current⟩ := Procs.grow_tables k task.space start count perm kind
    exact ⟨current.trans before.1,by
      rw [task?_modifyTask,ite_eq_right (Ne.symm other)]
      simpa only [KernelData.task?,tasks] using before.2⟩

private theorem parent_run_task {s u : KernelState} {tid i es} (mi : MachineInv s) (other : tid ≠ pid1)
    (atS : s.external.current = some pid1) (atU : u.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) : u.external.task? tid = s.external.task? tid := by
  have result := Files.run_relation_or_trapped (PeerTask tid) (fun input ref ran => attempt_peer other input ref ran)
    (fun caller entry before sel => by
      obtain ⟨cur,old⟩ := before sel
      cases Option.some.inj (caller.selected.symm.trans cur)
      exact ⟨cur,by rw [task?_setTask,ite_eq_right (Ne.symm other)]; exact old⟩) step
  rcases result with frame | ⟨_,actor,mid,trap,ref,_,_,ran,_,frame,fatal⟩
  · exact (frame atS).2
  · obtain ⟨proc,signal,_,_,eq⟩ := accepted_trap_groupExit mi actor ran ref fatal
    have idle : u.external.current = none := eq ▸ rfl
    exact (nomatch idle.symm.trans atU)

/-- At a parent instruction, the actual child task remains off the processor.
The census supplies PID 1's next controls in both the user and pending cases. -/
theorem PathState.parent_run {h s w u tid i es v p j} (old : PathState s tid) (inv : Invariant installed h s w)
    (mi : MachineInv s) (after_ : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v)
    (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (parent : Control.selected s) (step : Engine.step P s (.run i) = .next u es) : PathState u tid := by
  cases found : u.external.task? tid with
  | none => exact .absent found
  | some t =>
    let files : ParentFileMemory s.external u.external := .of_parent
      ⟨(KernelFrame.run mi step).pages,fun _ off => parent_run_space inv mi parent step off,
       fun _ page off bound => (page.parent_run inv mi parent.1 step).2 off bound⟩
    obtain ⟨before,was,_⟩ := (files.pages mi.peerPages.2).tasks _ _ found
    have initial := ThreadRows.source old held was
    have finish (cur : u.external.current = some pid1) (cpu : VM.ProcessorReady u) (setup : VM.SyscallSetup u) :
        PathState u tid := by
      have same := parent_run_task mi other parent.1 cur step
      apply ThreadRows.target (s := s) (tid := tid) (u := u) _ (old.storage.fileFrame mi.peerPages.2 other files)
        (fun _ _ _ => files.task_read mi.peerPages.2 other old.storage.memory old.storage.regions old.storage.isolated found _)
      exact ⟨cpu,setup,fun task hit => initial.stored _ (same ▸ hit),
        fun _ _ _ chosen => (other (Option.some.inj (chosen.symm.trans cur))).elim⟩
    rcases pid1_run_row_or_syscall inv parent step with row | ⟨task,entry,row,phase,issued⟩
    ·
      have on : Control.selected u := ⟨row.current.trans parent.1,row.task ▸ parent.2⟩
      obtain ⟨cpu,setup⟩ := parent_processor after_ on other found
      exact finish on.1 cpu setup
    ·
      obtain ⟨caller,_,states,_⟩ := Pid1Prov.measuredSyscall_pending inv parent issued.site step
      apply finish (states ▸ parent.1)
      · rw [states]; exact (VM.processorReady_afterSyscall initial.cpu i.bits).external _
      · rw [states]; exact ⟨initial.setup.lstar,initial.setup.sce⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
