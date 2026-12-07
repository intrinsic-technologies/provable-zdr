import ProvableZdr.Gate.Proof.Machine.ChildReply
import ProvableZdr.Gate.Proof.Machine.ChildResume
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A reply frame transports even a newly blocked or interrupted entry from its
predecessor. Only a still-pending open needs a pathname from the successor memory. -/
theorem callsOfReplied {s u : KernelState} (old : ChildEngineCalls s)
    (frame : ChildReplied s.external u.external)
    (path : ∀ {tid} (ref : KernelData.PendingSyscall u.external tid),
      tid ≠ pid1 → childExecutable u tid = some 4 →
      (Engine.syscallNumber ref.entry.context).toNat = Llama2c.SYS_open →
      Llama2c.OpenPathOk s (Engine.syscallArguments ref.entry.context).arg1 →
      Llama2c.OpenPathOk u (Engine.syscallArguments ref.entry.context).arg1) :
    ChildEngineCalls u := by
  constructor
  · intro tid child ref image
    obtain ⟨selected,found,pending⟩ := pendingSyscall_lookup ref
    obtain ⟨prev,was,space,_,keeps,_⟩ := frame.tasks tid ref.task found
    have oldImage := (childExecutable_of_task frame.exe found was space).symm.trans image
    obtain ⟨before,current⟩ := keeps _ pending
    obtain ⟨prior,_,_,same⟩ := pendingSyscall?_of (current selected) was before
    have valid := old.pending tid child prior oldImage
    rw [same] at valid
    exact ⟨valid.1,fun nr => path ref child image nr (valid.2 nr)⟩
  · intro tid task entry child found waits image
    obtain ⟨prev,was,space,_,_,keeps,_⟩ := frame.tasks tid task found
    have oldImage := (childExecutable_of_task frame.exe found was space).symm.trans image
    rcases keeps entry waits with waited | ⟨pending,current⟩
    · exact old.waiting tid prev entry child was waited oldImage
    · obtain ⟨prior,_,_,same⟩ := pendingSyscall?_of current was pending
      exact same ▸ (old.pending tid child prior oldImage).1

/-- Switching tasks preserves saved calls. If an open is still selected, both
current-space lookups select the same address space and the same backing bytes. -/
theorem callsAfterSchedule {s u tid es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) : ChildEngineCalls u := by
  have frame := KernelFrame.schedule mi step
  apply callsOfReplied mi.childCalls.engine frame.tasks.replied
  intro id ref _ _ _ old
  obtain ⟨selected,found,pending⟩ := pendingSyscall_lookup ref
  obtain ⟨prev,was,space,_⟩ := frame.tasks.tasks id ref.task found
  have cur := frame.tasks.called id ref.task ref.entry found pending selected
  have memory : u.external.currentSpace? = s.external.currentSpace? := by
    simp [KernelData.currentSpace?,KernelData.currentTask?,selected,cur,found,was,
      space,KernelData.space?,frame.stored.spaces]
  obtain ⟨sp,atSource,bytes⟩ := old
  exact ⟨sp,memory.trans atSource,frame.stored.backing ▸ bytes⟩

/-- An accepted retry cannot leave a pending syscall selected. A waiting task
keeps either its own retried entry or its unchanged entry from before the retry. -/
theorem callsAfterResume {s u actor answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume actor answers) = .next u es) : ChildEngineCalls u := by
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,procs⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨task,entry,wait,found,phase,idle,rows⟩ := Resume.resume_rows ready mi.sockets (procs.waits actor) ran
  constructor
  · intro tid _ ref _
    obtain ⟨sel,hit,ph⟩ := pendingSyscall_lookup ref
    have before := rows.current tid sel
    have other : tid ≠ actor := fun same => idle (same ▸ before)
    obtain ⟨prev,was,keeps⟩ := rows.others tid ref.task other hit
    have rejected := VM.engine_resume_pending (p := P) actor answers before was (keeps.2.2.1 _ ph)
    rw [rejected] at step
    contradiction
  · intro tid new saved child hit waits image
    by_cases same : tid = actor
    · subst tid
      obtain ⟨space,_,only,_⟩ := rows.self new hit
      obtain rfl := only saved waits
      have oldImage := (childExecutable_of_task rows.exe hit found space).symm.trans image
      exact mi.childCalls.engine.waiting actor task _ child found (.inl ⟨wait,phase⟩) oldImage
    · obtain ⟨prev,was,keeps⟩ := rows.others tid new same hit
      have oldImage := (childExecutable_of_task rows.exe hit was keeps.1).symm.trans image
      exact mi.childCalls.engine.waiting tid prev saved child was (keeps.2.2.2.1 saved waits) oldImage

end ProvableZdr.Gate.Proof.Extra.EngineReplay
