import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Waiting
import ProvableZdr.Gate.TraceProofs.PrefixReplies
import LinuxUserProofs.Process.RegularReadChoice

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.EngineProjection

/-- The selected task and its standalone prefix belong to the same outstanding incarnation.
A parked task is excluded: after PID 1's deadline kill its window is already cut. -/
private theorem atTask {h j tid t} (held : EngineReplay h j) (child : tid ≠ pid1)
    (found : j.external.task? tid = some t) (live : t.exitWork = none)
    (engine : childExecutable j tid = some 4) (awake : ∀ ctx, t.phase ≠ .parked ctx) :
    ∃ run b req weights loaded past solo, run.tid = tid ∧ runqLaunch gateElf b req weights run loaded ∧
      AdmittedEdges loaded past solo ∧ (∀ e ∈ past, Ladder.exitStatus? e.events = none) ∧
      NextSource run past j solo := by
  obtain ⟨i,q,run,joint,b,req,weights,loaded,who,rec,cur,origin,launch⟩ :=
    held.locateAwake child found live engine awake
  obtain ⟨past,solo,p,atCurrent⟩ := held.walk rec origin launch
  have source := atCurrent (who ▸ cur)
  exact ⟨run,b,req,weights,loaded,past,solo,who,launch,p.history.admitted,
    source.live t (who ▸ found) live,source⟩

/-- The same-answer read witness, obtained from the live replay before the joint reply. -/
theorem readPrefix {h j tid} (held : EngineReplay h j) (child : tid ≠ pid1)
    (engine : childExecutable j tid = some 4) (ref : KernelData.PendingSyscall j.external tid)
    {ans u es} (accepted : Engine.step P j (.reply ans) = .next u es) :
    ∃ loaded l lim body sys user ports, Llama2c.LaunchFor engineElf loaded tid l lim body sys user ports ∧
      ∃ ds, let tr := Ladder.trace P loaded ds
        tr.ending = .exhausted ∧ tr.state.external.current = some tid ∧ ∃ v events,
        Engine.step P tr.state (.reply ans) = .next v events ∧
        KernelEntry tid ⟨j,.reply ans,u,es⟩ ⟨tr.state,.reply ans,v,events⟩ ∧
        ∀ fd, (descriptorFile? tr.state tid fd).isSome = true → (descriptorFile? j tid fd).isSome = true := by
  obtain ⟨found,phase,_⟩ := Contracts.Attempt.ref_task ref
  obtain ⟨run,b,req,weights,loaded,past,solo,rfl,launch,admitted,live,source⟩ :=
    atTask held child found (by simp [Task.exitWork,phase]) engine (by simp [phase])
  have mode := source.context ref.task found (.inr (.inr ⟨_,phase⟩))
  obtain ⟨stand,related,files⟩ := ChildMode.syscall_rel (saved := ref.entry) mode (by simp [found,phase])
  obtain ⟨v,events,reply⟩ := source.reply ref ans u es accepted
  have endAt := live_prefix_ending admitted live []
  have state := (extend_solo_prefix admitted live []).1
  simp only [List.append_nil,Ladder.trace] at endAt state
  refine ⟨loaded,_,_,_,_,_,_,launch.2.1,past.map Edge.decision,?_⟩
  dsimp only
  rw [state]
  refine ⟨endAt,related.ext.soloSelected,v,events,reply,?_,?_⟩
  · unfold KernelEntry
    change (match (j.external.task? run.tid).map Task.phase, (solo.external.task? run.tid).map Task.phase with
      | some (.syscall x), some (.syscall y) | some (.blocked x _), some (.blocked y _) => x = y
      | some (.exiting x), some (.exiting y) => x = y
      | some (.trapped x), some (.trapped y) => x = y
      | _, _ => _)
    simp only [found,Option.map_some,phase,stand]
  · obtain ⟨jt,table,ht,htab,_⟩ := related.ext.extra.jointFds
    exact files.present ht htab

theorem allowed_of_args {n args} (ok : Llama2c.argsOk n args = true) :
    n ∈ Llama2c.allowedNumbers := by
  apply Classical.byContradiction
  intro bad
  simp only [Llama2c.allowedNumbers,List.mem_cons,List.not_mem_nil,or_false,not_or] at bad
  rcases bad with ⟨h0,h1,h2,h3,h8,h9,h10,h11,h12,h16,h19,h20,h158,h218,h231⟩
  simp [Llama2c.argsOk, h0, h1, h2, h3, h8, h9, h10, h11, h12, h16, h19, h20, h158, h218, h231] at ok

/-- At a pending retry, the solo prefix has already reached the forbidden waiting phase. -/
theorem noWaiting {h j tid task} (held : EngineReplay h j) (engineSafe : Llama2c.PrefixConfined engineElf)
    (child : tid ≠ pid1) (found : j.external.task? tid = some task)
    (engine : childExecutable j tid = some 4) (entry : SyscallEntry) :
    ¬ ChildWaiting task.phase entry := by
  intro waiting
  have alive : task.exitWork = none := by
    rcases waiting with ⟨wait,ph⟩ | ⟨code,ph⟩ <;> simp [Task.exitWork,ph]
  obtain ⟨run,b,req,weights,loaded,past,solo,rfl,launch,admitted,_,source⟩ :=
    atTask held child found alive engine (by
      rcases waiting with ⟨wait,ph⟩ | ⟨code,ph⟩ <;> simp [ph])
  exact noWaitingAtPrefix launch engineSafe admitted source found entry waiting

theorem rejectResume {h j tid} (held : EngineReplay h j) (engineSafe : Llama2c.PrefixConfined engineElf)
    (child : tid ≠ pid1) (engine : childExecutable j tid = some 4) (answers : List Syscalls.Answer) :
    Engine.step P j (.resume tid answers) = .reject := by
  apply VM.engine_resume_notBlocked
  intro task found entry wait blocked
  exact held.noWaiting engineSafe child found engine entry (.inl ⟨wait,blocked⟩)

/-- Entry policy at the saved frame of a live solo trace. The trace may end at issue. -/
def SavedEntryPolicy : Prop :=
  ∀ {b req weights run loaded past s}, runqLaunch gateElf b req weights run loaded →
    AdmittedEdges loaded past s → (∀ e ∈ past, Ladder.exitStatus? e.events = none) →
    ∀ ref : KernelData.PendingSyscall s.external run.tid,
      let number := (Engine.syscallNumber ref.entry.context).toNat
      let args := Engine.syscallArguments ref.entry.context
      Llama2c.argsOk number args = true ∧
        (number = Llama2c.SYS_open → Llama2c.OpenPathOk s args.arg1)

/-- The prefix theorem states the entry policy at every standalone prefix. No reply is chosen
and no kernel handler is opened. -/
theorem savedEntryPolicy (_engineSafe : Llama2c.PrefixConfined engineElf) : SavedEntryPolicy := by
  intro b req weights run loaded past s launch admitted live ref
  exact pending_at_prefix launch.2.1 admitted live ref

/-- The saved frame and the open pathname bytes correspond even when no reply was chosen. -/
theorem childEngineCalls_of_entryPolicy {h j} (held : EngineReplay h j) (policy : SavedEntryPolicy)
    (engineSafe : Llama2c.PrefixConfined engineElf) : ChildEngineCalls j := by
  constructor
  · intro tid child ref engine
    obtain ⟨found,phase,_⟩ := Contracts.Attempt.ref_task ref
    obtain ⟨run,b,req,weights,loaded,past,solo,rfl,launch,admitted,live,source⟩ :=
      atTask held child found (by simp [Task.exitWork,phase]) engine (by simp [phase])
    have mode := source.context ref.task found (.inr (.inr ⟨_,phase⟩))
    obtain ⟨stand,related,_⟩ := ChildMode.syscall_rel (saved := ref.entry) mode (by simp [found,phase])
    obtain ⟨st,hit,ph⟩ := Option.map_eq_some_iff.mp stand
    obtain ⟨other,_,_,same⟩ := pendingSyscall?_of related.ext.soloSelected hit ph
    obtain ⟨valid,path⟩ := policy launch admitted live other
    rw [same] at valid path
    refine ⟨⟨allowed_of_args valid,valid⟩,?_⟩
    intro openCall
    obtain ⟨ss,atSolo,bytes⟩ := path openCall
    obtain ⟨js,ss',rho,atJoint,atSolo',pages⟩ := related.ext.pages
    cases Option.some.inj (atSolo.symm.trans atSolo')
    refine ⟨js,atJoint,?_⟩
    rwa [pages.readPrefix]
  · intro tid task entry child found waiting engine
    exact (held.noWaiting engineSafe child found engine entry waiting).elim

/-- The engine half of `ChildCalls` at a replayed state, from the prefix theorem alone. -/
theorem childEngineCallsOfSafe {h j} (held : EngineReplay h j)
    (engineSafe : Llama2c.PrefixConfined engineElf) : ChildEngineCalls j :=
  held.childEngineCalls_of_entryPolicy (savedEntryPolicy engineSafe) engineSafe

end ProvableZdr.Gate.Proof.Extra.EngineReplay
