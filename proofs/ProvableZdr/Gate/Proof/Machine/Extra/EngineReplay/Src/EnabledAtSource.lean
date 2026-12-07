import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineRunEnabled
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.PairAtSource

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- H0 after matched issue, with the descriptor and input observations used by the handlers. -/
def ReachedRunReplySite : Prop :=
  ∀ {h j w idx q i finish events run joint b req weights loaded past s mid next}
    {jr : KernelData.UserExecution j.external run.tid},
    Invariant installed h j w → SourceFacts h j → Recorded h idx q run joint →
    Current h idx q run.tid → childExecutable j run.tid = some 4 →
    runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    j.external.userExecution? run.tid = some jr → Attempt.run P j jr i = .syscall mid →
    Engine.step P j (.run i) = .next finish events →
    Engine.step P s (.run i) = .next next events →
    RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) finish next →
    ∀ (ref : KernelData.PendingSyscall finish.external run.tid), ChildEngineEntry ref.entry →
      ∃ st, ChildSyscallSiteSrc run loaded finish next ref.task st ref.entry

private theorem bareIssueSite (h0 : ReachedRunReplySite) : EngineRunReplySite := by
  intro h j w idx q i finish events run joint b req weights loaded past s mid next jr inv src
    rec cur image launch pre source registered ran jointRun soloRun post ref entry
  obtain ⟨st,site⟩ := h0 inv src rec cur image launch pre source registered ran jointRun soloRun post ref entry
  exact ⟨st,site.toChildSyscallSite⟩

/-- Every joint packet at a newly issued call can be consumed by the solo kernel.
For exit_group the packet determines whether the solo exit yields or runs inline. -/
theorem engineRunEnabledAtOfReached (safe : Llama2c.PrefixConfined engineElf)
    (h0 : ReachedRunReplySite) (handlers : ReachedReplyDispatch) : EngineRunEnabledAt := by
  intro h j w idx q i finish events run joint b req weights loaded past s mid next jr inv src rec cur image
    launch pre source registered ran jointRun soloRun post ref entry answers u es step
  by_cases exit : (Engine.syscallNumber ref.entry.context).toNat = Llama2c.SYS_exit_group
  · exact engineRunExitGroupPacket safe (bareIssueSite h0) inv src rec cur image launch pre source
      registered ran jointRun soloRun post ref entry exit answers u es step
  · obtain ⟨st,site⟩ := h0 inv src rec cur image launch pre source registered ran jointRun soloRun post ref entry
    have user : jr.task.phase = .user := Procs.user_of_isUser jr.user
    have live : jr.task.exitWork = none := by rw [Task.exitWork,user]
    obtain ⟨hist,prior⟩ := afterIssue pre.history.admitted (source.live _ (TaskAt.lookup jr.toTaskAt) live)
      soloRun (issuedLive jr registered ran jointRun)
    obtain ⟨v,accepted,_⟩ := handlers launch _ entry.allowed exit site rfl hist prior step
    exact ⟨v,es,accepted⟩

theorem engineRunEnabledOfReached (safe : Llama2c.PrefixConfined engineElf)
    (h0 : ReachedRunReplySite) (handlers : ReachedReplyDispatch) : EngineRunEnabledSrc :=
  engineRunEnabledOfAt safe (engineRunEnabledAtOfReached safe h0 handlers)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
