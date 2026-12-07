import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitGroupPacket
import ProvableZdr.Gate.TraceProofs.ChildReplySite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.EngineRun
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- Same-packet acceptance at a newly saved engine syscall whose entry obeys the engine policy. -/
def EngineRunEnabledAt : Prop :=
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
    ∀ (ref : KernelData.PendingSyscall finish.external run.tid), ChildEngineEntry ref.entry → ∀ ans u es,
      Engine.step P finish (.reply ans) = .next u es → ∃ v ev, Engine.step P next (.reply ans) = .next v ev

theorem engineRunEnabledOfAt (safe : Llama2c.PrefixConfined engineElf)
    (at_ : EngineRunEnabledAt) : EngineRunEnabled := by
  intro h j w idx q i finish events run joint b req weights loaded past s mid next jr inv src rec cur engine launch pre source reg ran js ss post ref
  apply at_ inv src rec cur engine launch pre source reg ran js ss post ref
  have row := TaskAt.lookup jr.toTaskAt
  have user : jr.task.phase = .user := Procs.user_of_isUser jr.user
  have jrLive : jr.task.exitWork = none := by rw [Task.exitWork,user]
  have prior := source.live _ row jrLive
  obtain ⟨hist,live⟩ := afterIssue pre.history.admitted prior ss (issuedLive jr reg ran js)
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup ref
  have pending : (finish.external.task? run.tid).map Task.phase = some (.syscall ref.entry) := by simp [found,phase]
  cases post with
  | user u => have active := u.active; rw [pending] at active; cases active
  | syscall entry jointAt soloAt related =>
    cases Option.some.inj (jointAt.symm.trans pending)
    obtain ⟨st,hit,ph⟩ := Option.map_eq_some_iff.mp soloAt
    obtain ⟨other,_,_,same⟩ := pendingSyscall?_of related.ext.soloSelected hit ph
    obtain ⟨valid,_⟩ := savedEntryPolicy safe launch hist live other
    rw [same] at valid
    exact ⟨allowed_of_args valid,valid⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
