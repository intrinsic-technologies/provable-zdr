import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExecInterval
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.EngineInput

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem EngineInput.peer {s u tid pipe} (old : EngineInput s tid pipe) (frame : ExitingDescriptorFrame s u tid) :
    EngineInput u tid pipe := by
  obtain ⟨f,fd,target⟩ := old.stdin
  exact ⟨⟨old.image.1,frame.image.trans old.image.2⟩,f,frame.stdin f pipe fd target,target⟩

theorem parentInput {h s w tid pipe t answers es u t'}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (safe : Llama2c.PrefixConfined engineElf)
    (old : EngineInput s tid pipe) (found : s.external.task? tid = some t) (fresh : t.exitWork = none)
    (selected : s.external.current = some pid1) (step : Engine.step P s (.reply answers) = .next u es)
    (after : u.external.task? tid = some t') : EngineInput u tid pipe ∧ t'.exitWork = none := by
  have finish (f : ExitingDescriptorFrame s u tid) : EngineInput u tid pipe ∧ t'.exitWork = none := by
    have work := f.work
    simp only [found,after,Option.bind_some] at work
    exact ⟨old.peer f,work.trans fresh⟩
  have other := old.image.1
  have noBlock : ∀ en wait, t.phase ≠ .blocked en wait := fun en wait bad =>
    src.extra.replay.noWaiting safe other found old.image.2 en (.inl ⟨wait,bad⟩)
  cases KernelFrame.reply src.machine step with
  | @syscall owner call r pending ran done_ _ _ ready noRestore _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    obtain rfl := Option.some.inj (call.selected.symm.trans selected)
    have census := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkReplies ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.liveParentNumber)
      inv src (ChildFds.outstanding_of_image inv other old.image.2) found call
    simp only [List.mem_cons,List.not_mem_nil,or_false] at census
    rcases census with close | wait | kill | sleep
    · exact finish (ExitingDescriptorFrame.parentClose src other found call
        ((show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq close) ▸ ran) done_)
    · exact finish (ExitingDescriptorFrame.parentWaitSleepOfNotBlocked inv src other found noBlock call pending
        (.inl (BitVec.eq_of_toNat_eq wait)) ran done_ stored)
    · have obs : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 62 := by
        simp [Edge.call,selected,pending,kill]
      obtain ⟨c,seen,who,nr⟩ := obs
      have same := (parentKillFrame inv src step seen who nr).phases tid other
      simp only [after,found,Option.map_some,Option.some.injEq] at same
      have alive : t'.exitWork = none := by simpa only [Task.exitWork,same] using fresh
      have rawAt := (ExitingDescriptorFrame.parentPeerCompletion inv src.machine other call pending ran done_).symm.trans after
      have ordinary : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := kill ▸ (by decide)
      have input := old.closedHandler inv src.machine call step pending ran ordinary rawAt
        (fun work bad => by simp [Task.exitWork,bad] at alive)
      exact ⟨input.complete ready noRestore done_ after,alive⟩
    · exact finish (ExitingDescriptorFrame.parentWaitSleepOfNotBlocked inv src other found noBlock call pending
        (.inr (BitVec.eq_of_toNat_eq sleep)) ran done_ stored)
  | exit _ cur hit ph | start cur hit ph =>
    obtain rfl := Option.some.inj (cur.symm.trans selected)
    have good := (src.machine.pid1.settled _ hit).phase
    rw [ph] at good; exact good.elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
