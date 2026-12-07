import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackExec
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Bytes

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack

/-- The walk belongs to the incarnation that issued this pending exec, even
if the next decision never answers it. -/
theorem pending_walk {h s w tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (track : ChildTrack rules h s) (other : tid ≠ pid1) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 59) : RecordedPhase h s tid (.setup 3) := by
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    have allowed := (mi.childCalls.engine.pending tid other call engine).1.allowed
    rw [nr] at allowed
    exact absurd allowed (by decide)
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation track inv.endpoint.refined.lifetime.domain other (Option.get_mem call.present)
  obtain ⟨j,rfl⟩ := setup_of_pending walk.last call (n := 59) nr (by decide) (by decide) gate
  have dup := dupNumber_of_other_pending call (mi.childCalls.gate.pending tid other call gate) (by rw [nr]; decide)
  obtain ⟨rfl,_,_⟩ := pending_post .exec rfl walk.last dup call (by rw [nr]; rfl)
  exact ⟨pre,f,tail,p,cut,birth,live,walk⟩

/-- The two word premises and the actual fork row seed all 24 bytes at the
start of the selected walk. -/
theorem birth_bytes {pre f tid p w} (spill : ForkWord 0x447a98 0x44e008)
    (config : ForkWord 0x44e018 pathAddress) (inv : Invariant installed pre f.before w)
    (src : SourceFacts pre f.before) (birth : Birth pre f tid p)
    (step : Engine.step P f.before f.decision = .next f.after f.events) : ChildBytes f.after tid := by
  obtain ⟨args,seen⟩ := birth.2.2.1
  obtain ⟨call,_,nr,_⟩ := birth.2.2.2.1
  have above := birth.2.1
  rcases fork_observation_origin seen rfl rfl with ⟨a,decision,_⟩ | ⟨_,t,en,wait,_,found,blocked,_⟩
  · rcases f with ⟨s,d,u,es⟩
    change d = .reply a at decision
    subst d
    exact childBytes_at_fork spill config inv src call nr step seen above
  · obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at blocked
    contradiction

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
