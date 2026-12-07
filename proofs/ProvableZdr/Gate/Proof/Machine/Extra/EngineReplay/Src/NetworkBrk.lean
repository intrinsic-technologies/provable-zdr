import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkMemory
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.BrkPacket

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs.VM

theorem returning {s u tid t e answers finish events afterK beforeK value}
    (before : StartupCall.Pending s tid t e) (after : StartupCall.Pending u tid t e)
    (unregistered : NoRseq s)
    (left : Syscalls.execute u.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns value,afterK,[]⟩)
    (right : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns value,beforeK,[]⟩)
    (current : beforeK.current = some tid) (row : beforeK.task? tid = some t)
    (reply : Engine.step P u (.reply answers) = .next finish events) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  let entry : PendingEntry u tid t e := ⟨after.current,after.found,after.phase,after.filters⟩
  have normal := accepted_return_normal entry left reply
  exact ⟨_,_,VM.engine_reply_returns _ _ _ _ _ _ _ _ _ before.current before.found before.phase
    before.filters right rfl normal current row before.phase before.quiet before.refresh
    (Quiet.areasKept_of_source unregistered _)⟩

theorem brk {h s u tid t e id event log sp answers finish events}
    (src : SourceFacts h s) (before : StartupCall.Pending s tid t e) (after : StartupCall.Pending u tid t e)
    (mapped : s.external.currentSpace? = some sp) (same : u.external.currentSpace? = some sp)
    (net : Engine.step P s (.network id event) = .next u log)
    (number : e.context.get .rax &&& 0xffffffff = Brk.number)
    (reply : Engine.step P u (.reply answers) = .next finish events) :
    ∃ old es, Engine.step P s (.reply answers) = .next old es := by
  let raw := Engine.syscallArguments e.context
  let args := Brk.Arguments.decode raw
  have taskAt {k : KernelState} (site : StartupCall.Pending k tid t e) : k.external.currentTask? = some t := by
    simp [KernelData.currentTask?,site.current,site.found]
  have left := BreakPlan.executePacket (taskAt after) same after.kvm raw answers
  have right := BreakPlan.executePacket (taskAt before) mapped before.kvm raw answers
  dsimp only at left right
  have view := network_view net
  have guard : u.external.stackGuardGap = s.external.stackGuardGap :=
    congrArg (fun v : EngineSocketView => v.machine.external.stackGuardGap) view
  have floor : u.external.capMmapFloor = s.external.capMmapFloor :=
    congrArg (fun v : EngineSocketView => v.machine.external.capMmapFloor) view
  have limits : u.external.currentProcess? = s.external.currentProcess? :=
    congrArg (fun v : EngineSocketView => v.machine.external.currentProcess?) view
  rw [guard,floor,limits] at left
  let entry : PendingEntry u tid t e := ⟨after.current,after.found,after.phase,after.filters⟩
  obtain ⟨r,accepted,_⟩ := entry.accepted reply
  rw [number] at accepted
  cases result : BreakPlan.packet sp args s.external.stackGuardGap s.external.capMmapFloor
      (s.external.currentProcess?.map LinuxUser.Process.limits) answers with
  | error err => rw [left,result] at accepted; contradiction
  | ok chosen =>
    obtain ⟨op,rest⟩ := chosen
    rw [result] at left right
    by_cases empty : rest = []
    · simp only [empty,ite_true] at left right
      apply returning before after src.machine.childCalls.rseq (number ▸ left) (number ▸ right) _ _ reply
      all_goals cases op <;> simp only [BreakPlan.Action.kernel] <;>
        repeat' first | exact before.current | exact before.found | split
    · rw [left] at accepted
      dsimp only at accepted
      rw [ite_eq_right empty] at accepted
      contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap
