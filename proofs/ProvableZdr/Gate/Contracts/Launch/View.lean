import ProvableZdr.Spec.Gate.Projection
import ProvableZdr.Gate.Contracts.Launch.ChildBridge

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Spec.Gate.ChildKernel

/-- A successful projection preserves the frozen engine launch comparison: its
registers, credentials, limits, virtual mappings and bytes at every access. -/
theorem project_exec_view {joint start loaded : KernelState} {tid : Tid} {source sink : PipeId}
    (projected : projectStart joint tid source sink = some start) (view : LaunchView joint loaded tid) :
    LaunchView start loaded tid := by
  unfold projectStart at projected
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at projected
  obtain ⟨_, _, t, ht, p, hp, sp, hsp, fds, _, fs, _, ⟨r,_⟩, _, rfl⟩ := projected
  obtain ⟨cpu,t',u,a,b,p',solo,ht',hu,creds,hp',hs,limits,ha,hb,exe,brk,regions,bytes⟩ := view
  rw [ht] at ht'
  cases ht'
  rw [hp] at hp'
  cases hp'
  rw [hsp] at ha
  cases ha
  let c : Child := ⟨tid,t,p,sp,fds,fs⟩
  let k := projectKernel c joint.external r source sink
  have task : k.task? tid = some c.soloTask := by
    change (c.kernel joint.external pid1.toProcessId r source sink).task? tid = _
    rw [ChildBridge.task?_kernel, ite_eq_left rfl]
  let proc := {p with parentThread := none, externalParent := some (.pid (BitVec.ofNat 32 pid1.val))}
  have process : k.process? c.soloTask.process = some proc := by
    change ((∅ : Std.TreeMap ProcessId Process).insert t.process proc).get? t.process = _
    simp
  have space : k.space? c.soloTask.space = some sp := rfl
  exact ⟨cpu,c.soloTask,u,sp,b,proc,solo,task,hu,creds,process,hs,limits,space,hb,exe,brk,regions,bytes⟩

end ProvableZdr.Gate.Proof
