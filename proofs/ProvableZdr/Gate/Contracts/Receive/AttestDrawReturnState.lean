import ProvableZdr.Gate.Contracts.Receive.AttestDrawPackets
import ProvableZdr.Gate.Proof.AttestIoctlCompletion

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire

/-- An accepted getrandom on a resident BSS interval changes at most
readiness and the backing bytes. Its driver has no events or KVM work. -/
theorem attest_draw_dispatch_write {h s w raw answers out} (inv : Invariant installed h s w)
    (selected : s.external.current = some pid1)
    (ran : Syscalls.execute s.external 318 raw answers (Engine.cpuInfo P) = .ok out)
    (low : 0x408000 ≤ raw.arg1.toNat)
    (high : raw.arg1.toNat + (Getrandom.Arguments.decode raw).count ≤ 0x554728) :
    ∃ ready b value, out = {outcome := .returns value, kernel := {s.external with randomReady := ready,backing := b}} ∧
      AttestDrawWrite s.external (Getrandom.Arguments.decode raw) b := by
  let draw := Getrandom.execute (Getrandom.Arguments.decode raw)
  let packet : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  let body : SysM Outcome := Outcome.returns <$> growingStacks draw
  have classified := attest_draw_packets_with_write inv selected (Getrandom.Arguments.decode raw) answers low high
  change AttestPacketResult _ (draw.run {packet with failedGrowths := some []}) at classified
  generalize eq : draw.run {packet with failedGrowths := some []} = attempt at classified
  change runOutcome s.external answers (withDriverReleaseOnReturn body) (Engine.cpuInfo P) = .ok out at ran
  cases classified with
  | refused err stable =>
    have bad := VM.growingStacks_run_refused draw packet err stable eq
    have bodyBad : body.run packet = .error (.input err) := by simp only [body,StateT.run_map,bad]; rfl
    rw [VM.runOutcome_release_error _ _ _ _ bodyBad] at ran
    contradiction
  | accepted value last good =>
    obtain ⟨⟨ready,b,rest,rfl⟩,written⟩ := good
    let k := {s.external with randomReady := ready,backing := b}
    have done_ := VM.growingStacks_run_ok draw packet _ value eq
    have complete : body.run packet = .ok (.returns value,⟨k,rest,[],none,Engine.cpuInfo P⟩) := by
      simp only [body,StateT.run_map,done_]; rfl
    have noKvm : VM.NoKvm k := ⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩
    obtain ⟨t,found,_⟩ := inv.endpoint.pid1Process.task
    have task : k.currentTask?.isSome = true := by
      change s.external.currentTask?.isSome = true
      simp [KernelData.currentTask?,selected,found]
    have finished := VM.runOutcome_release_rest _ k answers rest body value complete noKvm.allKvmReferenced task
    rw [finished] at ran
    split at ran <;> first | exact ⟨ready,b,value,(Except.ok.inj ran).symm,written⟩ | contradiction

theorem attest_draw_dispatch {h s w raw answers out} (inv : Invariant installed h s w)
    (selected : s.external.current = some pid1)
    (ran : Syscalls.execute s.external 318 raw answers (Engine.cpuInfo P) = .ok out)
    (low : 0x408000 ≤ raw.arg1.toNat)
    (high : raw.arg1.toNat + (Getrandom.Arguments.decode raw).count ≤ 0x554728) :
    ∃ ready b value, out = {outcome := .returns value, kernel := {s.external with randomReady := ready,backing := b}} := by
  obtain ⟨ready,b,v,result,_⟩ := attest_draw_dispatch_write inv selected ran low high
  exact ⟨ready,b,v,result⟩

/-- An actual draw returns the pending context and emits no events even on
a short read, invalid flags, an interrupt or a zero-count EFAULT. -/
theorem attest_draw_return_state {h s w answers u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (called : (Edge.mk s (.reply answers) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 318)
    (low : 0x408000 ≤ c.args.arg1.toNat)
    (high : c.args.arg1.toNat + (Getrandom.Arguments.decode c.args).count ≤ 0x554728) :
    es = [] ∧ ∃ ready b value, let k := {s.external with randomReady := ready,backing := b}
      ∃ q : KernelData.PendingSyscall k pid1,
        u = Engine.resumeSyscall {s with external := k} q (Engine.returnFromSyscall q.entry value) := by
  obtain ⟨out,ran,_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step called pid
  rw [nr] at ran
  obtain ⟨p,pending,num,regs,_⟩ := Contracts.Attempt.call_reply rfl called
  revert p pending num regs
  rw [pid]
  intro p pending num regs
  obtain ⟨ready,b,value,rfl⟩ := attest_draw_dispatch inv p.selected ran low high
  have nr' : Engine.syscallNumber p.entry.context = 318 := BitVec.toNat_inj.mp (num.symm.trans nr)
  obtain ⟨q,state,empty⟩ := returning_reply_state pending (inv.endpoint.pid1Process.seccomp p)
    (r := {outcome := .returns value,kernel := {s.external with randomReady := ready,backing := b}})
    (by rw [nr',←regs]; exact ran) rfl
    (fun t seen => ⟨inv.endpoint.pid1Quiet.not_pending seen,(mi.pid1.settled t seen).notify⟩) step
  exact ⟨empty,ready,b,value,q,state⟩

end ProvableZdr.Gate.Proof.Receive
