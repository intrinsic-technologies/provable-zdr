import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Proof.Pid1Prov.ClockDispatch
import ProvableZdr.Gate.Proof.Pid1Prov.IssueComplete
import ProvableZdr.Gate.Census.Prov.DrawSteps
import ProvableZdr.Gate.Contracts.Receive.AttestDrawPackets

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Syscalls
open CallSetup Census Census.Prov Pid1Prov Contracts.Reply Receive Contracts.Wire

/-- PID 1 calls the entropy wrapper from the attestation draw site, with its fixed
32-byte destination in the phase frame. The saved entry contains that same buffer. -/
private theorem savedDrawArguments {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 318) :
    (Getrandom.Arguments.decode (Engine.syscallArguments call.entry.context)).address = 0x4479f0 ∧
    (Getrandom.Arguments.decode (Engine.syscallArguments call.entry.context)).length = 32 := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc, ret, regs, _⟩ := src.machine.pid1Ctx.pending found phase
  have unique : ∀ row ∈ Coverage.syscallRows, row.2 = 318 → row.1 = 0x400155 := by decide +kernel
  have link : pc = (0x400155 : BitVec 64) :=
    BitVec.eq_of_toNat_eq (unique _ regs.row (by rw [nr]; rfl))
  obtain ⟨pre,e,_,_,_,prior,archive,on,issued⟩ := savedIssueSource inv src ⟨_,found,.inl phase⟩
  have site : e.before.RIP = pc := by
    have saved := congrArg (fun x : BitVec 64 => x - 2) (issued.ret.symm.trans ret)
    exact (BitVec.add_sub_cancel e.before.RIP 2).symm.trans (saved.trans (BitVec.add_sub_cancel pc 2))
  let b := (0x400155, Wrappers.pre400155)
  obtain ⟨_,⟨f,top,_,source,_,kept⟩,values⟩ :=
    callerAtIssue (b := b) (by decide +kernel) (by decide) prior archive.extra.transfers archive.prefixMachine on
      (by rw [site,link]; rfl)
  have only : gateDirectSources (wrapperEntryPC b).toNat = [0x401453] := by decide +kernel
  have loc : f.edge.before.RIP = 0x401453 := BitVec.toNat_inj.mp (List.mem_singleton.mp (only ▸ source))
  obtain ⟨_,_,_,before,sel⟩ := atTopCaller prior archive top
  have table : (gateTable (ThreadContext.capture f.edge.before).RIP.toNat).isSome := by
    change (gateTable f.edge.before.RIP.toNat).isSome
    rw [loc]
    decide +kernel
  have buf := drawArgument_of_table (before.extra.pid1Frames.2.2.2.2.1 sel table) loc
  rw [issued.arguments]
  exact ⟨(values .rdi).trans ((kept .rdi (by decide)).trans buf), values .rsi⟩

/-- Every reply for PID 1's measured entropy draw either rejects its input or returns
directly on the same caller after writing within the fixed resident buffer. -/
theorem pid1_random_packets {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 318)
    (answers : List Answer) :
    (∃ err, Syscalls.execute s.external 318 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .error (.input err)) ∨
    ∃ r, replySafe.Direct pid1 r ∧ Syscalls.execute s.external 318 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r := by
  let args := Getrandom.Arguments.decode (Engine.syscallArguments call.entry.context)
  let draw := Getrandom.execute args
  let packet : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  let body : SysM Outcome := Outcome.returns <$> growingStacks draw
  obtain ⟨ptr, size⟩ := savedDrawArguments inv src call nr
  change args.address = _ at ptr
  change args.length = _ at size
  have classified := attest_draw_packets_result inv call.selected args answers
    (by rw [ptr]; decide) (by rw [ptr, Getrandom.Arguments.count, size]; decide)
  change AttestPacketResult _ (draw.run {packet with failedGrowths := some []}) at classified
  generalize eq : draw.run {packet with failedGrowths := some []} = attempt at classified
  change (∃ err, runOutcome _ _ (withDriverReleaseOnReturn body) _ = .error (.input err)) ∨
    ∃ r, replySafe.Direct pid1 r ∧ runOutcome _ _ (withDriverReleaseOnReturn body) _ = .ok r
  cases classified with
  | refused err stable =>
    have bad := growingStacks_run_refused draw packet err stable eq
    have bodyBad : body.run packet = .error (.input err) := by simp only [body,StateT.run_map,bad]; rfl
    exact .inl ⟨err, runOutcome_release_error _ _ _ _ bodyBad⟩
  | accepted v last good =>
    obtain ⟨normal, ⟨ready,b,rest,rfl⟩, _⟩ := good
    let k := {s.external with randomReady := ready, backing := b}
    have done_ := growingStacks_run_ok draw packet _ v eq
    have returned : body.run packet = .ok (.returns v, ⟨k,rest,[],none,Engine.cpuInfo P⟩) := by
      simp only [body,StateT.run_map,done_]; rfl
    obtain ⟨cur, found, phase⟩ := pendingSyscall_lookup call
    have clean : NoKvm k := ⟨src.machine.pid1.noKvm.files, src.machine.pid1.noKvm.vms⟩
    have present : k.currentTask?.isSome = true := by
      change s.external.currentTask?.isSome = true
      simp [KernelData.currentTask?, cur, found]
    have finished := runOutcome_release_rest _ k answers rest body v returned clean.allKvmReferenced present
    rw [finished]
    split
    · right
      obtain ⟨next,pending,same,_⟩ := pendingSyscall?_of (k := k) cur found phase
      exact ⟨⟨.returns v,k,[]⟩, ⟨normal,next,pending,same ▸ src.machine.pid1.pid1Quiet.not_pending found,
        same ▸ src.extra.prefixRest.noNotify _ _ found⟩, rfl⟩
    · exact .inl ⟨_, rfl⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
