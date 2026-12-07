import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RetryAssembly
import ProvableZdr.Gate.Proof.Sub.EmitCuts.WrapperSetup
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.Window
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArm
import ProvableZdr.Gate.Proof.Sub.Kept.ReplyOrigin
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SleepSite
import ProvableZdr.Gate.Proof.Machine.PauseAbsorbed
import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel

/-! # Machine control on return from the attestation wrappers -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86Proofs X86.UserProcess CallSetup

private theorem writes_not_mem {cs : List Component} (check : cs.all (fun c => !c.isMem) = true)
    (c : Component) (mem : c ∈ cs) : c.isMem = false := by
  simpa using List.all_eq_true.mp check c mem

set_option hygiene false in
local macro "ret_instr " fn:ident "," place:ident "," idx:num "," body:ident "," code:ident "," pc:num : tactic =>
  `(tactic|
    (refine ⟨⟨⟨⟨$fn, $place⟩, 2, $idx, $body $place⟩, by rw [atPC]; kernel_rfl, ?_⟩,
        fun _ => mid.of_inputs, ?_⟩
     · intro t view j
       obtain ⟨rip, pre⟩ := mkPre t view j
       rw [rip]
       simp [$body:ident, Control.guards, show ($place).pc $code $idx = ($pc : BitVec 64) from rfl]
       exact ⟨pre, writesOk_noMem (writes_not_mem (by kernel_rfl))⟩
     · intro repeated; rw [next.ready.repeatClear] at repeated; contradiction))

/-- The two measured RETs consume the readable stack word of the resumed task. -/
private theorem attest_ret_instruction {s : KernelState} {tsc pfp}
    (pc : s.RIP = 0x4000f8 ∨ s.RIP = 0x400157)
    (next : ReadyToStepAt tsc pfp s) (read : Readable s.external (stackPtr s) 8)
    (low : (stackTop s).toNat < LinuxUserProofs.Memory.userLimit) : Control.GateInstruction s := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings tsc
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pfp)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pfp
  have mid : ReadyMidRepAt tsc pfp s := next.midRep
  have mkPre : ∀ (t : KernelState)
      (same : Control.GuardFrame t s)
      (j : StepInputs), t.RIP = s.RIP ∧ ForAllInputs (DataRetPre s.RIP) (attemptState t j.bits) := by
    intro t same j
    have rip : t.RIP = s.RIP := same.rip
    have access : Readable t.external (stackPtr t) 8 := by
      rw [same.stackPtr]; exact (same.readable _ _).mpr read
    have word : stackTop t = stackTop s := same.stackTop
    exact ⟨rip, (forAllInputs_dataRetPre (s := attemptState t j.bits) rip).mpr
      ⟨access, by change (stackTop t).toNat < _; rw [word]; exact low⟩⟩
  rcases pc with atPC | atPC
  · rw [atPC] at mkPre
    ret_instr Img.Fn.f_4000e0.fn, Img.place_f_4000e0, 7, Img.Fn.f_4000e0.b2, Img.Fn.f_4000e0.code, 0x4000f8
  · rw [atPC] at mkPre
    ret_instr Img.Fn.f_400140.fn, Img.place_f_400140, 7, Img.Fn.f_400140.b2, Img.Fn.f_400140.code, 0x400157

private theorem no_pause_before_attest {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (pid : c.tid = pid1) : ∀ z ∈ h, ¬ Control.AtPause z.before := by
  intro z member paused
  have absorbed := pause_absorbed edge.inv.sourceFacts.prefixMachine edge.inv ⟨z, member, paused⟩
  obtain ⟨t,en,found,phase,num,_⟩ := Sub.PhaseWindows.call_entry edge.call pid
  have measured : Coverage.MeasuredEntry en := by
    rcases phase with ph | ⟨_, ph⟩
    · exact edge.machine.pid1Ctx.pending found ph
    · exact edge.machine.pid1Ctx.blocked found ph
  have carries : Coverage.Carries t.phase en := by
    rcases phase with ph | ⟨wait, ph⟩
    · exact .inl ph
    · exact .inr (.inl ⟨wait, ph⟩)
  have atRet := Contracts.Wire.attest_return_pc measured num.symm edge.number
  rw [absorbed.entry t en found carries] at atRet
  split at atRet <;> contradiction

/-- The saved syscall hides PID 1 throughout the source edge. The active return
at either measured RET misses the scrub and dispatcher intervals. -/
theorem attest_control_of_storage {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c)
    (images : Control.ImageLayout (h ++ [⟨s,d,u,es⟩]) u)
    (backing : Control.PrivateBacking u) (priv : Control.PrivateWrites u.external) :
    Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  have unpaused := no_pause_before_attest edge pid
  obtain ⟨t,en,found,ph,_,_⟩ := Sub.PhaseWindows.call_entry edge.call pid
  have hidden : Control.scrubContext s = none := Sub.PhaseWindows.hidden_of_saved found ph
  obtain ⟨ans,rfl⟩ : ∃ ans, d = .reply ans := by
    rcases edge.number with nr | nr
    · exact (attest_ioctl_completion GateContract.savedEntryIssue Pid1Entries.mainStackPremises.machine edge nr).1
    · exact (Receive.attest_draw_reply_active GateContract.savedEntryIssue edge.inv edge.machine edge.step edge.call pid nr).1
  obtain ⟨active,ip⟩ := attest_handler_return_pc edge.inv edge.machine edge.step edge.call pid edge.number
  have pc : u.RIP = 0x4000f8 ∨ u.RIP = 0x400157 := by split at ip <;> simp_all
  have captured := Control.activeContext active.1 active.2
  have off : u.RIP.toNat ∉ ReleasePC.stos ∧ u.RIP.toNat ∉ ReleasePC.pauseLoop ∧
      u.RIP ≠ 0x4000a7 ∧ u.RIP.toNat < 0x4011b1 ∧ 0x400000 ≤ u.RIP.toNat ∧ u.RIP.toNat < 0x407000 ∧
      Qemu.image.byte (0x23000 + (u.RIP.toNat - 0x400000)) = 0xc3 := by
    rcases pc with eq | eq <;> rw [eq] <;> decide +kernel
  obtain ⟨noStos,noPause,noRep,below,lo,hi,opcode⟩ := off
  let e : Edge := ⟨s,.reply ans,u,es⟩
  have scrub : Control.ScrubProgress (h ++ [e]) u := by
    constructor
    · intro ctx live site
      cases Option.some.inj (captured.symm.trans live)
      exact (noStos site).elim
    · intro pre step tail split peer ctx live site a n v progress
      rcases List.eq_nil_or_concat tail with rfl | ⟨prior,last,rfl⟩
      · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp split
        change Control.scrubContext s = some ctx at live
        rw [hidden] at live
        cases live
      · have split' : h ++ [e] = (pre ++ step :: prior) ++ [last] := by
          simpa only [List.concat_eq_append,List.append_assoc,List.cons_append] using split
        exact edge.inv.endpoint.refined.machine.scrub.peer pre step prior
          (List.append_singleton_inj.mp split').1 peer ctx live site a n v progress
    · rintro (⟨ctx,live,cut⟩ | ⟨z,member,pause⟩)
      · cases Option.some.inj (captured.symm.trans live)
        exact (noPause cut).elim
      · rcases List.mem_append.mp member with past | last
        · exact (unpaused z past pause).elim
        · obtain rfl := List.mem_singleton.mp last
          obtain ⟨ctx,live,_⟩ := pause
          change Control.scrubContext s = some ctx at live
          rw [hidden] at live
          cases live
    · rintro (⟨ctx,live,rep | loop⟩ | ⟨task,entry,lookup,phase,_⟩)
      · cases Option.some.inj (captured.symm.trans live)
        exact (noRep rep).elim
      · cases Option.some.inj (captured.symm.trans live)
        exact (noPause loop).elim
      · have user := active.2
        simp only [lookup,Option.any_some] at user
        rcases phase with p | p <;> simp [p,Task.Phase.isUser] at user
  obtain ⟨setup,ready⟩ := Sub.EmitCuts.WrapperSetup.wrapper_setup edge.inv edge.machine
    (fun inv => Invariant.machineInv inv) edge.step edge.call pid active
  obtain ⟨read,low⟩ := Receive.ret_stack_ready (MachineInv.step edge.inv edge.machine edge.step) active lo hi opcode
  exact Successor.machine_of_layout images scrub (Successor.dispatcher_main active below) priv backing
    (fun _ => setup) (fun _ => .inl (attest_ret_instruction pc ready read low))

end ProvableZdr.Gate.Proof.Pid1Crypto
