import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseMachine
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch

/-! PID 1's steps in the release sleep loop (piece 4 (d)).

* `test_400f61`: `test rax,rax` sets SF to the sign of RAX (a copy of `Cleanup.fork_test_step`).
* `js_400f64`: `js 0x4009a6` follows SF (a copy of `Cleanup`'s private `jump_run`).
* `own_not_40034b`: PID 1's own instruction never shows PID 1 at the sleep wrapper's RET (a copy of
  `Sub.Kept.own_not_400216`, on the parts premise). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs
  X86Proofs.Lift CallSetup Census Census.Prov

namespace Sub.SealSite
open Sub.Kept

/-- `test rax,rax` at `0x400f61`. -/
theorem test_400f61 {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400f61) (test : StepInputs) :
    ∃ u, Engine.step P s (.run test) = .next u [] ∧ u.RIP = 0x400f64 ∧ u.external = s.external ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax).msb := by
  let machine := inv.endpoint.refined.machine
  obtain ⟨task,exec,_⟩ := machine.user active
  have code : ∀ x ∈ codeRange 0x400f61 [0x48,0x85,0xc0], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xf61 3 <;> decide +kernel
  have fetch := machine.fetch active code
  have atPc : CodeIn (codeRange s.RIP [0x48,0x85,0xc0]) s := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  have ready := (machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready (by rw [pc]; decide) test
  obtain ⟨u,tr,next,holds,frame⟩ := engineStep_of_stepExact s pid1 task test exec ready
    (StepEffectAt.of_model (test_r64_r64_effect_step 0x400f61 0x48 0xc0 (by decide) (by decide)) test.tsc test.pageFaultPresent)
    (StepExactAt.of_model (test_r64_r64_effect_exact 0x400f61 0x48 0xc0 (by decide) (by decide)) test.tsc test.pageFaultPresent)
    fetch pc (refusal_of_codeAt s _ (by decide) bytes low)
  have sf := holds.flags.2.2.2.2.1
  change (StatusFlags.ofRFLAGS u.RFLAGS).SF = _ at sf
  let val := (Operand.reg 0 : Operand 64).read s
  change _ = (val &&& val).msb at sf
  simp only [BitVec.and_self] at sf
  exact ⟨u,tr,holds.rip,frame,sf⟩

private def jsBytes : List UInt8 := 0x0f :: jccOpcode32 8 :: immBytes 32 (0xfffffa3c : BitVec 32)

private theorem js_bytes : ∀ x ∈ codeRange (0x400f64 : BitVec 64) jsBytes, x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xf64 6
  all_goals decide +kernel

/-- `js 0x4009a6` at `0x400f64`. -/
theorem js_400f64 {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400f64) (step : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧
      u.RIP = (if (StatusFlags.ofRFLAGS s.RFLAGS).SF then 0x4009a6 else 0x400f6a) := by
  have ready := (inv.endpoint.refined.machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide) i
  obtain ⟨task,exec,_⟩ := inv.endpoint.refined.machine.user active
  have fetch : CodeIn (codeRange (0x400f64 : BitVec 64) jsBytes) s :=
    inv.endpoint.refined.machine.fetch active js_bytes
  have atPc : CodeIn (codeRange s.RIP jsBytes) s := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  have free := refusal_of_codeAt s jsBytes (by decide) bytes low
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨u',run,_,holds,frame⟩ := engineStep_of_stepExact s pid1 task i exec ready
    (jcc_rel32_effect_step (σ := KernelData) 0x400f64 8 0xfffffa3c)
    (jcc_rel32_effect_exact (σ := KernelData) 0x400f64 8 0xfffffa3c) fetch
    ⟨pc,fun _ => by change _ < 2^47; decide⟩ free
  cases (Step.Result.next.inj (step.symm.trans run)).1
  refine ⟨frame, ?_⟩
  have dest := holds.rip
  change u.RIP = (if condHolds 8 _ then 0x4009a6 else 0x400f6a) at dest
  simpa only [condHolds_8] using dest

/-! ## No own instruction shows PID 1 at the sleep wrapper's RET -/

/-- No measured instruction other than the sleep SYSCALL lands on `0x40034b`. -/
theorem flows_avoid_40034b : successors.all (avoids 0x40034b) = true := by decide +kernel

theorem crypto_avoid_40034b : ReleasePC.cryptoCalls.all (fun r => r.2.2 != 0x40034b) = true := by
  decide +kernel

/-- No selected instruction shows PID 1 at a gate PC omitted by the ordinary and crypto
successor tables. A syscall instruction hides the issuing context until completion. -/
theorem own_not_at (parts : PartsOfInv) {target : BitVec 64}
    (lo : 0x400000 ≤ target.toNat) (hi : target.toNat < 0x407000)
    (flows : successors.all (avoids target.toNat) = true)
    (crypto : ReleasePC.cryptoCalls.all (fun r => r.2.2 != target.toNat) = true)
    {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    ¬ parentAt u target := by
  rintro ⟨ctx, shown, rip⟩
  have pts := parts inv
  rcases inv.endpoint.refined.machine.control active with gate | live
  · have reached := Census.gate_reached_of_gateInstruction gate
    obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
    have spec := specFn inv active rfl step
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := spec
      simp [Control.scrubContext, found, phase, bind, Option.bind] at shown
    | ord se np =>
      obtain ⟨row, holds, next⟩ := spec
      have selU : Control.selected u :=
        ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
      have uR : u.RIP.toNat = target.toNat := by
        rw [Control.activeContext selU.1 selU.2] at shown
        cases Option.some.inj shown
        rw [show u.RIP = (ThreadContext.capture u).RIP from rfl, rip]
      have avoid := List.all_eq_true.mp flows
      cases se with
      | retPop =>
        obtain ⟨_, f, tail, cs, _, urip⟩ := ret_target inv pts active mem holds next
        have frow := selected_top_frame_flow inv pts (parts.past inv) active reached cs
        have member : f ∈ callStack h := cs ▸ List.mem_cons_self
        obtain ⟨_, _, _, contEq⟩ := frame_fn inv member
        have a := avoid _ frow
        simp only [avoids, Bool.and_eq_true, bne_iff_ne, ne_eq] at a
        rw [urip, contEq] at uR
        exact a.2 uR
      | callPush n =>
        obtain ⟨t, shape, _, _⟩ := call_row mem
        have urip : u.RIP = t := by
          rcases shape with rfl | rfl
          · exact next.1
          · exact next.1
        have flow : flowOf s.RIP.toNat (.ord (.callPush n) np) = .call t.toNat (s.RIP.toNat + n) := by
          rcases shape with rfl | rfl <;> rfl
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.and_eq_true, bne_iff_ne, ne_eq] at a
        rw [urip] at uR
        exact a.1 uR
      | retireConst v =>
        have ok : (s.RIP.toNat == 0x400083 && nextFn s.RIP.toNat np) = true := rowFn_of_mem mem
        simp only [Bool.and_eq_true] at ok
        obtain ⟨ts, flow, uIn⟩ := next_step (se := .retireConst v) pts.stack.toSS active next ok.2
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.not_eq_true'] at a
        rw [uR] at uIn
        exact absurd uIn (by simpa using a)
      | keep | add _ | setConst _ | fromR12 =>
        obtain ⟨ts, flow, uIn⟩ := next_step pts.stack.toSS active next (rowFn_of_mem mem)
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.not_eq_true'] at a
        rw [uR] at uIn
        exact absurd uIn (by simpa using a)
  · rcases live_gate_arrival live step ⟨ctx, shown, rip⟩ lo hi with
      ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
    · simp [parentInstruction, active.1, active.2] at quiet
    · have c := List.all_eq_true.mp crypto _ call.call
      exact (bne_iff_ne.mp c) rfl

/-- PID 1's own instruction never shows PID 1 at `0x40034b`. (a copy of `Sub.Kept.own_not_400216`,
on the parts premise.) -/
theorem own_not_40034b (parts : PartsOfInv) {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    ¬ parentAt u 0x40034b := by
  exact own_not_at (target := 0x40034b) parts (by decide) (by decide) flows_avoid_40034b crypto_avoid_40034b inv active step

end Sub.SealSite
end ProvableZdr.Gate.Proof
