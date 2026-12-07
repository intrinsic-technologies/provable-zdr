import LinuxUserProofs.Lift.Engine
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import ProvableZdr.Gate.Contracts.CallSetup.StoreRanges
import ProvableZdr.Gate.Contracts.CallSetup.SlotStores

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CallSetup X86 X86Proofs X86.UserProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private noncomputable def nonceLocation (index : Nat) : Control.Location :=
  ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 3, index, Img.Fn.f_4011a0.b3 Img.place_f_4011a0⟩

/-- The two nonce stores on the common record path preserve every received body byte. -/
theorem record_nonce_stores_preserve {h} {s u : KernelState} {i : StepInputs} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = 0x4011ff ∨ s.RIP = 0x401206)
    (store : u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)})
    (offset : Nat) : Control.gateByte u (0x4510c0 + offset) = Control.gateByte s (0x4510c0 + offset) := by
  apply gateByte_of_store_list m active store
  intro x mem
  have localByte : 0x4479d0 ≤ x.1 ∧ x.1 < 0x447fb8 := by
    rcases pc with pc | pc
    · apply dispatcher_local_byte (offset := 0x1e0) (width := 4) m active (by rw [pc]; decide) _ (by decide) mem
      unfold pid1StoreRanges
      have found : Control.locate 0x4011ff = some (nonceLocation 24) := by kernel_rfl
      rw [pc,found]
      rfl
    · apply dispatcher_local_byte (offset := 0x1e4) (width := 8) m active (by rw [pc]; decide) _ (by decide) mem
      unfold pid1StoreRanges
      have found : Control.locate 0x401206 = some (nonceLocation 25) := by kernel_rfl
      rw [pc,found]
      rfl
  omega


private inductive NonceStore where
  | kind | index

private def NonceStore.pc : NonceStore → BitVec 64
  | .kind => 0x4011ff | .index => 0x401206

private def NonceStore.insn : NonceStore → Nat
  | .kind => 24 | .index => 25

private def NonceStore.bytes : NonceStore → List UInt8
  | .kind => [0x89,0xbc,0x24,0xe0,1,0,0]
  | .index => [0x48,0x89,0xb4,0x24,0xe4,1,0,0]

private theorem NonceStore.step {h s i u es} (op : NonceStore) (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = op.pc) (runStep : Engine.step P s (.run i) = .next u es) :
    u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} := by
  have gate := m.gateAt active (by rw [pc]; cases op <;> decide) (by rw [pc]; cases op <;> decide)
  have located : Control.locate op.pc = some (nonceLocation op.insn) := by cases op <;> kernel_rfl
  have guards := gate.pre (pc.symm ▸ located) i
  have code : ∀ x ∈ codeRange op.pc op.bytes, x ∈ Img.code := by
    cases op
    · apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) 0x11ff 7 <;> decide +kernel
    · apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
        (by simp [Img.sections]) 0x1206 8 <;> decide +kernel
  have bytes := m.fetch active code
  have free := refusal_of_codeAt s op.bytes (by cases op <;> decide)
    (by rw [pc]; exact fun j hj => (bytes _ (mem_codeRange _ _ j hj)).2) (by rw [pc]; cases op <;> decide)
  obtain ⟨task,user,_⟩ := m.user active
  have ready := gate.ready (by rw [pc]; cases op <;> decide +kernel) i
  unfold pid1Stores
  rw [pc,located]
  cases op with
  | kind =>
    have ip : s.RIP = Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 24 := pc
    have pre := (guards.2.2.2.2.2.2.2.2.1 ip).1
    obtain ⟨v,run,_,_,effect⟩ := engineStep_of_stepExact s pid1 task i user ready
      (StepEffectAt.of_models (fun _ => mov_m32_r32_low_effect_step_data 0x4011ff 7 (.sib 4 none 0 (.d32 0x1e0))
        (by decide) (by decide) (by decide)) _ _)
      (StepExactAt.of_models (fun _ => mov_m32_r32_low_effect_exact_data 0x4011ff 7 (.sib 4 none 0 (.d32 0x1e0))
        (by decide) (by decide) (by decide)) _ _) bytes pre free
    have same := (Step.Result.next.inj (run.symm.trans runStep)).1
    rw [←same,effect,applyWrites_byteStores]
    rfl
  | index =>
    have ip : s.RIP = Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 25 := pc
    have pre := (guards.2.2.2.2.2.2.2.2.2.1 ip).1
    obtain ⟨v,run,_,_,effect⟩ := engineStep_of_stepExact s pid1 task i user ready
      (StepEffectAt.of_models (fun _ => mov_m64_r64_effect_step_data 0x401206 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0x1e4))
        (by decide) (by decide) (by decide)) _ _)
      (StepExactAt.of_models (fun _ => mov_m64_r64_effect_exact_data 0x401206 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0x1e4))
        (by decide) (by decide) (by decide)) _ _) bytes pre free
    have same := (Step.Result.next.inj (run.symm.trans runStep)).1
    rw [←same,effect,applyWrites_byteStores]
    rfl

theorem record_nonce_run_store {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = 0x4011ff ∨ s.RIP = 0x401206)
    (step : Engine.step P s (.run i) = .next u es) :
    u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} := by
  rcases pc with first | second
  · exact NonceStore.kind.step m active first step
  · exact NonceStore.index.step m active second step

/-- Both nonce writes preserve the record on a reached PID-1 run. -/
theorem record_nonce_run_preserves {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = 0x4011ff ∨ s.RIP = 0x401206)
    (step : Engine.step P s (.run i) = .next u es) (offset : Nat) :
    Control.gateByte u (0x4510c0 + offset) = Control.gateByte s (0x4510c0 + offset) :=
  record_nonce_stores_preserve m active pc (record_nonce_run_store m active pc step) offset

end ProvableZdr.Gate.Proof.Receive
