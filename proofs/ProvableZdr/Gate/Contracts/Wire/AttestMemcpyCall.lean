import ProvableZdr.Gate.Contracts.Wire.AttestKeyMoves
import X86Proofs.Instructions.Call.Triple

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

def AttestMove.callPC : AttestMove → BitVec 64
  | .save => 0x40194a | .intoRecord => 0x401bed | .record => 0x401c08
  | .reload => 0x402d35 | .nonce | .key => 0x406560

private def displacement : AttestMove → BitVec 32
  | .save => 0x5998 | .intoRecord => 0x56f5 | .record => 0x56da
  | .reload => 0x45ad | .nonce | .key => 0xd82

private def callBytes (site : AttestMove) := encodeCallM64 (.rip (displacement site))
private def measuredEffect (site : AttestMove) :=
  @callEffect KernelData (callMemPtr site.callPC (.rip (displacement site))) (site.callPC+6)

private theorem call_guard (site : AttestMove) {s : KernelState} (i : StepInputs)
    (gate : Control.GateInstruction s) (pc : s.RIP = site.callPC) :
    (∀ x ∈ codeRange site.callPC (callBytes site), x ∈ Img.code) ∧
    ForAllInputs (DataCallMemPre site.callPC (.rip (displacement site))) (attemptState s i.bits) ∧
    (measuredEffect site (attemptState s i.bits)).rip = 0x4067f0 ∧
    pid1Stores s i = (measuredEffect site (attemptState s i.bits)).writes.flatMap writeBytes := by
  cases site with
  | save =>
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn,Img.place_f_4011a0⟩,38,303,Img.Fn.f_4011a0.b38 Img.place_f_4011a0⟩
    have ip : s.RIP = Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 303 := pc
    have found : Control.locate (Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 303) = some loc := by kernel_rfl
    have guards := gate.pre (ip.symm ▸ found) i
    have exec := (guards.2.2.2.2.2.2.2.1 ip).1
    refine ⟨?_,exec.1,exec.2,?_⟩
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x194a 6 <;> decide +kernel
    · unfold pid1Stores
      rw [ip,found]
      rfl
  | intoRecord =>
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn,Img.place_f_4011a0⟩,40,390,Img.Fn.f_4011a0.b40 Img.place_f_4011a0⟩
    have ip : s.RIP = Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 390 := pc
    have found : Control.locate (Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 390) = some loc := by kernel_rfl
    have guards := gate.pre (ip.symm ▸ found) i
    have exec := (guards.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ip).1
    refine ⟨?_,exec.1,exec.2,?_⟩
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x1bed 6 <;> decide +kernel
    · unfold pid1Stores
      rw [ip,found]
      rfl
  | record =>
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn,Img.place_f_4011a0⟩,41,394,Img.Fn.f_4011a0.b41 Img.place_f_4011a0⟩
    have ip : s.RIP = Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 394 := pc
    have found : Control.locate (Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 394) = some loc := by kernel_rfl
    have guards := gate.pre (ip.symm ▸ found) i
    have exec := (guards.2.2.2.2.2.2.2.1 ip).1
    refine ⟨?_,exec.1,exec.2,?_⟩
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x1c08 6 <;> decide +kernel
    · unfold pid1Stores
      rw [ip,found]
      rfl
  | reload =>
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn,Img.place_f_4011a0⟩,77,1015,Img.Fn.f_4011a0.b77 Img.place_f_4011a0⟩
    have ip : s.RIP = Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 1015 := pc
    have found : Control.locate (Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 1015) = some loc := by kernel_rfl
    have guards := gate.pre (ip.symm ▸ found) i
    have exec := (guards.2.2.2.2.2.2.2.1 ip).1
    refine ⟨?_,exec.1,exec.2,?_⟩
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x2d35 6 <;> decide +kernel
    · unfold pid1Stores
      rw [ip,found]
      rfl
  | nonce =>
    let loc : Control.Location := ⟨⟨Img.Fn.f_406520.fn,Img.place_f_406520⟩,5,24,Img.Fn.f_406520.b5 Img.place_f_406520⟩
    have ip : s.RIP = Img.place_f_406520.pc Img.Fn.f_406520.code 24 := pc
    have found : Control.locate (Img.place_f_406520.pc Img.Fn.f_406520.code 24) = some loc := by kernel_rfl
    have guards := gate.pre (ip.symm ▸ found) i
    have exec := (guards.2.2.2.2.2.2.2.1 ip).1
    refine ⟨?_,exec.1,exec.2,?_⟩
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6560 6 <;> decide +kernel
    · unfold pid1Stores
      rw [ip,found]
      rfl
  | key =>
    let loc : Control.Location := ⟨⟨Img.Fn.f_406520.fn,Img.place_f_406520⟩,5,24,Img.Fn.f_406520.b5 Img.place_f_406520⟩
    have ip : s.RIP = Img.place_f_406520.pc Img.Fn.f_406520.code 24 := pc
    have found : Control.locate (Img.place_f_406520.pc Img.Fn.f_406520.code 24) = some loc := by kernel_rfl
    have guards := gate.pre (ip.symm ▸ found) i
    have exec := (guards.2.2.2.2.2.2.2.1 ip).1
    refine ⟨?_,exec.1,exec.2,?_⟩
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6560 6 <;> decide +kernel
    · unfold pid1Stores
      rw [ip,found]
      rfl

/-- Each of the release's four dispatcher CALLs and the encoder's shared CALL
pushes only its own return address and enters the measured memcpy with the
original source, destination and byte count. -/
theorem attest_memcpy_call_with_r12 {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (site : AttestMove) (pc : s.RIP = site.callPC) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 ∧ u.RIP = 0x4067f0 ∧ u.regValue .rsi = s.regValue .rsi ∧ u.regValue .rdi = s.regValue .rdi ∧
    u.regValue .rdx = s.regValue .rdx ∧
    u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} ∧
    ∀ a : Nat, (∀ j < 8, (pushAddr s + BitVec.ofNat 64 j).toNat ≠ a) →
      Control.gateByte u a = Control.gateByte s a := by
  have gate := m.gateAt active (by rw [pc]; cases site <;> decide) (by rw [pc]; cases site <;> decide)
  have ready := gate.ready (by rw [pc]; cases site <;> decide) i
  obtain ⟨task,exec,_⟩ := m.user active
  obtain ⟨text,guard,target,stores⟩ := call_guard site i gate pc
  have fetch := m.fetch active text
  have free : refusalFree (callBytes site) = true := by cases site <;> decide
  obtain ⟨placed,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP (callBytes site)) s by rw [pc]; exact fetch)
    (refusalFree_ne_nil free) (by cases site <;> decide)
  have allow := refusal_of_codeAt s _ free placed low
  let am := AddrMode.rip (displacement site)
  obtain ⟨v,step,_,holds,back⟩ := engineStep_of_stepExact s pid1 task i exec ready
    (StepEffectAt.of_models (fun _ => call_m64_effect_step_data site.callPC am (by cases site <;> decide) (by rfl) (by rfl)) _ _)
    (StepExactAt.of_models (fun _ => call_m64_effect_exact_data site.callPC am (by cases site <;> decide) (by rfl) (by rfl)) _ _)
    fetch guard allow
  cases (Step.Result.next.inj (step.symm.trans ran)).1
  have frame : u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} := back.trans ((applyWrites_byteStores ..).trans (by rw [stores]; rfl))
  refine ⟨holds.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,holds.rip.trans target,holds.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl,
    holds.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl,
    holds.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl,frame,?_⟩
  intro a outside
  apply gateByte_of_store_list m active frame
  intro x mem
  rw [stores] at mem
  simp only [measuredEffect,callEffect,pushEffect,List.flatMap_cons,List.flatMap_nil,writeBytes,List.nil_append,List.append_nil] at mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  exact outside j (List.mem_range.mp hj)

theorem attest_memcpy_call {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (site : AttestMove) (pc : s.RIP = site.callPC) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    u.RIP = 0x4067f0 ∧ u.regValue .rsi = s.regValue .rsi ∧ u.regValue .rdi = s.regValue .rdi ∧
    u.regValue .rdx = s.regValue .rdx ∧
    u.external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (pid1Stores s i)} ∧
    ∀ a : Nat, (∀ j < 8, (pushAddr s + BitVec.ofNat 64 j).toNat ≠ a) →
      Control.gateByte u a = Control.gateByte s a :=
  (attest_memcpy_call_with_r12 m active site pc i ran).2

end ProvableZdr.Gate.Contracts.Wire
