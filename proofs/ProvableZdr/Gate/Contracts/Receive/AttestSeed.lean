import ProvableZdr.Gate.Proof.ReceiveAttest
import ProvableZdr.Gate.Proof.ReceivePhaseFrame
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffectCoverage
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers

/-! ATTEST seed-slot preservation (gate_phase block 31).

After getrandom returned 32 bytes at `[rsp+0x20]` (0x4479f0), the success block stores
seventeen locals and sets six argument registers before the CALL to
`p256_secret_key_from_bytes` at 0x401547. No store reaches `[rsp+0x20, rsp+0x40)`, and
every interleaved decision leaves PID 1's memory alone, so every edge from the first
store to the CALL keeps the 32 seed bytes. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open X86Proofs.Lift CallSetup CryptoBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The seventeen stack stores of block 31, in program order. -/
def attestStorePCs : List (BitVec 64) :=
  [0x401462,0x40146e,0x40147a,0x401486,0x401492,0x40149a,0x4014a6,0x4014ae,0x4014ba,
   0x4014c6,0x4014d2,0x4014de,0x4014ea,0x4014f6,0x401502,0x40150e,0x40151a]

/-- The six argument-register assignments before the CALL. -/
def attestMovePCs : List (BitVec 64) := [0x401522,0x401527,0x40152d,0x401535,0x401538,0x401540]

def attestSetupPCs : List (BitVec 64) := attestStorePCs ++ attestMovePCs

/-- Block 31 from its first store through the CALL position. -/
def attestSetupPath : InstructionPath := ⟨fun j => (attestSetupPCs ++ [0x401547]).getD j 0, 23⟩

private noncomputable def seedStores : List DispatcherStore :=
  [phase_store 0x401462, 0x98, 8, 31, 148, Img.Fn.f_4011a0.b31,
   phase_store 0x40146e, 0x90, 8, 31, 149, Img.Fn.f_4011a0.b31,
   phase_store 0x40147a, 0x88, 8, 31, 150, Img.Fn.f_4011a0.b31,
   phase_store 0x401486, 0x80, 8, 31, 151, Img.Fn.f_4011a0.b31,
   phase_store 0x401492, 0x140, 8, 31, 152, Img.Fn.f_4011a0.b31,
   phase_store 0x40149a, 0xf8, 8, 31, 153, Img.Fn.f_4011a0.b31,
   phase_store 0x4014a6, 0x228, 1, 31, 154, Img.Fn.f_4011a0.b31,
   phase_store 0x4014ae, 0x220, 8, 31, 155, Img.Fn.f_4011a0.b31,
   phase_store 0x4014ba, 0x218, 8, 31, 156, Img.Fn.f_4011a0.b31,
   phase_store 0x4014c6, 0x210, 8, 31, 157, Img.Fn.f_4011a0.b31,
   phase_store 0x4014d2, 0x208, 8, 31, 158, Img.Fn.f_4011a0.b31,
   phase_store 0x4014de, 0x200, 8, 31, 159, Img.Fn.f_4011a0.b31,
   phase_store 0x4014ea, 0x1f8, 8, 31, 160, Img.Fn.f_4011a0.b31,
   phase_store 0x4014f6, 0x1f0, 8, 31, 161, Img.Fn.f_4011a0.b31,
   phase_store 0x401502, 0x1e8, 8, 31, 162, Img.Fn.f_4011a0.b31,
   phase_store 0x40150e, 0x1e0, 8, 31, 163, Img.Fn.f_4011a0.b31,
   phase_store 0x40151a, 0x0, 8, 31, 164, Img.Fn.f_4011a0.b31]

private theorem seed_rows : ∀ row ∈ seedStores,
    row.pc ∈ dispatcherLocalStores.map DispatcherStore.pc ∧
      (row.offset + row.width ≤ 0x20 ∨ 0x40 ≤ row.offset) := by
  decide +kernel

private theorem seed_row_pcs : seedStores.map DispatcherStore.pc = attestStorePCs.map BitVec.toNat := by
  decide +kernel

/-- One fixed-RSP store outside `[rsp+0x20, rsp+0x40)` keeps the seed bytes. -/
private theorem store_keeps_seed {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (row : DispatcherStore) (site : s.RIP.toNat = row.pc)
    (listed : row.pc ∈ dispatcherLocalStores.map DispatcherStore.pc)
    (apart : row.offset + row.width ≤ 0x20 ∨ 0x40 ≤ row.offset)
    (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ ∀ j < 32, Control.gateByte u (0x4479f0+j) = Control.gateByte s (0x4479f0+j) := by
  have backing := dispatcher_local_backing m active (by rw [site]; exact listed) run
  refine ⟨by unfold KernelTables; rw [backing], fun j hj => gateByte_of_store_list m active backing ?_⟩
  intro x mem eq
  obtain ⟨a,n,inRange,k,hk,addr⟩ := pid1StoreRange_of_byte mem
  rw [row.range s i site, List.mem_singleton] at inRange
  cases inRange
  have sp : (s.regValue .rsp).toNat = 0x4479d0 :=
    m.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl (by
      change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4
      rw [site]; exact row.body))
  have small := row.locals
  rw [addr] at eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, sp, Nat.reducePow] at eq
  omega

private theorem keep_401522 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401522) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0xbe,0x01,0x00,0x00,0x00]
    (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x401522 0xbe (by decide) 0x1) _ _)
    (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x401522 0xbe (by decide) 0x1) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1522 5 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_401527 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401527) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x41,0xb8,0x49,0x00,0x00,0x00]
    (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step 0x401527 0x41 0xb8 (by decide) (by decide) 73) _ _)
    (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact 0x401527 0x41 0xb8 (by decide) (by decide) 73) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1527 6 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_40152d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x40152d) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x48,0x8d,0xbc,0x24,0x40,0x01,0x00,0x00]
    (StepEffectAt.of_model (lea_r64_effect_step 0x40152d 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (lea_r64_effect_exact 0x40152d 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x152d 8 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_401535 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401535) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x4c,0x89,0xe2]
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x401535 0x4c 0xe2 (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x401535 0x4c 0xe2 (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1535 3 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_401538 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401538) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x48,0x8d,0x8c,0x24,0xe0,0x01,0x00,0x00]
    (StepEffectAt.of_model (lea_r64_effect_step 0x401538 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (lea_r64_effect_exact 0x401538 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1538 8 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_401540 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401540) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x49,0xc7,0xc1,0x00,0x10,0x30,0x00]
    (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x401540 0x49 0xc1 (by decide) (by decide) (by decide) 0x301000) _ _)
    (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x401540 0x49 0xc1 (by decide) (by decide) (by decide) 0x301000) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1540 7 <;> decide +kernel
  all_goals first | rfl | decide +kernel

/-- Later local stores in the successful scalar setup avoid the saved RBP word. -/
theorem attest_descriptor_store {pc : BitVec 64} (atStore : pc ∈ attestStorePCs.drop 5) :
    ∃ row : DispatcherStore, pc.toNat = row.pc ∧ row.pc ∈ dispatcherLocalStores.map DispatcherStore.pc ∧
      (row.offset + row.width ≤ 0x140 ∨ 0x148 ≤ row.offset) := by
  have atNat := List.mem_map_of_mem (f := BitVec.toNat) atStore
  rw [List.map_drop,←seed_row_pcs,←List.map_drop] at atNat
  obtain ⟨row,inTail,eq⟩ := List.mem_map.mp atNat
  have away : ∀ r ∈ seedStores.drop 5, r.offset + r.width ≤ 0x140 ∨ 0x148 ≤ r.offset := by decide +kernel
  exact ⟨row,eq.symm,(seed_rows row (List.mem_of_mem_drop inTail)).1,away row inTail⟩

theorem attest_setup_move_external {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (move : s.RIP ∈ attestMovePCs) : u.external = s.external := by
  unfold attestMovePCs at move
  simp only [List.mem_cons,List.not_mem_nil,or_false] at move
  rcases move with pc | pc | pc | pc | pc | pc
  · exact keep_401522 m active pc run
  · exact keep_401527 m active pc run
  · exact keep_40152d m active pc run
  · exact keep_401535 m active pc run
  · exact keep_401538 m active pc run
  · exact keep_401540 m active pc run

/-- Each PID-1 instruction of the setup block keeps the kernel tables and the seed. -/
theorem attest_setup_step_keeps_seed {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (site : s.RIP ∈ attestSetupPCs) :
    KernelTables s u ∧ ∀ j < 32, Control.gateByte u (0x4479f0+j) = Control.gateByte s (0x4479f0+j) := by
  have unchanged (same : u.external = s.external) :
      KernelTables s u ∧ ∀ j < 32, Control.gateByte u (0x4479f0+j) = Control.gateByte s (0x4479f0+j) :=
    ⟨by unfold KernelTables; rw [same], fun _ _ => by simp only [Control.gateByte,same]⟩
  rcases List.mem_append.mp site with store | move
  · have named := List.mem_map_of_mem (f := BitVec.toNat) store
    rw [←seed_row_pcs] at named
    obtain ⟨row,member,eq⟩ := List.mem_map.mp named
    obtain ⟨listed,apart⟩ := seed_rows row member
    exact store_keeps_seed m active row eq.symm listed apart run
  · exact unchanged (attest_setup_move_external m active run move)

theorem attest_setup_protected : ProtectedInterior attestSetupPath := by
  unfold ProtectedInterior
  decide +kernel

/-- The setup block's interior is protected by the common transfer classification. -/
theorem attest_setup_incoming (coverage : GateTransferCoverage) : NoExceptionalIncoming attestSetupPath :=
  NoExceptionalIncoming.of_transfers attest_setup_protected (by decide +kernel) coverage

end ProvableZdr.Gate.Proof.Receive
