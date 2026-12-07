import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.CallSetup.CryptoTransfers

/-! LOAD's ECDH CALL (0x402288, `p256_ecdh_diffie_hellman`): the descriptor words of gate_phase
block 50, from `lea r15,[rbx+0x3000]` at 0x402187 through the six argument moves.

* `[rsp+0xf8]` = rbx+0x3000 (the session's secret-key buffer), stored from R15 at 0x4021b2;
* `[rsp+0x100]` = rsp+0x80 (the decoded peer key buffer), stored from RAX at 0x4021c2;
* `[rsp+0x160]` = 32 and `[rsp+0x168]` = 65, the two input lengths.
Registers come from `p256_prefix (site := .agreement)`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open X86Proofs.Lift CallSetup CryptoBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def agreementPCs : List (BitVec 64) :=
  [0x402187,0x40218e,0x402197,0x4021a0,0x4021a9,0x4021b2,0x4021ba,0x4021c2,0x4021ca,0x4021d6,
   0x4021e2,0x4021ea,0x4021f6,0x402202,0x40220e,0x40221a,0x402226,0x402232,0x40223e,0x40224a,
   0x402256,0x40225e,0x402266,0x40226e,0x402276,0x40227b,0x402281]

private theorem agreement_index : 6 < callBlocks.length := by decide +kernel

/-- Block 50 from `lea r15` through the CALL position: `callBlocks[6]`. -/
noncomputable def agreementPath : InstructionPath := (callBlocks[6]'agreement_index).path

theorem agreement_incoming (coverage : GateTransferCoverage) : NoExceptionalIncoming agreementPath :=
  crypto_caller_of_transfers (List.getElem_mem agreement_index) coverage

theorem agreement_incoming_on {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w) :
    ¬ ExceptionalIncoming h agreementPath :=
  PriorTransfers.noExceptional transfers inv (crypto_caller_protected (List.getElem_mem agreement_index))
    (crypto_caller_single (List.getElem_mem agreement_index))

private theorem agreement_steps : agreementPath.steps = 27 := by decide +kernel

private theorem agreement_measured : (List.range 27).map agreementPath.pc = agreementPCs := by
  decide +kernel

private theorem agreement_last : agreementPath.pc 27 = 0x402288 := by decide +kernel

private theorem agreement_away : ∀ j < agreementPath.steps, agreementPath.pc (j+1) ≠ 0x400000 := by
  decide +kernel

private noncomputable def agreementStores : List DispatcherStore :=
  [phase_store 0x40218e, 0x60, 8, 50, 583, Img.Fn.f_4011a0.b50,
   phase_store 0x402197, 0x58, 8, 50, 584, Img.Fn.f_4011a0.b50,
   phase_store 0x4021a0, 0x50, 8, 50, 585, Img.Fn.f_4011a0.b50,
   phase_store 0x4021a9, 0x48, 8, 50, 586, Img.Fn.f_4011a0.b50,
   phase_store 0x4021b2, 0xf8, 8, 50, 587, Img.Fn.f_4011a0.b50,
   phase_store 0x4021c2, 0x100, 8, 50, 589, Img.Fn.f_4011a0.b50,
   phase_store 0x4021ca, 0x160, 8, 50, 590, Img.Fn.f_4011a0.b50,
   phase_store 0x4021d6, 0x168, 8, 50, 591, Img.Fn.f_4011a0.b50,
   phase_store 0x4021e2, 0x228, 1, 50, 592, Img.Fn.f_4011a0.b50,
   phase_store 0x4021ea, 0x220, 8, 50, 593, Img.Fn.f_4011a0.b50,
   phase_store 0x4021f6, 0x218, 8, 50, 594, Img.Fn.f_4011a0.b50,
   phase_store 0x402202, 0x210, 8, 50, 595, Img.Fn.f_4011a0.b50,
   phase_store 0x40220e, 0x208, 8, 50, 596, Img.Fn.f_4011a0.b50,
   phase_store 0x40221a, 0x200, 8, 50, 597, Img.Fn.f_4011a0.b50,
   phase_store 0x402226, 0x1f8, 8, 50, 598, Img.Fn.f_4011a0.b50,
   phase_store 0x402232, 0x1f0, 8, 50, 599, Img.Fn.f_4011a0.b50,
   phase_store 0x40223e, 0x1e8, 8, 50, 600, Img.Fn.f_4011a0.b50,
   phase_store 0x40224a, 0x1e0, 8, 50, 601, Img.Fn.f_4011a0.b50,
   phase_store 0x402256, 0x0, 8, 50, 602, Img.Fn.f_4011a0.b50]

private theorem agreement_stores_listed : ∀ row ∈ agreementStores,
    row.pc ∈ dispatcherLocalStores.map DispatcherStore.pc := by
  decide +kernel

/-- The six measured argument moves: The `p256RegisterMoves` rows for the agreement site. -/
def agreementMoves : List RegisterMove := (p256RegisterMoves.drop 18).take 6

private theorem agreement_moves_listed : ∀ row ∈ agreementMoves, row ∈ abiRegisterMoves :=
  fun _ mem => List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))

private def agreementStorePCs : List Nat :=
  [0x40218e,0x402197,0x4021a0,0x4021a9,0x4021b2,0x4021c2,0x4021ca,0x4021d6,0x4021e2,0x4021ea,
   0x4021f6,0x402202,0x40220e,0x40221a,0x402226,0x402232,0x40223e,0x40224a,0x402256]

private theorem agreement_store_pcs : agreementStores.map DispatcherStore.pc = agreementStorePCs := by
  decide +kernel

private def agreementMovePCs : List Nat := [0x40225e,0x402266,0x40226e,0x402276,0x40227b,0x402281]

private theorem agreement_move_pcs : agreementMoves.map RegisterMove.pc = agreementMovePCs := by
  decide +kernel

private def agreementPCNats : List Nat :=
  [0x402187,0x40218e,0x402197,0x4021a0,0x4021a9,0x4021b2,0x4021ba,0x4021c2,0x4021ca,0x4021d6,
   0x4021e2,0x4021ea,0x4021f6,0x402202,0x40220e,0x40221a,0x402226,0x402232,0x40223e,0x40224a,
   0x402256,0x40225e,0x402266,0x40226e,0x402276,0x40227b,0x402281]

private theorem agreement_pc_nats : agreementPCs.map BitVec.toNat = agreementPCNats := by
  decide +kernel

/-- Every instruction of the block is a listed store, a listed move, or one of the two LEAs.
(Decided over `Nat`: quantifying over the `BitVec` list in the kernel is far slower.) -/
private theorem agreement_cover_nat : ∀ n ∈ agreementPCNats,
    n ∈ agreementStorePCs ∨ n ∈ agreementMovePCs ∨ n = 0x402187 ∨ n = 0x4021ba := by
  decide +kernel

private def agreementSpecs : List (Nat × Nat × Nat) :=
  [(0x40218e,0x60,8),(0x402197,0x58,8),(0x4021a0,0x50,8),(0x4021a9,0x48,8),(0x4021b2,0xf8,8),
   (0x4021c2,0x100,8),(0x4021ca,0x160,8),(0x4021d6,0x168,8),(0x4021e2,0x228,1),(0x4021ea,0x220,8),
   (0x4021f6,0x218,8),(0x402202,0x210,8),(0x40220e,0x208,8),(0x40221a,0x200,8),(0x402226,0x1f8,8),
   (0x402232,0x1f0,8),(0x40223e,0x1e8,8),(0x40224a,0x1e0,8),(0x402256,0x0,8)]

private theorem agreement_specs :
    agreementStores.map (fun row => (row.pc, row.offset, row.width)) = agreementSpecs := by
  decide +kernel

private theorem agreement_cover : ∀ p ∈ agreementPCs,
    p.toNat ∈ agreementStores.map DispatcherStore.pc ∨ p.toNat ∈ agreementMoves.map RegisterMove.pc ∨
      p.toNat = 0x402187 ∨ p.toNat = 0x4021ba := by
  intro p mem
  rw [agreement_store_pcs, agreement_move_pcs]
  apply agreement_cover_nat
  rw [←agreement_pc_nats]
  exact List.mem_map_of_mem mem

/-- `lea r15,[rbx+0x3000]`. -/
private theorem lea_r15 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x402187) (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.regValue .r15 = s.regValue .rbx + 0x3000 := by
  obtain ⟨ref,found,_⟩ := m.user active
  have ready := (m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide +kernel) i
  have code : ∀ x ∈ codeRange 0x402187 [0x4c,0x8d,0xbb,0x00,0x30,0x00,0x00], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x2187 7 <;> decide +kernel
  have fetched : CodeIn (codeRange 0x402187 [0x4c,0x8d,0xbb,0x00,0x30,0x00,0x00]) s :=
    fun x mem => m.code active x (code x mem)
  have source : CodeIn (codeRange s.RIP [0x4c,0x8d,0xbb,0x00,0x30,0x00,0x00]) s := pc ▸ fetched
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn source (by decide) (by decide)
  have free := refusal_of_codeAt s [0x4c,0x8d,0xbb,0x00,0x30,0x00,0x00] (by decide) bytes low
  obtain ⟨v,actual,_,holds,kernel⟩ := engineStep_of_stepExact s pid1 ref i found ready
    (StepEffectAt.of_model (lea_r64_effect_step 0x402187 0x4c (by decide) 7 (.base 3 (.d32 0x3000)) (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (lea_r64_effect_exact 0x402187 0x4c (by decide) 7 (.base 3 (.d32 0x3000)) (by decide) (by decide) (by decide)) _ _)
    fetched pc free
  obtain rfl := (Step.Result.next.inj (actual.symm.trans run)).1
  exact ⟨kernel, holds.writes⟩

/-- `lea rax,[rsp+0x80]`. -/
private theorem lea_rax {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4021ba) (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ u.regValue .rax = s.regValue .rsp + 0x80 := by
  obtain ⟨ref,found,_⟩ := m.user active
  have ready := (m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide +kernel) i
  have code : ∀ x ∈ codeRange 0x4021ba [0x48,0x8d,0x84,0x24,0x80,0x00,0x00,0x00], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x21ba 8 <;> decide +kernel
  have fetched : CodeIn (codeRange 0x4021ba [0x48,0x8d,0x84,0x24,0x80,0x00,0x00,0x00]) s :=
    fun x mem => m.code active x (code x mem)
  have source : CodeIn (codeRange s.RIP [0x48,0x8d,0x84,0x24,0x80,0x00,0x00,0x00]) s := pc ▸ fetched
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn source (by decide) (by decide)
  have free := refusal_of_codeAt s [0x48,0x8d,0x84,0x24,0x80,0x00,0x00,0x00] (by decide) bytes low
  obtain ⟨v,actual,_,holds,kernel⟩ := engineStep_of_stepExact s pid1 ref i found ready
    (StepEffectAt.of_model (lea_r64_effect_step 0x4021ba 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (lea_r64_effect_exact 0x4021ba 0x48 (by decide) 0 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)) _ _)
    fetched pc free
  obtain rfl := (Step.Result.next.inj (actual.symm.trans run)).1
  exact ⟨kernel, holds.writes⟩

/-- Every instruction of the block keeps any window of the dispatcher locals that its store,
if any, does not reach. -/
private theorem agreement_keeps {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (site : s.RIP ∈ agreementPCs) {lo len : Nat}
    (apart : ∀ row ∈ agreementStores, row.pc = s.RIP.toNat →
      row.offset + row.width ≤ lo ∨ lo + len ≤ row.offset) :
    KernelTables s u ∧ ∀ j < len,
      Control.gateByte u (0x4479d0 + lo + j) = Control.gateByte s (0x4479d0 + lo + j) := by
  have same (ext : u.external = s.external) : KernelTables s u ∧ ∀ j < len,
      Control.gateByte u (0x4479d0 + lo + j) = Control.gateByte s (0x4479d0 + lo + j) :=
    ⟨by unfold KernelTables; rw [ext], fun _ _ => by simp only [Control.gateByte,ext]⟩
  rcases agreement_cover _ site with store | move | pc | pc
  · obtain ⟨row,member,eq⟩ := List.mem_map.mp store
    exact store_keeps_window m active row eq.symm (agreement_stores_listed row member) (apart row member eq) run
  · obtain ⟨row,member,eq⟩ := List.mem_map.mp move
    exact same (move_keeps m active row (agreement_moves_listed row member) eq.symm run).2.1
  · exact same (lea_r15 m active (by apply BitVec.eq_of_toNat_eq; exact pc) run).1
  · exact same (lea_rax m active (by apply BitVec.eq_of_toNat_eq; exact pc) run).1

/-- Setting up the ECDH descriptors leaves all 65 bytes of the decoded peer key intact. -/
theorem agreement_keeps_peer (j : Fin agreementPath.steps) {h s i u es}
    (m : Control.MachineControl h s) (active : Control.selected s) (pc : s.RIP = agreementPath.pc j.val)
    (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ ∀ n < 65, Control.gateByte u (0x447a50+n) = Control.gateByte s (0x447a50+n) := by
  apply agreement_keeps (lo := 0x80) (len := 65) m active run
  · rw [pc,← agreement_measured]
    exact List.mem_map.mpr ⟨j.val,List.mem_range.mpr (agreement_steps ▸ j.isLt),rfl⟩
  · intro row mem _
    have spec := List.mem_map_of_mem (f := fun r : DispatcherStore => (r.pc,r.offset,r.width)) mem
    rw [agreement_specs] at spec
    have checked : agreementSpecs.all (fun r => decide (r.2.1 + r.2.2 ≤ 0x80 ∨ 0x80 + 65 ≤ r.2.1)) = true :=
      by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked _ spec)

/-- The four zero stores between `lea r15` and the R15 store. -/
private noncomputable def r15Rows : List GateEffectSite := [
    phase_effect 0x40218e, [0x48, 0xC7, 0x44, 0x24, 0x60, 0x00, 0x00, 0x00, 0x00], 9, 50, 583, Img.Fn.f_4011a0.b50, 2,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x40218e 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x60)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x40218e 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x60)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x402197, [0x48, 0xC7, 0x44, 0x24, 0x58, 0x00, 0x00, 0x00, 0x00], 9, 50, 584, Img.Fn.f_4011a0.b50, 3,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x402197 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x58)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x402197 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x58)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x4021a0, [0x48, 0xC7, 0x44, 0x24, 0x50, 0x00, 0x00, 0x00, 0x00], 9, 50, 585, Img.Fn.f_4011a0.b50, 4,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x4021a0 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x50)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x4021a0 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x50)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x4021a9, [0x48, 0xC7, 0x44, 0x24, 0x48, 0x00, 0x00, 0x00, 0x00], 9, 50, 586, Img.Fn.f_4011a0.b50, 5,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x4021a9 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x48)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x4021a9 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x48)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))]

private theorem r15_rows_pcs : r15Rows.map GateEffectSite.pc = [0x40218e,0x402197,0x4021a0,0x4021a9] := by
  decide +kernel

private theorem r15_rows_regs : ∀ row ∈ r15Rows, ∀ (t : KernelState) (n : BitVec 5),
    Component.reg n ∉ (row.effect t).components := by
  intro row mem t n
  simp only [r15Rows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> simp [GateEffectSite.ofModels, movM64Imm32Effect]

private theorem r15_keep {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (site : s.RIP ∈ [0x40218e,0x402197,0x4021a0,0x4021a9]) :
    KernelTables s u ∧ u.regValue .r15 = s.regValue .r15 := by
  rw [←r15_rows_pcs] at site
  obtain ⟨row,member,eq⟩ := List.mem_map.mp site
  obtain ⟨tables,regs⟩ := store_keeps_registers row m active eq.symm run (r15_rows_regs row member)
  exact ⟨tables, regs .r15⟩

private theorem stack_at {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (m.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl pc))

/-! ### The four descriptor words at the CALL -/

private noncomputable def w15Row : GateEffectSite :=
phase_effect 0x4021b2, [0x4C, 0x89, 0xBC, 0x24, 0xF8, 0x00, 0x00, 0x00], 8, 50, 587, Img.Fn.f_4011a0.b50, 6,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x4021b2 0x4c (by decide +kernel) 7 (.sib 4 none 0 (.d32 0xf8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x4021b2 0x4c (by decide +kernel) 7 (.sib 4 none 0 (.d32 0xf8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

private noncomputable def waxRow : GateEffectSite :=
phase_effect 0x4021c2, [0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00], 8, 50, 589, Img.Fn.f_4011a0.b50, 9,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x4021c2 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0x100)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x4021c2 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0x100)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

private noncomputable def w160Row : GateEffectSite :=
phase_effect 0x4021ca, [0x48, 0xC7, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00], 12, 50, 590, Img.Fn.f_4011a0.b50, 10,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x4021ca 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x160)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x20)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x4021ca 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x160)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x20)) tsc pf))

private noncomputable def w168Row : GateEffectSite :=
phase_effect 0x4021d6, [0x48, 0xC7, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x41, 0x00, 0x00, 0x00], 12, 50, 591, Img.Fn.f_4011a0.b50, 11,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x4021d6 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x168)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x41)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x4021d6 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x168)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x41)) tsc pf))


private theorem invariant_at {h s w front x back} (inv : Invariant installed h s w)
    (split : h = front ++ x :: back) : ∃ cursor, Invariant installed front x.before cursor := by
  obtain ⟨cursor,arch⟩ := inv.prefix front.length x (by simp [split])
  refine ⟨cursor,?_⟩
  rw [split] at arch
  simpa using arch


private theorem agreement_word_on {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x402288) (incoming : ¬ ExceptionalIncoming h agreementPath)
    {A : List (BitVec 64)} {q : BitVec 64} {k : Nat} (measured : agreementPCs = A ++ q :: agreementPCs.drop k)
    (outside : ¬ ChildWindow q.toNat) (off : Nat) (value : KernelState → BitVec 64)
    (later : ∀ n ∈ agreementPCNats.drop k, ∀ spec ∈ agreementSpecs, spec.1 = n →
      spec.2.1 + spec.2.2 ≤ off ∨ off + 8 ≤ spec.2.1)
    (bss : 0x408000 ≤ 0x4479d0 + off ∧ 0x4479d0 + off + 8 ≤ 0x554728)
    (writes : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s → s.RIP = q →
      Engine.step P s (.run i) = .next u es →
      KernelTables s u ∧ memLoad u.external (BitVec.ofNat 64 (0x4479d0 + off)) 64 = value s) :
    ∃ front x back, h = front ++ x :: back ∧ parentInstruction x = some q ∧
      ∀ j < 8, Control.gateByte s (0x4479d0 + off + j) = some (storedByte (value x.before) j) := by
  let f : KernelState → Nat → Option UInt8 := fun t j => if j < 8 then Control.gateByte t (0x4479d0 + off + j) else none
  obtain ⟨front,x,back,i,hist,hist',split,ran,_,mx,selx,ip,step,mx',carry⟩ :=
    block_after_on inv active incoming agreement_away (Nat.le_of_eq agreement_steps.symm) (by rw [pc, agreement_last])
      (agreement_measured.trans measured) outside f
      (fun m sel run site => by
        have inBlock := List.mem_of_mem_drop site
        have natSite := List.mem_map_of_mem (f := BitVec.toNat) site
        rw [List.map_drop, agreement_pc_nats] at natSite
        obtain ⟨tables,kept⟩ := agreement_keeps m sel run inBlock (lo := off) (len := 8)
          (fun row member eq => by
            have spec : (row.pc, row.offset, row.width) ∈ agreementSpecs := by
              rw [←agreement_specs]; exact List.mem_map_of_mem (f := fun row => (row.pc, row.offset, row.width)) member
            exact later _ natSite _ spec eq)
        exact ⟨tables, funext fun j => by
          simp only [f]; split
          · exact kept j (by assumption)
          · rfl⟩)
      (fun same => funext fun j => by simp only [f, byte_view same])
  obtain ⟨tables,word⟩ := writes mx selx ip step
  obtain ⟨selx',kept⟩ := carry tables
  refine ⟨front,x,back,split,ran,fun j hj => ?_⟩
  have atEnd := congrFun kept j
  simp only [f, hj, ↓reduceIte] at atEnd
  rw [atEnd]
  exact stored_word_bytes mx' selx' (0x4479d0 + off) (value x.before) word bss.1 bss.2 j hj

theorem agreement_descriptors_on {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x402288) :
    (∃ front y back, h = front ++ y :: back ∧ parentInstruction y = some 0x402187 ∧
      ∀ j < 8, Control.gateByte s (0x447ac8 + j) = some (storedByte (y.before.regValue .rbx + 0x3000) j)) ∧
    (∀ j < 8, Control.gateByte s (0x447ad0 + j) = some (storedByte (0x447a50 : BitVec 64) j)) ∧
    (∀ j < 8, Control.gateByte s (0x447b30 + j) = some (storedByte (0x20 : BitVec 64) j)) ∧
    (∀ j < 8, Control.gateByte s (0x447b38 + j) = some (storedByte (0x41 : BitVec 64) j)) := by
  have site (p : BitVec 64) (eq : p = 0x4021b2 ∨ p = 0x4021c2 ∨ p = 0x4021ca ∨ p = 0x4021d6 ∨
      p = 0x4021ba ∨ p = 0x402187) : 0x4011b1 ≤ p.toNat ∧ p.toNat ≤ 0x4057e4 := by
    rcases eq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have incoming := agreement_incoming_on transfers inv
  -- [rsp+0xf8] := R15 at 0x4021b2.
  obtain ⟨front,x,back,split,ran,word⟩ := agreement_word_on inv active pc incoming
    (A := [0x402187,0x40218e,0x402197,0x4021a0,0x4021a9]) (q := 0x4021b2)
    (k := 6) rfl (by decide) 0xf8 (fun t => t.regValue .r15)
    (by decide +kernel) (by decide)
    (fun {h' s' i' u' es'} m sel ip step => by
      have result := w15Row.step m sel ip step
      refine ⟨by unfold KernelTables; rw [result.2], ?_⟩
      have stored := result.1.writes
      change memLoad u'.external (s'.regValue .rsp + 0xf8) 64 = s'.regValue .r15 at stored
      rw [stack_at m sel (by rw [ip]; decide),
        show (0x4479d0 : BitVec 64) + 0xf8 = BitVec.ofNat 64 (0x4479d0 + 0xf8) by decide] at stored
      exact stored)
  obtain ⟨⟨i,_⟩,selx,ipx⟩ := parent_run ran
  obtain ⟨cx,invX⟩ := invariant_at inv split
  obtain ⟨front',y,back',i',hy,hy',splitY,ranY,_,my,sely,ipY,stepY,_,carryY⟩ :=
    block_after_on invX selx
      (agreement_incoming_on (PriorTransfers.prefix (b := x :: back) (split ▸ transfers)) invX) agreement_away (k := 5) (by rw [agreement_steps]; decide) (by rw [ipx]; decide +kernel)
      (A := []) (q := 0x402187) (B := [0x40218e,0x402197,0x4021a0,0x4021a9]) (by decide +kernel)
      (by decide) (fun t => t.regValue .r15) r15_keep (fun same => register_view same _)
  have leaY := lea_r15 my sely ipY stepY
  obtain ⟨_,r15⟩ := carryY (by unfold KernelTables; rw [leaY.1])
  have splitAll : h = front' ++ y :: (back' ++ x :: back) := by rw [split, splitY]; simp
  -- [rsp+0x100] := RAX at 0x4021c2, RAX from `lea rax,[rsp+0x80]`.
  obtain ⟨front2,x2,back2,split2,ran2,word2⟩ := agreement_word_on inv active pc incoming
    (A := agreementPCs.take 7) (q := 0x4021c2)
    (k := 8) rfl (by decide) 0x100 (fun t => t.regValue .rax)
    (by decide +kernel) (by decide)
    (fun {h' s' i' u' es'} m sel ip step => by
      have result := waxRow.step m sel ip step
      refine ⟨by unfold KernelTables; rw [result.2], ?_⟩
      have stored := result.1.writes
      change memLoad u'.external (s'.regValue .rsp + 0x100) 64 = s'.regValue .rax at stored
      rw [stack_at m sel (by rw [ip]; decide),
        show (0x4479d0 : BitVec 64) + 0x100 = BitVec.ofNat 64 (0x4479d0 + 0x100) by decide] at stored
      exact stored)
  obtain ⟨_,sel2,ip2⟩ := parent_run ran2
  obtain ⟨_,inv2⟩ := invariant_at inv split2
  obtain ⟨_,z,_,_,_,_,_,_,_,mz,selz,ipZ,stepZ,_,carryZ⟩ :=
    block_after_on inv2 sel2
      (agreement_incoming_on (PriorTransfers.prefix (b := x2 :: back2) (split2 ▸ transfers)) inv2) agreement_away (k := 7) (by rw [agreement_steps]; decide) (by rw [ip2]; decide +kernel)
      (A := agreementPCs.take 6) (q := 0x4021ba) (B := []) (by decide +kernel)
      (by decide) (fun t => t.regValue .rax) (fun _ _ _ site => by simp at site)
      (fun same => register_view same _)
  have leaZ := lea_rax mz selz ipZ stepZ
  obtain ⟨_,rax⟩ := carryZ (by unfold KernelTables; rw [leaZ.1])
  have raxValue : x2.before.regValue .rax = 0x447a50 := by
    rw [rax, leaZ.2, stack_at mz selz (by rw [ipZ]; exact site _ (.inr (.inr (.inr (.inr (.inl rfl))))))]
    decide
  -- The two immediate lengths.
  obtain ⟨_,_,_,_,_,word3⟩ := agreement_word_on inv active pc incoming
    (A := agreementPCs.take 8) (q := 0x4021ca)
    (k := 9) rfl (by decide) 0x160 (fun _ => 0x20)
    (by decide +kernel) (by decide)
    (fun {h' s' i' u' es'} m sel ip step => by
      have result := w160Row.step m sel ip step
      refine ⟨by unfold KernelTables; rw [result.2], ?_⟩
      have stored := result.1.writes
      change memLoad u'.external (s'.regValue .rsp + 0x160) 64 = (0x20 : BitVec 32).signExtend 64 at stored
      rw [stack_at m sel (by rw [ip]; decide),
        show (0x4479d0 : BitVec 64) + 0x160 = BitVec.ofNat 64 (0x4479d0 + 0x160) by decide,
        show (0x20 : BitVec 32).signExtend 64 = 0x20 by decide] at stored
      exact stored)
  obtain ⟨_,_,_,_,_,word4⟩ := agreement_word_on inv active pc incoming
    (A := agreementPCs.take 9) (q := 0x4021d6)
    (k := 10) rfl (by decide) 0x168 (fun _ => 0x41)
    (by decide +kernel) (by decide)
    (fun {h' s' i' u' es'} m sel ip step => by
      have result := w168Row.step m sel ip step
      refine ⟨by unfold KernelTables; rw [result.2], ?_⟩
      have stored := result.1.writes
      change memLoad u'.external (s'.regValue .rsp + 0x168) 64 = (0x41 : BitVec 32).signExtend 64 at stored
      rw [stack_at m sel (by rw [ip]; decide),
        show (0x4479d0 : BitVec 64) + 0x168 = BitVec.ofNat 64 (0x4479d0 + 0x168) by decide,
        show (0x41 : BitVec 32).signExtend 64 = 0x41 by decide] at stored
      exact stored)
  refine ⟨⟨front',y,back' ++ x :: back,splitAll,ranY,fun j hj => ?_⟩,
    fun j hj => ?_, fun j hj => word3 j hj, fun j hj => word4 j hj⟩
  · rw [show (0x447ac8 : Nat) = 0x4479d0 + 0xf8 by rfl, word j hj, r15, leaY.2]
  · rw [show (0x447ad0 : Nat) = 0x4479d0 + 0x100 by rfl, word2 j hj, raxValue]

end ProvableZdr.Gate.Proof.Receive
