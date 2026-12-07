import ProvableZdr.Gate.Contracts.Receive.LoadSite

/-! LOAD's second public-key CALL (0x402647, `p256_secret_key_public_key`, block 54 =
`callBlocks[7]`): the scalar descriptor `[rsp+0x20]` holds R15 as at the block's first
instruction, and the length `[rsp+0x160]` is 32. Registers: `p256_prefix
(site := .secondPublic)`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open X86Proofs.Lift CallSetup CryptoBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def publicPCs : List (BitVec 64) := [0x402528,0x402530,0x40253c,0x402548,0x402554,0x402560,0x40256c,0x402578,0x402584,0x402590,0x402595,0x4025a1,0x4025a9,0x4025b5,0x4025c1,0x4025cd,0x4025d9,0x4025e5,0x4025f1,0x4025fd,0x402609,0x402615,0x40261d,0x402622,0x40262a,0x402632,0x402637,0x40263d,0x402640]
private def publicNats : List Nat := [0x402528,0x402530,0x40253c,0x402548,0x402554,0x402560,0x40256c,0x402578,0x402584,0x402590,0x402595,0x4025a1,0x4025a9,0x4025b5,0x4025c1,0x4025cd,0x4025d9,0x4025e5,0x4025f1,0x4025fd,0x402609,0x402615,0x40261d,0x402622,0x40262a,0x402632,0x402637,0x40263d,0x402640]
private theorem public_pc_nats : publicPCs.map BitVec.toNat = publicNats := by decide +kernel

private theorem public_index : 7 < callBlocks.length := by decide +kernel
noncomputable def publicPath : InstructionPath := (callBlocks[7]'public_index).path

theorem public_incoming_on {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w) :
    ¬ ExceptionalIncoming h publicPath :=
  PriorTransfers.noExceptional transfers inv (crypto_caller_protected (List.getElem_mem public_index))
    (crypto_caller_single (List.getElem_mem public_index))

private noncomputable def publicStores : List DispatcherStore :=
  [   phase_store 0x402528, 0x138, 1, 54, 700, Img.Fn.f_4011a0.b54,
   phase_store 0x402530, 0x130, 8, 54, 701, Img.Fn.f_4011a0.b54,
   phase_store 0x40253c, 0x128, 8, 54, 702, Img.Fn.f_4011a0.b54,
   phase_store 0x402548, 0x120, 8, 54, 703, Img.Fn.f_4011a0.b54,
   phase_store 0x402554, 0x118, 8, 54, 704, Img.Fn.f_4011a0.b54,
   phase_store 0x402560, 0x110, 8, 54, 705, Img.Fn.f_4011a0.b54,
   phase_store 0x40256c, 0x108, 8, 54, 706, Img.Fn.f_4011a0.b54,
   phase_store 0x402578, 0x100, 8, 54, 707, Img.Fn.f_4011a0.b54,
   phase_store 0x402584, 0xf8, 8, 54, 708, Img.Fn.f_4011a0.b54,
   phase_store 0x402590, 0x20, 8, 54, 709, Img.Fn.f_4011a0.b54,
   phase_store 0x402595, 0x160, 8, 54, 710, Img.Fn.f_4011a0.b54,
   phase_store 0x4025a1, 0x228, 1, 54, 711, Img.Fn.f_4011a0.b54,
   phase_store 0x4025a9, 0x220, 8, 54, 712, Img.Fn.f_4011a0.b54,
   phase_store 0x4025b5, 0x218, 8, 54, 713, Img.Fn.f_4011a0.b54,
   phase_store 0x4025c1, 0x210, 8, 54, 714, Img.Fn.f_4011a0.b54,
   phase_store 0x4025cd, 0x208, 8, 54, 715, Img.Fn.f_4011a0.b54,
   phase_store 0x4025d9, 0x200, 8, 54, 716, Img.Fn.f_4011a0.b54,
   phase_store 0x4025e5, 0x1f8, 8, 54, 717, Img.Fn.f_4011a0.b54,
   phase_store 0x4025f1, 0x1f0, 8, 54, 718, Img.Fn.f_4011a0.b54,
   phase_store 0x4025fd, 0x1e8, 8, 54, 719, Img.Fn.f_4011a0.b54,
   phase_store 0x402609, 0x1e0, 8, 54, 720, Img.Fn.f_4011a0.b54,
   phase_store 0x402615, 0x0, 8, 54, 721, Img.Fn.f_4011a0.b54]

private def publicSpecs : List (Nat × Nat × Nat) := [(0x402528,0x138,1),(0x402530,0x130,8),(0x40253c,0x128,8),(0x402548,0x120,8),(0x402554,0x118,8),(0x402560,0x110,8),(0x40256c,0x108,8),(0x402578,0x100,8),(0x402584,0xf8,8),(0x402590,0x20,8),(0x402595,0x160,8),(0x4025a1,0x228,1),(0x4025a9,0x220,8),(0x4025b5,0x218,8),(0x4025c1,0x210,8),(0x4025cd,0x208,8),(0x4025d9,0x200,8),(0x4025e5,0x1f8,8),(0x4025f1,0x1f0,8),(0x4025fd,0x1e8,8),(0x402609,0x1e0,8),(0x402615,0x0,8)]

private theorem public_specs :
    publicStores.map (fun row => (row.pc, row.offset, row.width)) = publicSpecs := by decide +kernel

private theorem public_stores_listed : ∀ row ∈ publicStores,
    row.pc ∈ dispatcherLocalStores.map DispatcherStore.pc := by decide +kernel

/-- The seven measured argument moves (the `p256RegisterMoves` rows for the second public site). -/
def publicMoves : List RegisterMove := p256RegisterMoves.drop 24

private theorem public_moves_listed : ∀ row ∈ publicMoves, row ∈ abiRegisterMoves :=
  fun _ mem => List.mem_append_left _ (List.mem_of_mem_drop mem)

private def publicStorePCs : List Nat := [0x402528,0x402530,0x40253c,0x402548,0x402554,0x402560,0x40256c,0x402578,0x402584,0x402590,0x402595,0x4025a1,0x4025a9,0x4025b5,0x4025c1,0x4025cd,0x4025d9,0x4025e5,0x4025f1,0x4025fd,0x402609,0x402615]
private def publicMovePCs : List Nat := [0x40261d,0x402622,0x40262a,0x402632,0x402637,0x40263d,0x402640]

private theorem public_store_pcs : publicStores.map DispatcherStore.pc = publicStorePCs := by
  decide +kernel
private theorem public_move_pcs : publicMoves.map RegisterMove.pc = publicMovePCs := by
  decide +kernel
private theorem public_cover_nat : ∀ n ∈ publicNats, n ∈ publicStorePCs ∨ n ∈ publicMovePCs := by
  decide +kernel

private theorem public_keeps {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (site : s.RIP ∈ publicPCs) {lo len : Nat}
    (apart : ∀ spec ∈ publicSpecs, spec.1 = s.RIP.toNat → spec.2.1 + spec.2.2 ≤ lo ∨ lo + len ≤ spec.2.1) :
    KernelTables s u ∧ ∀ j < len,
      Control.gateByte u (0x4479d0 + lo + j) = Control.gateByte s (0x4479d0 + lo + j) := by
  have natSite := List.mem_map_of_mem (f := BitVec.toNat) site
  rw [public_pc_nats] at natSite
  rcases public_cover_nat _ natSite with store | move
  · rw [←public_store_pcs] at store
    obtain ⟨row,member,eq⟩ := List.mem_map.mp store
    have spec : (row.pc, row.offset, row.width) ∈ publicSpecs := by
      rw [←public_specs]; exact List.mem_map_of_mem (f := fun row => (row.pc, row.offset, row.width)) member
    exact store_keeps_window m active row eq.symm (public_stores_listed row member) (apart _ spec eq) run
  · rw [←public_move_pcs] at move
    obtain ⟨row,member,eq⟩ := List.mem_map.mp move
    have ext := (move_keeps m active row (public_moves_listed row member) eq.symm run).2.1
    exact ⟨by unfold KernelTables; rw [ext], fun _ _ => by simp only [Control.gateByte,ext]⟩

noncomputable def publicSite : CallSite where
  path := publicPath
  pcs := publicPCs
  nats := publicNats
  pcNats := public_pc_nats
  steps := by decide +kernel
  measured := by decide +kernel
  call := 0x402647
  last := by decide +kernel
  away := by decide +kernel
  specs := publicSpecs
  keeps := by
    intro h s i u es m active run site lo len apart
    exact public_keeps m active run site apart

/-- The nine stores before the R15 store. -/
private noncomputable def r15Keepers : List GateEffectSite := [
    phase_effect 0x402528, [0xC6, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x00], 8, 54, 700, Img.Fn.f_4011a0.b54, 0,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x402528 (.sib 4 none 0 (.d32 0x138)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x402528 (.sib 4 none 0 (.d32 0x138)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x402530, [0x48, 0xC7, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 54, 701, Img.Fn.f_4011a0.b54, 1,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x402530 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x130)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x402530 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x130)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x40253c, [0x48, 0xC7, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 54, 702, Img.Fn.f_4011a0.b54, 2,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x40253c 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x128)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x40253c 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x128)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x402548, [0x48, 0xC7, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 54, 703, Img.Fn.f_4011a0.b54, 3,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x402548 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x120)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x402548 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x120)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x402554, [0x48, 0xC7, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 54, 704, Img.Fn.f_4011a0.b54, 4,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x402554 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x118)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x402554 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x118)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x402560, [0x48, 0xC7, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 54, 705, Img.Fn.f_4011a0.b54, 5,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x402560 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x110)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x402560 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x110)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x40256c, [0x48, 0xC7, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 54, 706, Img.Fn.f_4011a0.b54, 6,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x40256c 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x108)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x40256c 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x108)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x402578, [0x48, 0xC7, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 54, 707, Img.Fn.f_4011a0.b54, 7,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x402578 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x100)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x402578 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x100)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    phase_effect 0x402584, [0x48, 0xC7, 0x84, 0x24, 0xF8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 12, 54, 708, Img.Fn.f_4011a0.b54, 8,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x402584 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0xf8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x402584 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0xf8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))]

private theorem r15_keepers_pcs :
    r15Keepers.map GateEffectSite.pc = [0x402528,0x402530,0x40253c,0x402548,0x402554,0x402560,0x40256c,0x402578,0x402584] := by
  decide +kernel

private theorem r15_keepers_regs : ∀ row ∈ r15Keepers, ∀ (t : KernelState) (n : BitVec 5),
    Component.reg n ∉ (row.effect t).components := by
  intro row mem t n
  simp only [r15Keepers, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [GateEffectSite.ofModels, movM64Imm32Effect, movM8Imm8Effect]

private theorem r15_keep {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (site : s.RIP ∈ [0x402528,0x402530,0x40253c,0x402548,0x402554,0x402560,0x40256c,0x402578,0x402584]) :
    KernelTables s u ∧ u.regValue .r15 = s.regValue .r15 := by
  rw [←r15_keepers_pcs] at site
  obtain ⟨row,member,eq⟩ := List.mem_map.mp site
  obtain ⟨tables,regs⟩ := store_keeps_registers row m active eq.symm run (r15_keepers_regs row member)
  exact ⟨tables, regs .r15⟩

private noncomputable def w20Row : GateEffectSite :=
    phase_effect 0x402590, [0x4C, 0x89, 0x7C, 0x24, 0x20], 5, 54, 709, Img.Fn.f_4011a0.b54, 9,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x402590 0x4c (by decide +kernel) 7 (.sib 4 none 0 (.d8 0x20)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x402590 0x4c (by decide +kernel) 7 (.sib 4 none 0 (.d8 0x20)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

private noncomputable def w160Row : GateEffectSite :=
    phase_effect 0x402595, [0x48, 0xC7, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00], 12, 54, 710, Img.Fn.f_4011a0.b54, 10,
      (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x402595 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x160)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x20)) tsc pf)),
      (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x402595 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x160)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x20)) tsc pf))

private theorem stack_here {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (m.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl pc))


theorem public_descriptors_on {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x402647) :
    (∃ front y back, h = front ++ y :: back ∧ parentInstruction y = some 0x402528 ∧
      ∀ j < 8, Control.gateByte s (0x4479f0 + j) = some (storedByte (y.before.regValue .r15) j)) ∧
    (∀ j < 8, Control.gateByte s (0x447b30 + j) = some (storedByte (0x20 : BitVec 64) j)) := by
  have incoming : ¬ ExceptionalIncoming h publicSite.path := public_incoming_on transfers inv
  obtain ⟨front,x,back,split,ran,word⟩ := publicSite.word_on inv active pc incoming
    (A := publicPCs.take 9) (q := 0x402590) (k := 10) rfl (by decide) 0x20 (fun t => t.regValue .r15)
    (by decide +kernel) (by decide)
    (fun {h' s' i' u' es'} m sel ip step => by
      have result := w20Row.step m sel ip step
      refine ⟨by unfold KernelTables; rw [result.2], ?_⟩
      have stored := result.1.writes
      change memLoad u'.external (s'.regValue .rsp + 0x20) 64 = s'.regValue .r15 at stored
      rw [stack_here m sel (by rw [ip]; decide),
        show (0x4479d0 : BitVec 64) + 0x20 = BitVec.ofNat 64 (0x4479d0 + 0x20) by decide] at stored
      exact stored)
  obtain ⟨⟨_,_⟩,selx,ipx⟩ := parent_run ran
  obtain ⟨cx,atX⟩ := inv.prefix front.length x (by simp [split])
  have invX : Invariant installed front x.before cx := by rw [split] at atX; simpa using atX
  obtain ⟨front',y,back',splitY,ranY,r15⟩ := publicSite.register_on invX selx
    (public_incoming_on (PriorTransfers.prefix (b := x :: back) (split ▸ transfers)) invX) (k := 9) (by decide)
    (by rw [ipx]; decide +kernel) (A := []) (q := 0x402528)
    (B := [0x402530,0x40253c,0x402548,0x402554,0x402560,0x40256c,0x402578,0x402584]) (by decide +kernel)
    (by decide) .r15 (fun m sel run site => r15_keep m sel run (List.mem_cons_of_mem _ site))
    (fun m sel ip step => r15_keep m sel step (by rw [ip]; exact List.mem_cons_self))
  obtain ⟨_,_,_,_,_,word2⟩ := publicSite.word_on inv active pc incoming
    (A := publicPCs.take 10) (q := 0x402595) (k := 11) rfl (by decide) 0x160 (fun _ => 0x20)
    (by decide +kernel) (by decide)
    (fun {h' s' i' u' es'} m sel ip step => by
      have result := w160Row.step m sel ip step
      refine ⟨by unfold KernelTables; rw [result.2], ?_⟩
      have stored := result.1.writes
      change memLoad u'.external (s'.regValue .rsp + 0x160) 64 = (0x20 : BitVec 32).signExtend 64 at stored
      rw [stack_here m sel (by rw [ip]; decide),
        show (0x4479d0 : BitVec 64) + 0x160 = BitVec.ofNat 64 (0x4479d0 + 0x160) by decide,
        show (0x20 : BitVec 32).signExtend 64 = 0x20 by decide] at stored
      exact stored)
  refine ⟨⟨front',y,back' ++ x :: back,by rw [split,splitY]; simp,ranY,fun j hj => ?_⟩,
    fun j hj => word2 j hj⟩
  rw [show (0x4479f0 : Nat) = 0x4479d0 + 0x20 by rfl, word j hj, r15]

end ProvableZdr.Gate.Proof.Receive
