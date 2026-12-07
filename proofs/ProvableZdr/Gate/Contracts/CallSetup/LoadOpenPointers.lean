import ProvableZdr.Gate.Contracts.CallSetup.OpenAssigned
import ProvableZdr.Gate.Contracts.CallSetup.StackAddress
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part18

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess CryptoBridge Crypto
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def keyLEA : AssignmentRule :=
  gate_assignment 0x404cf8, 8, .rdi, .stack 0xa0,
    (lea_r64_effect_step _ 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xa0)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xa0)) (by decide) (by decide) (by decide))

private def nonceLEA : AssignmentRule :=
  gate_assignment 0x404d00, 8, .rsi, .stack 0xb0,
    (lea_r64_effect_step _ 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0xb0)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0xb0)) (by decide) (by decide) (by decide))

private noncomputable def packetRows : List GateEffectSite := [
  phase_effect 0x404d08, [0x48,0x8b,0x48,0x18], 4, 270, 2343, Img.Fn.f_4011a0.b270, 31,
    (fun t pf => StepEffectAt.of_models (fun _ => mov_r64_m64_effect_step_data 0x404d08 0x48 (by decide) 1 (.base 0 (.d8 0x18)) (by decide) (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => mov_r64_m64_effect_exact_data 0x404d08 0x48 (by decide) 1 (.base 0 (.d8 0x18)) (by decide) (by decide) (by decide)) t pf),
  phase_effect 0x404d14, [0x48,0x8b,0x48,0x10], 4, 270, 2345, Img.Fn.f_4011a0.b270, 34,
    (fun t pf => StepEffectAt.of_models (fun _ => mov_r64_m64_effect_step_data 0x404d14 0x48 (by decide) 1 (.base 0 (.d8 0x10)) (by decide) (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => mov_r64_m64_effect_exact_data 0x404d14 0x48 (by decide) 1 (.base 0 (.d8 0x10)) (by decide) (by decide) (by decide)) t pf),
  phase_effect 0x404d20, [0x48,0x8b,0x8], 3, 270, 2347, Img.Fn.f_4011a0.b270, 37,
    (fun t pf => StepEffectAt.of_models (fun _ => mov_r64_m64_effect_step_data 0x404d20 0x48 (by decide) 1 (.base 0 .none) (by decide) (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => mov_r64_m64_effect_exact_data 0x404d20 0x48 (by decide) 1 (.base 0 .none) (by decide) (by decide) (by decide)) t pf),
  phase_effect 0x404d23, [0x48,0x8b,0x40,0x8], 4, 270, 2348, Img.Fn.f_4011a0.b270, 39,
    (fun t pf => StepEffectAt.of_models (fun _ => mov_r64_m64_effect_step_data 0x404d23 0x48 (by decide) 0 (.base 0 (.d8 0x08)) (by decide) (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => mov_r64_m64_effect_exact_data 0x404d23 0x48 (by decide) 0 (.base 0 (.d8 0x08)) (by decide) (by decide) (by decide)) t pf),
  storeEffects18[7]'(by decide), storeEffects18[8]'(by decide), storeEffects18[9]'(by decide), storeEffects18[10]'(by decide)]

private theorem packet_keeps (row : GateEffectSite) (mem : row ∈ packetRows) (t : KernelState) :
    Component.reg 7 ∉ (row.effect t).components ∧ Component.reg 6 ∉ (row.effect t).components := by
  simp only [packetRows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | change (¬ Component.reg 7 ∈ [Component.reg 1,.rip]) ∧ (¬ Component.reg 6 ∈ [Component.reg 1,.rip]); decide
    | change (¬ Component.reg 7 ∈ [Component.reg 0,.rip]) ∧ (¬ Component.reg 6 ∈ [Component.reg 0,.rip]); decide
    | change (¬ Component.reg 7 ∈ [Component.mem _ _,.rip]) ∧ (¬ Component.reg 6 ∈ [Component.mem _ _,.rip]); simp


private noncomputable def loadBlock := callBlocks[16]'(by decide +kernel)
private def pointers (s : KernelState) := s.regValue .rdi = 0x447a70 ∧ s.regValue .rsi = 0x447a80

theorem load_open_pointers_on {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x404d4c) : reg s .rdi = 0x447a70 ∧ reg s .rsi = 0x447a80 := by
  let b := loadBlock
  let start := b.steps-13
  have mem : b ∈ callBlocks := List.getElem_mem ..
  have rows : ∀ j : Fin b.steps, start < j.val →
      (b.pc j.val).toNat ∈ packetRows.map (fun r => r.pc.toNat) ++ loadOpenRows.map AssignmentRule.pc := by decide +kernel
  have later : ∀ r ∈ loadOpenRows, r.dest ≠ .rdi ∧ r.dest ≠ .rsi := by decide +kernel
  have call := field_of_block_steps_when mem PriorTransfers (fun q => q.prefix) (fun q _ => q) start (fun _ => pointers)
    (by decide +kernel)
    (fun view pair => ⟨(Receive.register_view view _).trans pair.1,(Receive.register_view view _).trans pair.2⟩)
    (fun j le {h t w i u es} q prior active ip prev step => by
      have m := prior.endpoint.refined.machine
      by_cases first : j.val = start
      · have pos : t.RIP = 0x404d00 := ip.trans (first ▸ (by decide +kernel : b.pc start = 0x404d00))
        have key := stack_address_after_on mem (b.steps-14) (by decide +kernel) keyLEA 0xa0
          (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) q prior active
          (pos.trans (by decide +kernel))
        have stack : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
          (m.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl
            (by change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [pos]; decide)))
        obtain ⟨ext,assigned⟩ := nonceLEA.run m active (congrArg BitVec.toNat pos) step
        refine ⟨by unfold KernelTables; rw [ext],(assigned .rdi).trans key,?_⟩
        have nonce := assigned .rsi
        change u.regValue .rsi = t.regValue .rsp + 0xb0 at nonce
        rw [stack] at nonce
        exact nonce
      · have lt : start < j.val := by omega
        have pair := prev lt
        rcases List.mem_append.mp (rows j lt) with data | args
        · obtain ⟨row,listed,eq⟩ := List.mem_map.mp data
          obtain ⟨hold,kernel⟩ := row.step m active (ip.trans (BitVec.toNat_inj.mp eq.symm)) step
          have clear := packet_keeps _ listed (attemptState t i.bits)
          exact ⟨by unfold KernelTables; rw [kernel],(show u.regValue .rdi = t.regValue .rdi from hold.agrees.agree (.reg 7) clear.1 rfl).trans pair.1,
            (show u.regValue .rsi = t.regValue .rsi from hold.agrees.agree (.reg 6) clear.2 rfl).trans pair.2⟩
        · obtain ⟨row,listed,eq⟩ := List.mem_map.mp args
          obtain ⟨ext,regs⟩ := row.run m active ((congrArg BitVec.toNat ip).trans eq.symm) step
          obtain ⟨di,si⟩ := later row listed
          exact ⟨by unfold KernelTables; rw [ext],(show u.regValue .rdi = t.regValue .rdi by simpa [Ne.symm di] using regs .rdi).trans pair.1,
            (show u.regValue .rsi = t.regValue .rsi by simpa [Ne.symm si] using regs .rsi).trans pair.2⟩)
    transfers inv (k := b.steps) (by decide +kernel) (Nat.le_refl _) ⟨_,Control.activeContext sel.1 sel.2,pc.trans (by decide +kernel)⟩
  exact ⟨congrArg BitVec.toNat call.2.1,congrArg BitVec.toNat call.2.2⟩

theorem load_open_pointers (coverage : GateTransferCoverage) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x404d4c) : reg s .rdi = 0x447a70 ∧ reg s .rsi = 0x447a80 :=
  load_open_pointers_on (coverage.prior inv) inv sel pc

theorem open_callers_of_packets (coverage : GateTransferCoverage) (weights : WeightsBlockSource) (record : RecordStart)
    (forward : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat ∈ openOp.sites →
      s.RFLAGS.DF = 0) : GcmOpenCallers :=
  open_callers_of_sources coverage weights record (load_open_pointers coverage) forward

end ProvableZdr.Gate.Proof.CallSetup
