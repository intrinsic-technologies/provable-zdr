import ProvableZdr.Gate.Proof.Sub.Kept.FdCensusCore
import ProvableZdr.Gate.Proof.Sub.Kept.FdCallsCore
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlotCore
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc

/-! # `BssFdSlotsStep` from the loose stores

`ForkHistoryDefs.BssFdSlotsStep`: every accepted step other than PID 1's selected instruction at
one of the sixteen descriptor writers and PID 1's `pipe2` reply keeps `ACTIVE` (`0x44e001`), the
pipe array (`[0x451080, 0x451098)`) and the model descriptor (`[0x5510dc, 0x5510e0)`). It is
`ChildSlot.childSlotStep_of` for these bytes:
* PID 1's own gate instruction: the write census (`fd_writes_ok`) away from `fdLoosePCs`, whose
  stores are the premise `FdLooseStores`;
* PID 1's step inside a crypto call: its stack lies below `ACTIVE`, its output misses the bytes
  (`fdCryptoApart_of`, from `cryptoOutputRegisters`);
* an edge on which PID 1 does not run: the kernel's copy-out for PID 1's saved call, unless it is
  the excluded `pipe2` reply, and for its blocked wait (`FdCalls`, from `OutputSpill`).

This file is below `Machine/Invariant.lean`: `bssFdSlotsStep_src_of` is the source-facts form
(`BssFdSlotsStepSrc`, `SourceFacts` in place of `MachineInv`, loose stores `FdLooseStoresS`);
`FdStep.lean` keeps `bssFdSlotsStep_of`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.Kept

/-- One loose store keeps the descriptor bytes. -/
def FdStoreKeeps (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected s →
    s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a

/-- The stores at `fdLoosePCs` keep the descriptor bytes. -/
def FdLooseStores : Prop := ∀ pc ∈ fdLoosePCs, FdStoreKeeps pc

theorem fd_bss {a : Nat} (addr : BssFdAddress a) : 0x408000 ≤ a ∧ a < 0x554728 := by
  rcases addr with rfl | ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> omega

theorem protected_fd {a} (q : BssFdAddress a) : ProtectedOutputByte a := by
  unfold BssFdAddress at q
  unfold ProtectedOutputByte
  omega

/-- `FdStoreKeeps` with the source facts in place of `Parts`. -/
def FdStoreKeepsS (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a

theorem FdStoreKeeps.src {pc : Nat} (k : FdStoreKeeps pc) : FdStoreKeepsS pc :=
  fun inv sf active at_ step => k inv (parts_of_src sf) (past_of_src sf) active at_ step

/-- The stores at `fdLoosePCs` keep the descriptor bytes (source-facts form). -/
def FdLooseStoresS : Prop := ∀ pc ∈ fdLoosePCs, FdStoreKeepsS pc

theorem FdLooseStores.src (loose : FdLooseStores) : FdLooseStoresS :=
  fun pc mem => FdStoreKeeps.src (loose pc mem)

/-- `SlotLoose.StoreKeeps` (`ACTIVE` and the child slot) with the source facts in place of
`Parts`. -/
def StoreKeepsS (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    ∀ a, Sub.MTruncate.ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a

/-- `ForkHistoryDefs.BssFdSlotsStep` with `SourceFacts` in place of `MachineInv`. -/
def BssFdSlotsStepSrc : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s d = .next u es →
    (∀ i, d = .run i → Control.selected s → s.RIP ∉ bssFdWriterPCs) →
    (∀ answers call, d = .reply answers → s.external.pendingSyscall? pid1 = some call →
      Engine.syscallNumber call.entry.context ≠ 293) →
    ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a

/-- `BssFdSlotsStep` from the source-facts loose stores and the output spill word. -/
theorem bssFdSlotsStep_src_of (loose : FdLooseStoresS) (spill : SlotCalls.OutputSpill) :
    BssFdSlotsStepSrc := by
  intro h s w d u es inv sf step notWriter not293 a addr
  have parts := parts_of_src sf
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := past_of_src sf
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    have nw := notWriter i rfl active
    rcases inv.endpoint.refined.machine.control active with gate | liveC
    · have reached := Census.gate_reached_of_gateInstruction gate
      by_cases isLoose : s.RIP.toNat ∈ fdLoosePCs
      · exact loose _ isLoose inv sf active rfl step a addr
      · refine own_bytes_of_ok (r := bssFdRow) inv parts past active reached
          (fun wk row => ?_) step a (bssFdRow_Q addr)
        have ok := List.all_eq_true.mp fd_writes_ok _ row
        simp only [fdStoreOK, Bool.or_eq_true, List.contains_iff_mem] at ok
        rcases ok with (wr | lp) | ok
        · exact absurd wr nw
        · exact absurd lp isLoose
        · exact ok
    · obtain ⟨pre, e, suffix, im, ret, split, call, _, bytesK, _⟩ :=
        crypto_step inv liveC active step
      have hget : h[pre.length]? = some e := by rw [split]; simp
      obtain ⟨_, invPre⟩ := inv.prefix pre.length e hget
      rw [split, List.take_left] at invPre
      have partsPre : Parts pre e.before := past split
      have selE : Control.selected e.before := by
        obtain ⟨_, _, ordE⟩ := call.run
        obtain ⟨refE, _, _⟩ := ordE
        exact ⟨refE.selected, by rw [TaskAt.lookup refE.toTaskAt]; exact refE.user⟩
      have below := List.all_eq_true.mp crypto_rsp_below _ call.call
      dsimp only at below
      split at below
      · rename_i lo hi range
        have rspE := (partsPre.frames.2.1.visible _ (Control.activeContext selE.1 selE.2)).1
          lo hi range
        have r2 : (e.before.regValue .rsp).toNat ≤ hi := rspE.2
        have stk := call.stack
        have hb : hi ≤ 0x44e001 := of_decide_eq_true below
        have bss := fd_bss addr
        have above : (e.after.regValue .rsp).toNat ≤ a := by
          rcases addr with rfl | ⟨lo', _⟩ | ⟨lo', _⟩ <;> omega
        exact bytesK a bss.1 bss.2 above (crypto_output_apart_at invPre
          (callOutputRegs_of_src invPre (src_prefix sf split)) call (protected_fd addr))
      · cases below
  · have notOwn : ∀ i, d = .run i → ¬ Control.selected s := fun i hd sel => own ⟨i, hd, sel⟩
    have ops : SlotCalls.Operands := ⟨SlotCalls.ioctlRbx_src, spill⟩
    have b := fd_bss addr
    exact (avoidRel_nonPid1Run parts.prefixData parts.noKvm parts.machine notOwn
      (fun answers call hd _ pend => FdCalls.pendingCall_fd ops inv sf call (not293 answers call hd pend))
      (fun _ task entry wait _ found phase => FdCalls.blocked_fd ops inv sf found phase)
      step).1.bytes parts.prefixData a ⟨b.1, by omega⟩ addr

end Sub.Kept
end ProvableZdr.Gate.Proof
