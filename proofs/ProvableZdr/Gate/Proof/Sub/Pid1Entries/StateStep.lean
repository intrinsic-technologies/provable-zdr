import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateCensus
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.StateScrub
import ProvableZdr.Gate.Proof.Sub.Kept.ChildSlot
import ProvableZdr.Gate.Proof.Sub.Kept.CallsCarrier
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P10

/-! # `StateStep` from the store groups, the crypto outputs and the copy-out bounds

Copy of `Sub.Kept.childSlotStep_of` (`Sub/Kept/ChildSlot.lean`) for the state byte
`0x5510e0`. An accepted step that is not PID 1's own instruction at a writer is one of three
kinds:
* PID 1's own gate instruction: the write census (`state_writes_ok`) bounds every store away from
  the byte, except at the loose PCs (`slotLoosePCs`, `stateExtraPCs`), whose stores the groups
  bound (`stateLoose_of`);
* PID 1's step inside a crypto call: the callee writes below the entry `%rsp`, below the byte, and
  its output misses the byte (premise `crypto`);
* an edge on which PID 1 does not run: the kernel's copy-out for PID 1's saved call or wait misses
  the byte (`CallsCarrier`, from the issue bounds `issue`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.State
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov
open Sub.Kept WriteCensus

/-! ## The loose stores -/

/-- The failure-lane clear writes the child slot `[0x451098, 0x4510a0)`, below the state byte. -/
theorem laneClear_keep (rbx : FailLaneRbx) : StateKeeps 0x4039a1 := by
  intro h s w i u es inv parts past sel ip step
  have rb := rbx inv parts past sel ip
  have g : (gpr64 s 3).toNat = 0x44e040 := by
    show (s.regValue .rbx).toNat = 0x44e040
    rw [rb]; rfl
  have d : (0x3058 : BitVec 64).toNat = 0x3058 := rfl
  refine keep_regDisp W4011a0P10.write4039a1 inv sel (BitVec.eq_of_toNat_eq ip) step ?_ ?_
  · rw [g, d]; omega
  · rw [g, d]; omega

set_option maxRecDepth 100000 in
theorem loose_groups : slotLoosePCs.all (fun pc => writerPCs.contains pc ||
    stateRbxPCs.contains pc || SlotLoose.wipeStorePCs.contains pc ||
    SlotLoops.mainLoopPCs.contains pc || SlotLoose.phaseLoopPCs.contains pc ||
    SlotLoose.libStorePCs.contains pc) = true := by
  decide +kernel

/-- Every loose store other than a writer keeps the state byte. -/
theorem stateLoose_of (apart : PhaseSaveApart)
    (phase : ∀ pc ∈ SlotLoose.phaseLoopPCs, StateKeeps pc)
    (lib : ∀ pc ∈ SlotLoose.libStorePCs, StateKeeps pc)
    (cleanup : StateKeeps 0x40042e) (rbx : FailLaneRbx) :
    ∀ pc, pc ∈ slotLoosePCs ∨ pc ∈ stateExtraPCs → pc ∉ writerPCs → StateKeeps pc := by
  intro pc mem nw
  rcases mem with mem | mem
  · have g := List.all_eq_true.mp loose_groups pc mem
    simp only [Bool.or_eq_true, List.contains_iff_mem] at g
    rcases g with ((((wr | r) | w) | m) | p) | l
    · exact (nw wr).elim
    · exact @stateRbx_keep pc r
    · exact @wipe_keep pc w
    · exact @Sub.Kept.SlotLoops.Pid1State.mainLoops_state apart pc m
    · exact @phase pc p
    · exact @lib pc l
  · simp only [stateExtraPCs, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    · exact @cleanup
    · exact @laneClear_keep rbx

/-! ## The step -/

/-- **StateStep** from the loose stores, the crypto outputs and the copy-out bounds. -/
theorem stateStep_of
    (loose : ∀ pc, pc ∈ slotLoosePCs ∨ pc ∈ stateExtraPCs → pc ∉ writerPCs → StateKeeps pc)
    (crypto : ∀ {h w im e ret}, Invariant installed h e.before w → Parts h e.before →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → CryptoCall im e ret →
      ∀ a, a = stateAddr → ¬ CryptoBridge.inRange (im.output e.after) a)
    (issue : CallsCarrier.IssueBounds (fun a => a = stateAddr)) : StateStep := by
  intro h s w d u es inv parts past step notWriter
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    have nw := notWriter i rfl active
    rcases inv.endpoint.refined.machine.control active with gate | liveC
    · have reached := Census.gate_reached_of_gateInstruction gate
      by_cases isLoose : s.RIP.toNat ∈ slotLoosePCs ∨ s.RIP.toNat ∈ stateExtraPCs
      · exact loose _ isLoose nw inv parts past active rfl step
      · refine own_bytes_of_ok (r := stateRow) inv parts past active reached
          (fun wk row => ?_) step stateAddr stateRow_Q
        have ok := List.all_eq_true.mp state_writes_ok _ row
        simp only [stateStoreOK, Bool.or_eq_true, List.contains_iff_mem] at ok
        rcases ok with ((wr | lp) | ex) | ok
        · exact absurd wr nw
        · exact absurd (.inl lp) isLoose
        · exact absurd (.inr ex) isLoose
        · exact ok
    · obtain ⟨pre, e, suffix, im, ret, split, call, _, bytesK, _⟩ :=
        crypto_step inv liveC active step
      have hget : h[pre.length]? = some e := by rw [split]; simp
      obtain ⟨_, invPre⟩ := inv.prefix pre.length e hget
      rw [split, List.take_left] at invPre
      have partsPre : Parts pre e.before := past split
      have pastPre : ∀ {p x t}, pre = p ++ x :: t → Parts p x.before := fun {p x t} sp =>
        past (pre := p) (x := x) (tail := t ++ e :: suffix) (by rw [split, sp]; simp)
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
        have above : (e.after.regValue .rsp).toNat ≤ stateAddr := by
          show _ ≤ 0x5510e0
          omega
        exact bytesK stateAddr (by decide) (by decide) above
          (crypto invPre partsPre pastPre call stateAddr rfl)
      · cases below
  · have notOwn : ∀ i, d = .run i → ¬ Control.selected s := fun i hd sel => own ⟨i, hd, sel⟩
    have src := inv.sourceFacts
    exact peer_step_bytes (Q := fun a => a = stateAddr)
      (fun _ q => by subst q; exact ⟨by decide, by decide⟩) inv parts step notOwn
      (fun call => CallsCarrier.pendingCall_q issue inv src call)
      (fun _ _ _ found phase => CallsCarrier.blocked_q issue inv src found phase)
      stateAddr rfl

end ProvableZdr.Gate.Proof.Pid1Entries.State
