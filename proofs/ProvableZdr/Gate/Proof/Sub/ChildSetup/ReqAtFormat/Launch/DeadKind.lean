import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Proof.Sub.Kept.Row

/-! # The record's kind at the REQ/END entry, below the history induction

At the REQ/END entry `0x400e89` with no child outstanding, `%r12d` is 2 (REQ) or 6 (END): PID 1
reaches the entry only by falling through the check `0x400e7a .. 0x400e83`
(`mov %r12d,%eax; or $4,%eax; cmp $6,%eax; jne`).

`Receive.r12_at_request_solo` (`Contracts/Receive/ReqEndPrelude.lean`) proves this from the global
`GateTransferCoverage`, which is a projection of the history induction. Here the same argument
runs on one history:

* `transfers_of_past`: the transfer classification of every executed edge of a history
  (`PriorTransfers h`) from the engine's parts at each edge's source, by
  `Census.transfers_step_local` along the history.
* `kindOfTransfers`: a copy of `Receive.r12_at_request_solo` with `PriorTransfers h` in place of the
  global coverage (the walk back over the check is `visible_history_of_prior`).
* `kindAtRequest`: the two together, in the form a `Sub.Kept.Never` proof can use: it takes the
  invariant and `Parts` at the source of every earlier edge. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge
open Receive

set_option quotPrecheck false
local notation "VisibleHistory" =>
  privconst% ProvableZdr.Gate.Census.SwitchBounds ProvableZdr.Gate.Proof.Census.visible_history_of_prior
local notation "PathSplit" => privconst% ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
  ProvableZdr.Gate.Proof.Receive.reqEnd_dispatcher_path_split
local notation "PathHead" => privconst% ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
  ProvableZdr.Gate.Proof.Receive.reqEnd_dispatcher_path_head
local notation "SoloIdleKeeps" => privconst% ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
  ProvableZdr.Gate.Proof.Receive.solo_idle_keeps
local notation "FallThrough" => privconst% ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
  ProvableZdr.Gate.Proof.Receive.step_400e83_fallthrough
local notation "KeepMovR32" => privconst% ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
  ProvableZdr.Gate.Proof.Receive.reg_not_in_movR32R32
local notation "KeepOrR32" => privconst% ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
  ProvableZdr.Gate.Proof.Receive.reg_not_in_orR32Imm8
local notation "KeepCmpR32" => privconst% ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
  ProvableZdr.Gate.Proof.Receive.reg_not_in_cmpR32Imm8

/-! ### The transfer classification of one history -/

/-- Every executed edge of a history is classified, given the engine's parts at each edge's
source. -/
theorem transfers_of_past : ∀ (n : Nat) {h : List Edge} {s : KernelState} {w : Cursor},
    h.length = n → Invariant installed h s w →
    (∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before) → PriorTransfers h
  | 0, h, _, _, len, _, _ => by
    obtain rfl : h = [] := List.eq_nil_of_length_eq_zero len
    exact Coverage.transfers_boot
  | n + 1, h, s, w, len, inv, past => by
    rcases List.eq_nil_or_concat h with rfl | ⟨g, e, rfl⟩
    · cases len
    · rw [List.concat_eq_append] at len inv
      obtain ⟨b, d, a, es⟩ := e
      have split : g.concat ⟨b, d, a, es⟩ = g ++ (⟨b, d, a, es⟩ : Edge) :: [] :=
        List.concat_eq_append
      obtain ⟨v, invG⟩ := inv_step_source inv rfl
      have pastG : ∀ {pre x tail}, g = pre ++ x :: tail → Sub.Kept.Parts pre x.before :=
        fun {pre x tail} eq => past (tail := tail ++ [⟨b, d, a, es⟩]) (by rw [split, eq]; simp)
      have prior : PriorTransfers g := transfers_of_past n (by simpa using len) invG pastG
      have mi : MachineInv b := (past (tail := []) split).machine
      have machine : ∀ x ∈ g, MachineInv x.before := by
        intro x mem
        obtain ⟨front, back, rfl⟩ := List.append_of_mem mem
        exact (pastG rfl).machine
      have step : Engine.step P b d = .next a es := (last_segment (e := ⟨b, d, a, es⟩) inv.reached).1
      rw [List.concat_eq_append]
      exact Census.transfers_step_local Coverage.retTransfer_of_machineStack
        Receive.pid1VisibleKept_closed invG mi machine prior step

/-! ### The check before the entry -/

/-- The check `0x400e7a .. 0x400e83` and the entry `0x400e89`. -/
def checkPath : InstructionPath :=
  ⟨fun i => (#[0x400e7a, 0x400e7d, 0x400e80, 0x400e83, 0x400e89] : Array (BitVec 64))[i]?.getD 0, 4⟩

set_option maxRecDepth 16384 in
theorem checkPath_clear : ProtectedInterior checkPath := by
  unfold ProtectedInterior; decide +kernel

theorem checkPath_single :
    ∀ j : Fin checkPath.steps, (checkPath.pc (j.val + 1)).toNat ∉ ReleasePC.repeatString := by
  decide +kernel

/-- Copy of `Receive.r12_at_request_solo`, with the transfer classification of this history in
place of the global `GateTransferCoverage`. -/
theorem kindOfTransfers {h s w} (past : PriorTransfers h)
    (inv : Invariant installed h s w) (active : Control.selected s) (atPC : s.RIP = 0x400e89)
    (noChild : outstandingChild h = none) :
    (s.regValue .r12).setWidth 32 = 2 ∨ (s.regValue .r12).setWidth 32 = 6 := by
  have away : ∀ j < checkPath.steps, checkPath.pc (j + 1) ≠ 0x400000 :=
    fun j hj => (by decide +kernel : ∀ k : Fin checkPath.steps, checkPath.pc (k.val + 1) ≠ 0x400000) ⟨j, hj⟩
  have pos : parentAt s (checkPath.pc 4) :=
    ⟨_, Control.activeContext active.1 active.2, atPC⟩
  obtain ⟨pre, suffix, hEq, seq, vis⟩ :=
    VisibleHistory past inv checkPath_clear checkPath_single away pos
  have noChildPre : outstandingChild pre = none := by
    have eq := outstanding_visible_suffix (pre := pre) vis
    rw [← hEq] at eq
    exact eq.symm.trans noChild
  change suffix.filterMap parentInstruction = [0x400e7a, 0x400e7d, 0x400e80, 0x400e83] at seq
  obtain ⟨i0, e0, r0, rfl, q0, run0, seq0⟩ := List.filterMap_eq_cons_iff.mp seq
  obtain ⟨i1, e1, r1, rfl, q1, run1, seq1⟩ := List.filterMap_eq_cons_iff.mp seq0
  obtain ⟨i2, e2, r2, rfl, q2, run2, seq2⟩ := List.filterMap_eq_cons_iff.mp seq1
  obtain ⟨i3, e3, i4, rfl, q3, run3, seq3⟩ := List.filterMap_eq_cons_iff.mp seq2
  have q4 : ∀ e ∈ i4, parentInstruction e = none := List.filterMap_eq_nil_iff.mp seq3
  have split0 : h = (pre ++ i0) ++ e0 :: (i1 ++ e1 :: (i2 ++ e2 :: (i3 ++ e3 :: i4))) := by
    rw [hEq]; simp
  have split1 : h = (pre ++ i0 ++ e0 :: i1) ++ e1 :: (i2 ++ e2 :: (i3 ++ e3 :: i4)) := by
    rw [hEq]; simp
  have split2 : h = (pre ++ i0 ++ e0 :: i1 ++ e1 :: i2) ++ e2 :: (i3 ++ e3 :: i4) := by
    rw [hEq]; simp
  have split3 : h = (pre ++ i0 ++ e0 :: i1 ++ e1 :: i2 ++ e2 :: i3) ++ e3 :: i4 := by
    rw [hEq]; simp
  have noC0 : outstandingChild (pre ++ i0) = none :=
    (outstanding_visible_suffix (fun e mem => vis e (by simp only [List.mem_append, List.mem_cons]; exact .inl mem))).trans noChildPre
  have noC1 : outstandingChild (pre ++ (i0 ++ e0 :: i1)) = none :=
    (outstanding_visible_suffix (fun e mem => vis e (by
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      rcases mem with h | rfl | h
      · exact .inl h
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl h))))).trans noChildPre
  have noC2 : outstandingChild (pre ++ (i0 ++ e0 :: (i1 ++ e1 :: i2))) = none :=
    (outstanding_visible_suffix (fun e mem => vis e (by
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      rcases mem with h | rfl | h | rfl | h
      · exact .inl h
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl h))))))).trans noChildPre
  have noC3 : outstandingChild (pre ++ (i0 ++ e0 :: (i1 ++ e1 :: (i2 ++ e2 :: i3)))) = none :=
    (outstanding_visible_suffix (fun e mem => vis e (by
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      rcases mem with h | rfl | h | rfl | h | rfl | h
      · exact .inl h
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))).trans noChildPre
  obtain ⟨j0, dec0, sel0, ip0⟩ := parentInstruction_source run0
  obtain ⟨_, inv0⟩ := inv_step_source inv split0
  obtain ⟨st0, path0⟩ := last_segment (e := e0) (split0 ▸ inv.reached)
  obtain ⟨holds0, _⟩ := ReqEndRows.row400e7a.step inv0.endpoint.refined.machine sel0 ip0 (dec0 ▸ st0)
  have solo0' := (solo_of_selected inv0 sel0 noC0).of_tables (CryptoBridge.kernelTables_of_effect holds0)
  have r12_0 : e0.after.regValue .r12 = e0.before.regValue .r12 :=
    holds0.agrees.agree (.reg 12) (KeepMovR32 (by decide)) rfl
  have ax_0 : (e0.after.regValue .rax).setWidth 32 = (e0.before.regValue .r12).setWidth 32 := by
    have w := holds0.writes
    change e0.after.regValue .rax = ((e0.before.regValue .r12).setWidth 32).setWidth 64 at w
    rw [w]; exact (BitVec.setWidth_setWidth_of_le _ (by decide)).trans (BitVec.setWidth_eq _)
  obtain ⟨mid1, seg1, rest1⟩ := PathSplit (xs := i1) path0
  have eqMid1 : e1.before = mid1 := PathHead rest1
  have cap1 := (SoloIdleKeeps seg1 solo0' q1).1
  rw [← eqMid1] at cap1
  obtain ⟨j1, dec1, sel1, ip1⟩ := parentInstruction_source run1
  obtain ⟨_, inv1⟩ := inv_step_source inv split1
  obtain ⟨st1, path1⟩ := last_segment (e := e1) (split1 ▸ inv.reached)
  obtain ⟨holds1, _⟩ := ReqEndRows.row400e7d.step inv1.endpoint.refined.machine sel1 ip1 (dec1 ▸ st1)
  have solo1' := (solo_of_selected inv1 sel1 (by simpa [List.append_assoc] using noC1)).of_tables
    (CryptoBridge.kernelTables_of_effect holds1)
  have r12_1 : e1.after.regValue .r12 = e1.before.regValue .r12 :=
    holds1.agrees.agree (.reg 12) (KeepOrR32 (by decide)) rfl
  have ax_1 : (e1.after.regValue .rax).setWidth 32 = ((e1.before.regValue .rax).setWidth 32) ||| 4 := by
    have w := holds1.writes
    change e1.after.regValue .rax = (((e1.before.regValue .rax).setWidth 32) ||| (4 : BitVec 32)).setWidth 64 at w
    rw [w]; exact (BitVec.setWidth_setWidth_of_le _ (by decide)).trans (BitVec.setWidth_eq _)
  obtain ⟨mid2, seg2, rest2⟩ := PathSplit (xs := i2) path1
  have eqMid2 : e2.before = mid2 := PathHead rest2
  have cap2 := (SoloIdleKeeps seg2 solo1' q2).1
  rw [← eqMid2] at cap2
  obtain ⟨j2, dec2, sel2, ip2⟩ := parentInstruction_source run2
  obtain ⟨_, inv2⟩ := inv_step_source inv split2
  obtain ⟨st2, path2⟩ := last_segment (e := e2) (split2 ▸ inv.reached)
  obtain ⟨holds2, _⟩ := ReqEndRows.row400e80.step inv2.endpoint.refined.machine sel2 ip2 (dec2 ▸ st2)
  have solo2' := (solo_of_selected inv2 sel2 (by simpa [List.append_assoc] using noC2)).of_tables
    (CryptoBridge.kernelTables_of_effect holds2)
  have r12_2 : e2.after.regValue .r12 = e2.before.regValue .r12 :=
    holds2.agrees.agree (.reg 12) (KeepCmpR32 (k := 12)) rfl
  have zf_2 : (StatusFlags.ofRFLAGS e2.after.RFLAGS).ZF =
      (cmpSpec ((e2.before.regValue .rax).setWidth 32) 6).ZF := holds2.flags.2.2.2.1
  obtain ⟨mid3, seg3, rest3⟩ := PathSplit (xs := i3) path2
  have eqMid3 : e3.before = mid3 := PathHead rest3
  have cap3 := (SoloIdleKeeps seg3 solo2' q3).1
  rw [← eqMid3] at cap3
  obtain ⟨j3, dec3, sel3, ip3⟩ := parentInstruction_source run3
  obtain ⟨_, inv3⟩ := inv_step_source inv split3
  obtain ⟨st3, path3⟩ := last_segment (e := e3) (split3 ▸ inv.reached)
  have solo3' : Solo pid1 e3.after := by
    have jStep := JumpForm.step (.jcc32 5 0x1d3) inv3.endpoint.refined.machine sel3
      (by rw [ip3]; decide) (by rw [ip3]; decide) (by rw [ip3]; decide +kernel) (dec3 ▸ st3)
    exact (solo_of_selected inv3 sel3 (by simpa [List.append_assoc] using noC3)).of_tables
      (by unfold KernelTables; rw [jStep.1])
  have cap4 := (SoloIdleKeeps path3 solo3' q4).1
  have fall3 : e3.after.RIP = 0x400e89 :=
    ((congrArg Machine.ThreadContext.RIP cap4).symm).trans atPC
  obtain ⟨zf3, r12_3⟩ := FallThrough inv3.endpoint.refined.machine sel3 ip3 (dec3 ▸ st3) fall3
  have r12_eq : s.regValue .r12 = e0.before.regValue .r12 := by
    have h4 : s.regValue .r12 = e3.after.regValue .r12 := congrArg (fun c => c.get .r12) cap4
    have h3 : e3.before.regValue .r12 = e2.after.regValue .r12 := congrArg (fun c => c.get .r12) cap3
    have h2 : e2.before.regValue .r12 = e1.after.regValue .r12 := congrArg (fun c => c.get .r12) cap2
    have h1 : e1.before.regValue .r12 = e0.after.regValue .r12 := congrArg (fun c => c.get .r12) cap1
    rw [h4, r12_3, h3, r12_2, h2, r12_1, h1, r12_0]
  have zfEq : (StatusFlags.ofRFLAGS e3.before.RFLAGS).ZF = (StatusFlags.ofRFLAGS e2.after.RFLAGS).ZF := by
    have hf : e3.before.RFLAGS = e2.after.RFLAGS := congrArg Machine.ThreadContext.RFLAGS cap3
    rw [hf]
  have ax2_eq : e2.before.regValue .rax = e1.after.regValue .rax := congrArg (fun c => c.get .rax) cap2
  have ax1_eq : e1.before.regValue .rax = e0.after.regValue .rax := congrArg (fun c => c.get .rax) cap1
  rw [zfEq, zf_2, ax2_eq, ax_1, ax1_eq, ax_0, ← r12_eq] at zf3
  change (((s.regValue .r12).setWidth 32 ||| 4) - 6 == 0) = true at zf3
  have sub0 : ((s.regValue .r12).setWidth 32 ||| 4) - 6 = 0 := beq_iff_eq.mp zf3
  generalize (s.regValue .r12).setWidth 32 = x at sub0 ⊢
  have eq6 : x ||| 4 = 6 := by
    have h := congrArg (· + (6 : BitVec 32)) sub0
    simpa [BitVec.sub_add_cancel] using h
  have hnat : x.toNat ||| 4 = 6 := by
    have h := congrArg BitVec.toNat eq6
    simpa [BitVec.toNat_or] using h
  have htb : ∀ i, (Nat.testBit x.toNat i || Nat.testBit 4 i) = Nat.testBit 6 i := fun i => by
    have h := congrArg (fun n => Nat.testBit n i) hnat
    rwa [Nat.testBit_or] at h
  have h0 : Nat.testBit x.toNat 0 = false := by
    have h := htb 0
    simpa [show Nat.testBit 4 0 = false by decide, show Nat.testBit 6 0 = false by decide] using h
  have h1 : Nat.testBit x.toNat 1 = true := by
    have h := htb 1
    simpa [show Nat.testBit 4 1 = false by decide, show Nat.testBit 6 1 = true by decide] using h
  have hge : ∀ i ≥ 3, Nat.testBit x.toNat i = false := fun i hi => by
    have hpow : 8 ≤ 2 ^ i := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hi)
    have hb4 : Nat.testBit 4 i = false := Nat.testBit_lt_two_pow (by omega)
    have hb6 : Nat.testBit 6 i = false := Nat.testBit_lt_two_pow (by omega)
    have h := htb i
    rw [hb4, hb6, Bool.or_false] at h
    exact h
  cases h2 : Nat.testBit x.toNat 2 with
  | false =>
    left
    apply BitVec.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    change Nat.testBit x.toNat i = Nat.testBit 2 i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | k + 3 =>
      have hpow : 8 ≤ 2 ^ (k + 3) := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      exact (hge (k + 3) (by omega)).trans (Nat.testBit_lt_two_pow (by omega)).symm
  | true =>
    right
    apply BitVec.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    change Nat.testBit x.toNat i = Nat.testBit 6 i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | k + 3 =>
      have hpow : 8 ≤ 2 ^ (k + 3) := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      exact (hge (k + 3) (by omega)).trans (Nat.testBit_lt_two_pow (by omega)).symm

/-- At the REQ/END entry with no child outstanding, the record's kind in `%r12d` is 2 or 6. -/
theorem kindAtRequest {h s w} (inv : Invariant installed h s w)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before)
    (active : Control.selected s) (atPC : s.RIP = 0x400e89)
    (noChild : outstandingChild h = none) :
    (s.regValue .r12).setWidth 32 = 2 ∨ (s.regValue .r12).setWidth 32 = 6 :=
  kindOfTransfers (transfers_of_past _ rfl inv past) inv active atPC noChild

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
