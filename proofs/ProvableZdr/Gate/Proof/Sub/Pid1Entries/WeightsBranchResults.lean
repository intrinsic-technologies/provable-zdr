import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsFailureSpans
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsReadyResult

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

set_option maxRecDepth 100000

/-- Between TEST and its conditional branch, scheduling preserves both RAX and the flags. -/
private theorem testAt {h s w n} (val : BitVec 64 → BitVec n)
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (test branch : BitVec 64) (pc : s.RIP = branch)
    (clear : ProtectedInterior ((privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyCmp
      ProvableZdr.Gate.Proof.Pid1Entries.State.cmpPath) test branch))
    (single : branch.toNat ∉ ReleasePC.repeatString) (away : branch ≠ 0x400000)
    (observe : ∀ {h' t v i u es}, Invariant installed h' t v → Control.selected t → t.RIP = test →
      Engine.step P t (.run i) = .next u es → Control.selected u ∧ u.regValue .rax = t.regValue .rax ∧
      (testFlags (val (t.regValue .rax))).Allows (StatusFlags.ofRFLAGS u.RFLAGS)) :
    (testFlags (val (s.regValue .rax))).Allows (StatusFlags.ofRFLAGS s.RFLAGS) := by
  obtain ⟨_, e, _, _, _, _, src, _, active, ip, st, _, cap⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyCmp ProvableZdr.Gate.Proof.Pid1Entries.State.cmp_history)
      (Invariant.prefixMachineInv inv) (Pid1Phase.prior_transfers inv) inv sel test branch pc clear single away
  obtain ⟨activeU, rax, flags⟩ := observe src active ip st
  have same := cap activeU
  have bits : s.RFLAGS = e.after.RFLAGS := congrArg ThreadContext.RFLAGS same
  have reg : s.regValue .rax = e.after.regValue .rax := congrArg (fun c : ThreadContext => c.get .rax) same
  rwa [bits, reg, rax]

private theorem testAllows {n} {x : BitVec n} {f : StatusFlags} (seen : (testFlags x).Allows f) :
    f.ZF = (x == 0) ∧ f.SF = x.msb ∧ f.OF = false := ⟨seen.2.2.2.1, seen.2.2.2.2.1, seen.2.2.2.2.2⟩

local macro "read_test " testPc:term " using " row:term " and " regs:term " evaluating_rax " val:term : tactic =>
  `(tactic|
    (apply testAt $val $(Lean.mkIdent `inv) $(Lean.mkIdent `sel) $testPc _ $(Lean.mkIdent `pc) (by unfold ProtectedInterior; decide +kernel) (by decide) (by decide)
     intro h' t v i u es src active ip step
     obtain ⟨eff, ext⟩ := plain $row src.endpoint.refined.machine active ip step (fun _ => rfl)
     refine ⟨Receive.selected_of_tables active (by unfold CryptoBridge.KernelTables; rw [ext]),
       $regs src active (congrArg BitVec.toNat ip) step .rax (by decide), ?_⟩
     have fl : (testFlags (($val (t.regValue .rax)) &&& ($val (t.regValue .rax)))).Allows
       (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
     simpa only [BitVec.and_self] using fl))

theorem writeFlags {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4031f7) :
    condHolds 14 (StatusFlags.ofRFLAGS s.RFLAGS) = true → s.regValue .rax = 0 ∨ (s.regValue .rax).msb = true := by
  have seen : (testFlags (s.regValue .rax)).Allows (StatusFlags.ofRFLAGS s.RFLAGS) := by
    read_test 0x4031f4 using Receive.WeightsRowsB.row4031f4 and RegRows.R4011a0P08.reg4031f4 evaluating_rax id
  obtain ⟨zero, sign, ov⟩ := testAllows seen
  change ((StatusFlags.ofRFLAGS s.RFLAGS).ZF || ((StatusFlags.ofRFLAGS s.RFLAGS).SF !=
    (StatusFlags.ofRFLAGS s.RFLAGS).OF)) = true → _
  simp [zero, sign, ov]

theorem closeFlags {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4032b5) :
    condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = (s.regValue .rax).msb := by
  have seen : (testFlags (s.regValue .rax)).Allows (StatusFlags.ofRFLAGS s.RFLAGS) := by
    read_test 0x4032b2 using Receive.WeightsRowsB.row4032b2 and RegRows.R4011a0P08.reg4032b2 evaluating_rax id
  exact (testAllows seen).2.1

theorem openFlags {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4013a2) :
    condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = ((s.regValue .rax).setWidth 32 == 0) := by
  have seen : (testFlags ((s.regValue .rax).setWidth 32)).Allows (StatusFlags.ofRFLAGS s.RFLAGS) := by
    read_test 0x4013a0 using F4011a0P00.row4013a0 and RegRows.R4011a0P00.reg4013a0 evaluating_rax (BitVec.setWidth 32)
  exact (testAllows seen).1

theorem headerFlags {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4031c5) :
    condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = !((s.regValue .rax).setWidth 32 == 0) := by
  have seen : (testFlags ((s.regValue .rax).setWidth 32)).Allows (StatusFlags.ofRFLAGS s.RFLAGS) := by
    read_test 0x4031c3 using Receive.WeightsRowsB.row4031c3 and RegRows.R4011a0P07.reg4031c3 evaluating_rax (BitVec.setWidth 32)
  exact congrArg Bool.not (testAllows seen).1

theorem writeFailure (entry : Receive.WeightsEntry) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x4031f7) (caller : chain <+: callSites h)
    (bad : condHolds 14 (StatusFlags.ofRFLAGS s.RFLAGS) = true) :
    (monAt installed h).session.phase = .sending fail .paused := by
  have on : ∃ p ∈ writeResult.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_, List.mem_singleton_self _, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, caller⟩
  obtain ⟨_, e, _, _, src, active, step, ⟨_, mem, pos⟩, regs, keep⟩ :=
    resultSource writeResult writeResult_closed rfl rfl rfl (by simp [writeResult]) (by decide +kernel) inv sel on
  obtain rfl := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x400170 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
  have old := (regs .rax (by decide)).trans (RegRows.R400160.reg400170 src active (congrArg BitVec.toNat ip) step .rax (by decide))
  have pred := writeFlags inv sel pc bad
  rw [old] at pred
  have site := weighedSite src active (by decide : 0x400dbe ∈ 0x4031e9 :: chain) pos.2.2 (by rw [ip]; decide)
  exact keep _ _ ((wrapperResults entry src site active).2 ip pred)

theorem closeOK (entry : Receive.WeightsEntry) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x4032b5) (caller : chain <+: callSites h) :
    condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
  have on : ∃ p ∈ closeResult.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_, List.mem_singleton_self _, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, caller⟩
  obtain ⟨_, e, _, _, src, active, step, ⟨_, mem, pos⟩, regs, _⟩ :=
    resultSource closeResult closeResult_closed rfl rfl rfl (by simp [closeResult]) (by decide +kernel) inv sel on
  obtain rfl := List.mem_singleton.mp mem
  have ip : e.before.RIP = 0x400234 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
  have old := (regs .rax (by decide)).trans (RegRows.R400220.reg400234 src active (congrArg BitVec.toNat ip) step .rax (by decide))
  have site := weighedSite src active (by decide : 0x400dbe ∈ 0x4032ad :: chain) pos.2.2 (by rw [ip]; decide)
  rw [closeFlags inv sel pc, old, ((wrapperResults entry src site active).1 ip).1]
  rfl

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
