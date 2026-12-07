import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanRowCore

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def overflowPCs : List Nat := [
  0x4039ce, 0x4039d4, 0x4039da, 0x4039dd, 0x4039e0, 0x4039e4, 0x4039e6, 0x4039e9, 0x4039ec,
  0x4039ee, 0x4039f1, 0x4039f3, 0x4039f7, 0x403a00, 0x403a03, 0x403a07, 0x403a0d, 0x403a11,
  0x403a15, 0x403a17, 0x403a1a, 0x403a20, 0x403a23, 0x403a26, 0x403a28, 0x403a2d, 0x403a30,
  0x403a40, 0x403a44, 0x403a46, 0x403a49, 0x403a4d, 0x403a4f, 0x403a54, 0x403a58, 0x403a5c,
  0x403a5f]

theorem overflow_executes {a : Nat} (member : a ∈ overflowPCs) : Executes a := by
  intro h s w i u es inv on step pc inside
  have loc : s.RIP = BitVec.ofNat 64 a := by rw [← pc]; simp
  have go (follow : Follows a s u)
      (writes : measured (action a).assignments (ThreadContext.capture s) (ThreadContext.capture u))
      (cert : WritesAt a = true) := And.intro follow (effect_preserves (fields := fields)
        (same_regs inv on step pc cert) writes)
  simp only [overflowPCs,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine go (fall (next := 0x4039d4) (by decide) (F4011a0P10.step4039ce inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row4039ce.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x4039da) (by decide) (F4011a0P10.step4039d4 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row4039d4.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x4039dd) (by decide) (F4011a0P10.step4039da inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row4039da.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rbp = mergeGPR 8 1 (s.regValue .rbp) := eff.writes
      change ((u.regValue .rbp).extractLsb' 0 8).setWidth 64 = 1
      rw [v,Launch.mergeGPR8_extract]; rfl
    exact measured_nil _ _
  · refine go (fall (next := 0x4039e0) (by decide) (F4011a0P10.step4039dd inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row4039dd.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x4039e4) (by decide) (F4011a0P10.step4039e0 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row4039e0.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rbp).extractLsb' 0 8 &&& 1 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (low_test _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x1a) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 4 (taken := 0x403a00) (fall := 0x4039e6) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4039e9) (by decide) (F4011a0P10.step4039e6 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row4039e6.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rbp = mergeGPR 8 1 (s.regValue .rbp) := eff.writes
      change ((u.regValue .rbp).extractLsb' 0 8).setWidth 64 = 1
      rw [v,Launch.mergeGPR8_extract]; rfl
    exact measured_nil _ _
  · refine go (fall (next := 0x4039ec) (by decide) (F4011a0P10.step4039e9 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row4039e9.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax &&& s.regValue .rax == 0) := eff.flags.2.2.2.1
      rw [BitVec.and_self] at z
      exact congrArg flagWord z
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x52) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 4 (taken := 0x403a40) (fall := 0x4039ee) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4039f1) (by decide) (F4011a0P10.step4039ee inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row4039ee.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax - s.regValue .rbx == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (compare_zero _ _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x4d) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 4 (taken := 0x403a40) (fall := 0x4039f3) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4039f7) (by decide) (F4011a0P10.step4039f3 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row4039f3.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .r13 = s.regValue .rax + 0x4 := eff.writes
      change u.regValue .r13 = 0x4 + s.regValue .rax
      simpa only [BitVec.add_comm] using v
    exact measured_nil _ _
  · have branch := (F4011a0P10.step4039f7 inv on loc step).2.2.2.2.2.2
    have dest : u.RIP = 0x403a17 := branch.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    refine go (fall (next := 0x403a17) (by decide) dest) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x403a03) (by decide) (F4011a0P10.step403a00 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a00.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x403a07) (by decide) (F4011a0P10.step403a03 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a03.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .r15 - 0x18 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (compare_zero _ _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc32 4 0x1dd0) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 6) at jump
    rw [loc] at jump
    refine go (conditional 4 (taken := 0x4057dd) (fall := 0x403a0d) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x403a11) (by decide) (F4011a0P10.step403a0d inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a0d.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rax = s.regValue .r14 + (s.regValue .r15 <<< 0) + 0 := eff.writes
      change u.regValue .rax = s.regValue .r14 + s.regValue .r15
      simpa using v
    exact measured_nil _ _
  · refine go (fall (next := 0x403a15) (by decide) (F4011a0P10.step403a11 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a11.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x403a17) (by decide) (F4011a0P10.step403a15 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a15.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rbp = ((s.regValue .rbp).setWidth 32 ^^^ (s.regValue .rbp).setWidth 32).setWidth 64 := eff.writes
      change ((u.regValue .rbp).setWidth 8).setWidth 64 = 0
      simp [v]
    exact measured_nil _ _
  · refine go (fall (next := 0x403a1a) (by decide) (F4011a0P10.step403a17 inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x403a20) (by decide) (F4011a0P10.step403a1a inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x403a23) (by decide) (F4011a0P10.step403a20 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a20.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x403a26) (by decide) (F4011a0P10.step403a23 inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 8 0xb8) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 8 (taken := 0x4039e0) (fall := 0x403a28) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · have away := (F4011a0P10.step403a28 inv on loc step).2.2.1
    exact absurd (away ▸ inside) (by decide +kernel)
  · refine go (fall (next := 0x403a30) (by decide) (F4011a0P10.step403a2d inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a2d.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · have branch := (F4011a0P10.step403a30 inv on loc step).2.2.2.2.2.2
    have dest : u.RIP = 0x4039e0 := branch.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    refine go (fall (next := 0x4039e0) (by decide) dest) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x403a44) (by decide) (F4011a0P10.step403a40 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a40.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .r12 - 0x10 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (compare_zero _ _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 5 0xe) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 5 (taken := 0x403a54) (fall := 0x403a46) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x403a49) (by decide) (F4011a0P10.step403a46 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a46.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .r13 = ((s.regValue .r13).setWidth 32 ^^^ (s.regValue .r13).setWidth 32).setWidth 64 := eff.writes
      change u.regValue .r13 = 0
      simp [v]
    exact measured_nil _ _
  · refine go (fall (next := 0x403a4d) (by decide) (F4011a0P10.step403a49 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a49.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .r15 - 0x18 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (compare_zero _ _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 5 0xbe) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 5 (taken := 0x403a0d) (fall := 0x403a4f) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · have branch := (F4011a0P10.step403a4f inv on loc step).2.2.2.2.2.2
    have dest : u.RIP = 0x4057dd := branch.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    refine go (fall (next := 0x4057dd) (by decide) dest) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x403a58) (by decide) (F4011a0P10.step403a54 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a54.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rax = s.regValue .r14 + (s.regValue .r12 <<< 0) + 0 := eff.writes
      change u.regValue .rax = s.regValue .r14 + s.regValue .r12
      simpa using v
    exact measured_nil _ _
  · refine go (fall (next := 0x403a5c) (by decide) (F4011a0P10.step403a58 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a58.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x403a5f) (by decide) (F4011a0P10.step403a5c inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4011a0P10.row403a5c.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .r13 = ((s.regValue .r13).setWidth 32 ^^^ (s.regValue .r13).setWidth 32).setWidth 64 := eff.writes
      change u.regValue .r13 = 0
      simp [v]
    exact measured_nil _ _
  · have branch := (F4011a0P10.step403a5f inv on loc step).2.2.2.2.2.2
    have dest : u.RIP = 0x403a17 := branch.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    refine go (fall (next := 0x403a17) (by decide) dest) ?_ (by decide +kernel)
    exact measured_nil _ _

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
