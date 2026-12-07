import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanRowCore

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def stopPCs : List Nat := [
  0x400648, 0x40064d, 0x400653, 0x400656, 0x40065d, 0x400660, 0x400664, 0x400666, 0x400669,
  0x40066c, 0x40066e, 0x400674, 0x400676, 0x40067a, 0x400680, 0x400683, 0x400687, 0x400689,
  0x400690, 0x400694, 0x400696, 0x400699, 0x40069f, 0x4006a2, 0x4006a5, 0x4006a7, 0x4006ac,
  0x4006af, 0x4006c0, 0x4006c4, 0x4006c6, 0x4006c9, 0x4006cd, 0x4006cf, 0x4006d1, 0x4006d8,
  0x4006dc, 0x4006df]

theorem stop_executes {a : Nat} (member : a ∈ stopPCs) : Executes a := by
  intro h s w i u es inv on step pc inside
  have loc : s.RIP = BitVec.ofNat 64 a := by rw [← pc]; simp
  have go (follow : Follows a s u)
      (writes : measured (action a).assignments (ThreadContext.capture s) (ThreadContext.capture u))
      (cert : WritesAt a = true) := And.intro follow (effect_preserves (fields := fields)
        (same_regs inv on step pc cert) writes)
  simp only [stopPCs,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine go (fall (next := 0x40064d) (by decide) (F4005f0.step400648 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row400648.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x400653) (by decide) (F4005f0.step40064d inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row40064d.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x400656) (by decide) (F4005f0.step400653 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row400653.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rbp = mergeGPR 8 1 (s.regValue .rbp) := eff.writes
      change ((u.regValue .rbp).extractLsb' 0 8).setWidth 64 = 1
      rw [v,Launch.mergeGPR8_extract]; rfl
    exact measured_nil _ _
  · refine go (fall (next := 0x40065d) (by decide) (F4005f0.step400656 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row400656.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x400660) (by decide) (F4005f0.step40065d inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x400664) (by decide) (F4005f0.step400660 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row400660.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rbp).extractLsb' 0 8 &&& 1 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (low_test _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x1a) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 4 (taken := 0x400680) (fall := 0x400666) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x400669) (by decide) (F4005f0.step400666 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row400666.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rbp = mergeGPR 8 1 (s.regValue .rbp) := eff.writes
      change ((u.regValue .rbp).extractLsb' 0 8).setWidth 64 = 1
      rw [v,Launch.mergeGPR8_extract]; rfl
    exact measured_nil _ _
  · refine go (fall (next := 0x40066c) (by decide) (F4005f0.step400669 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row400669.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax &&& s.regValue .rax == 0) := eff.flags.2.2.2.1
      rw [BitVec.and_self] at z
      exact congrArg flagWord z
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x52) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 4 (taken := 0x4006c0) (fall := 0x40066e) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x400674) (by decide) (F4005f0.step40066e inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row40066e.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax - 0x451088 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (compare_zero _ _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x4a) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 4 (taken := 0x4006c0) (fall := 0x400676) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x40067a) (by decide) (F4005f0.step400676 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row400676.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .r15 = s.regValue .rax + 0x4 := eff.writes
      change u.regValue .r15 = 0x4 + s.regValue .rax
      simpa only [BitVec.add_comm] using v
    exact measured_nil _ _
  · have branch := (F4005f0.step40067a inv on loc step).2.2.2.2.2.2
    have dest : u.RIP = 0x400696 := branch.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    refine go (fall (next := 0x400696) (by decide) dest) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x400683) (by decide) (F4005f0.step400680 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row400680.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x400687) (by decide) (F4005f0.step400683 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row400683.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rbx - 0x18 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (compare_zero _ _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x58) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 4 (taken := 0x4006e1) (fall := 0x400689) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x400690) (by decide) (F4005f0.step400689 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row400689.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rax = s.regValue .rbx + 0x451080 := eff.writes
      change u.regValue .rax = 0x451080 + s.regValue .rbx
      simpa only [BitVec.add_comm] using v
    exact measured_nil _ _
  · refine go (fall (next := 0x400694) (by decide) (F4005f0.step400690 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row400690.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x400696) (by decide) (F4005f0.step400694 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row400694.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rbp = ((s.regValue .rbp).setWidth 32 ^^^ (s.regValue .rbp).setWidth 32).setWidth 64 := eff.writes
      change ((u.regValue .rbp).setWidth 8).setWidth 64 = 0
      simp [v]
    exact measured_nil _ _
  · refine go (fall (next := 0x400699) (by decide) (F4005f0.step400696 inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x40069f) (by decide) (F4005f0.step400699 inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4006a2) (by decide) (F4005f0.step40069f inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row40069f.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x4006a5) (by decide) (F4005f0.step4006a2 inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 8 0xb9) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 8 (taken := 0x400660) (fall := 0x4006a7) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · have away := (F4005f0.step4006a7 inv on loc step).2.2.1
    exact absurd (away ▸ inside) (by decide +kernel)
  · refine go (fall (next := 0x4006af) (by decide) (F4005f0.step4006ac inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row4006ac.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · have branch := (F4005f0.step4006af inv on loc step).2.2.2.2.2.2
    have dest : u.RIP = 0x400660 := branch.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    refine go (fall (next := 0x400660) (by decide) dest) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4006c4) (by decide) (F4005f0.step4006c0 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row4006c0.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .r14 - 0x10 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (compare_zero _ _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 5 0xb) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 5 (taken := 0x4006d1) (fall := 0x4006c6) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4006c9) (by decide) (F4005f0.step4006c6 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row4006c6.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .r15 = ((s.regValue .r15).setWidth 32 ^^^ (s.regValue .r15).setWidth 32).setWidth 64 := eff.writes
      change u.regValue .r15 = 0
      simp [v]
    exact measured_nil _ _
  · refine go (fall (next := 0x4006cd) (by decide) (F4005f0.step4006c9 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row4006c9.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rbx - 0x18 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (compare_zero _ _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 5 0xba) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 5 (taken := 0x400689) (fall := 0x4006cf) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · have branch := (F4005f0.step4006cf inv on loc step).2.2.2.2.2.2
    have dest : u.RIP = 0x4006e1 := branch.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    refine go (fall (next := 0x4006e1) (by decide) dest) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4006d8) (by decide) (F4005f0.step4006d1 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row4006d1.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rax = s.regValue .r14 + 0x451080 := eff.writes
      change u.regValue .rax = 0x451080 + s.regValue .r14
      simpa only [BitVec.add_comm] using v
    exact measured_nil _ _
  · refine go (fall (next := 0x4006dc) (by decide) (F4005f0.step4006d8 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row4006d8.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x4006df) (by decide) (F4005f0.step4006dc inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F4005f0.row4006dc.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .r15 = ((s.regValue .r15).setWidth 32 ^^^ (s.regValue .r15).setWidth 32).setWidth 64 := eff.writes
      change u.regValue .r15 = 0
      simp [v]
    exact measured_nil _ _
  · have branch := (F4005f0.step4006df inv on loc step).2.2.2.2.2.2
    have dest : u.RIP = 0x400696 := branch.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    refine go (fall (next := 0x400696) (by decide) dest) ?_ (by decide +kernel)
    exact measured_nil _ _

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
