import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanRowCore

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def requestPCs : List Nat := [
  0x40045f, 0x400463, 0x400469, 0x40046f, 0x400472, 0x400475, 0x400478, 0x40047c, 0x40047e,
  0x400480, 0x400484, 0x400487, 0x40048d, 0x400490, 0x400492, 0x400495, 0x400499, 0x40049b,
  0x40049e, 0x4004a1, 0x4004a3, 0x4004a6, 0x4004a8, 0x4004ac, 0x4004ae, 0x4004b0, 0x4004b4,
  0x4004b6, 0x4004b8, 0x4004bc, 0x4004c0, 0x4004c2, 0x4004c4, 0x4004c7, 0x4004cc, 0x4004cf,
  0x4004d2, 0x4004d5, 0x4004d7, 0x4004da, 0x4004de, 0x4004e0, 0x4004e3, 0x4004e7, 0x4004e9,
  0x4004ed, 0x4004f1, 0x4004f4]

theorem request_executes {a : Nat} (member : a ∈ requestPCs) : Executes a := by
  intro h s w i u es inv on step pc inside
  have loc : s.RIP = BitVec.ofNat 64 a := by rw [← pc]; simp
  have go (follow : Follows a s u)
      (writes : measured (action a).assignments (ThreadContext.capture s) (ThreadContext.capture u))
      (cert : WritesAt a = true) := And.intro follow (effect_preserves (fields := fields)
        (same_regs inv on step pc cert) writes)
  simp only [requestPCs,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine go (fall (next := 0x400463) (by decide) (F400400.step40045f inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row40045f.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .r14 = s.regValue .rbp + 0x8 := eff.writes
      change u.regValue .r14 = 0x8 + s.regValue .rbp
      simpa only [BitVec.add_comm] using v
    exact measured_nil _ _
  · refine go (fall (next := 0x400469) (by decide) (F400400.step400463 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row400463.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x40046f) (by decide) (F400400.step400469 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row400469.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x400472) (by decide) (F400400.step40046f inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row40046f.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .r13 = mergeGPR 8 1 (s.regValue .r13) := eff.writes
      change ((u.regValue .r13).extractLsb' 0 8).setWidth 64 = 1
      rw [v,Launch.mergeGPR8_extract]; rfl
    exact measured_nil _ _
  · refine go (fall (next := 0x400475) (by decide) (F400400.step400472 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row400472.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x400478) (by decide) (F400400.step400475 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row400475.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x40047c) (by decide) (F400400.step400478 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row400478.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .r13).extractLsb' 0 8 &&& 1 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (low_test _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 5 0x1d) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 5 (taken := 0x40049b) (fall := 0x40047e) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · have branch := (F400400.step40047e inv on loc step).2.2.2.2.2.2
    have dest : u.RIP = 0x4004e0 := branch.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    refine go (fall (next := 0x4004e0) (by decide) dest) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x400484) (by decide) (F400400.step400480 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row400480.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rbx = s.regValue .rax + 0x4 := eff.writes
      change u.regValue .rbx = 0x4 + s.regValue .rax
      simpa only [BitVec.add_comm] using v
    exact measured_nil _ _
  · refine go (fall (next := 0x400487) (by decide) (F400400.step400484 inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x40048d) (by decide) (F400400.step400487 inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x400490) (by decide) (F400400.step40048d inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 9 0x32) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 9 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 9 (taken := 0x4004c4) (fall := 0x400492) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x400495) (by decide) (F400400.step400492 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row400492.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x400499) (by decide) (F400400.step400495 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row400495.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .r13).extractLsb' 0 8 &&& 1 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (low_test _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x45) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 4 (taken := 0x4004e0) (fall := 0x40049b) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x40049e) (by decide) (F400400.step40049b inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row40049b.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .r13 = mergeGPR 8 1 (s.regValue .r13) := eff.writes
      change ((u.regValue .r13).extractLsb' 0 8).setWidth 64 = 1
      rw [v,Launch.mergeGPR8_extract]; rfl
    exact measured_nil _ _
  · refine go (fall (next := 0x4004a1) (by decide) (F400400.step40049e inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row40049e.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax &&& s.regValue .rax == 0) := eff.flags.2.2.2.1
      rw [BitVec.and_self] at z
      exact congrArg flagWord z
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x5) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 4 (taken := 0x4004a8) (fall := 0x4004a3) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4004a6) (by decide) (F400400.step4004a3 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004a3.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax - s.regValue .r14 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (compare_zero _ _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 5 0xd8) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 5 (taken := 0x400480) (fall := 0x4004a8) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4004ac) (by decide) (F400400.step4004a8 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004a8.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .r12 - 0x10 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (compare_zero _ _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 5 0xa) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 5 (taken := 0x4004b8) (fall := 0x4004ae) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4004b0) (by decide) (F400400.step4004ae inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004ae.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rbx = ((s.regValue .rbx).setWidth 32 ^^^ (s.regValue .rbx).setWidth 32).setWidth 64 := eff.writes
      change u.regValue .rbx = 0
      simp [v]
    exact measured_nil _ _
  · refine go (fall (next := 0x4004b4) (by decide) (F400400.step4004b0 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004b0.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .r15 - 0x18 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (compare_zero _ _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 5 0x33) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 5 (taken := 0x4004e9) (fall := 0x4004b6) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · have branch := (F400400.step4004b6 inv on loc step).2.2.2.2.2.2
    have dest : u.RIP = 0x4004f6 := branch.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    refine go (fall (next := 0x4004f6) (by decide) dest) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4004bc) (by decide) (F400400.step4004b8 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004b8.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rax = s.regValue .r12 + (s.regValue .rbp <<< 0) + 0 := eff.writes
      change u.regValue .rax = s.regValue .r12 + s.regValue .rbp
      simpa using v
    exact measured_nil _ _
  · refine go (fall (next := 0x4004c0) (by decide) (F400400.step4004bc inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004bc.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x4004c2) (by decide) (F400400.step4004c0 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004c0.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rbx = ((s.regValue .rbx).setWidth 32 ^^^ (s.regValue .rbx).setWidth 32).setWidth 64 := eff.writes
      change u.regValue .rbx = 0
      simp [v]
    exact measured_nil _ _
  · have branch := (F400400.step4004c2 inv on loc step).2.2.2.2.2.2
    have dest : u.RIP = 0x400484 := branch.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    refine go (fall (next := 0x400484) (by decide) dest) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4004c7) (by decide) (F400400.step4004c4 inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · have away := (F400400.step4004c7 inv on loc step).2.2.1
    exact absurd (away ▸ inside) (by decide +kernel)
  · refine go (fall (next := 0x4004cf) (by decide) (F400400.step4004cc inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4004d2) (by decide) (F400400.step4004cf inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4004d5) (by decide) (F400400.step4004d2 inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4004d7) (by decide) (F400400.step4004d5 inv on loc step).2.2.1) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4004da) (by decide) (F400400.step4004d7 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004d7.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x4004de) (by decide) (F400400.step4004da inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004da.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .r13).extractLsb' 0 8 &&& 1 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (low_test _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 5 0xbb) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 5 (taken := 0x40049b) (fall := 0x4004e0) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4004e3) (by decide) (F400400.step4004e0 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004e0.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x4004e7) (by decide) (F400400.step4004e3 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004e3.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .r15 - 0x18 == 0) := eff.flags.2.2.2.1
      exact congrArg flagWord (z.trans (compare_zero _ _))
    exact measured_nil _ _
  · have jump := (Receive.jumpForm_step_exact (.jcc8 4 0xd) inv.endpoint.refined.machine on
      (by rw [loc]; decide) (by rw [loc]; decide) (by rw [loc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    rw [loc] at jump
    refine go (conditional 4 (taken := 0x4004f6) (fall := 0x4004e9) jump (by intro b; cases b <;> decide)) ?_ (by decide +kernel)
    exact measured_nil _ _
  · refine go (fall (next := 0x4004ed) (by decide) (F400400.step4004e9 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004e9.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .rax = s.regValue .r15 + (s.regValue .rbp <<< 0) + 0 := eff.writes
      change u.regValue .rax = s.regValue .r15 + s.regValue .rbp
      simpa using v
    exact measured_nil _ _
  · refine go (fall (next := 0x4004f1) (by decide) (F400400.step4004ed inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004ed.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · exact eff.writes
    exact measured_nil _ _
  · refine go (fall (next := 0x4004f4) (by decide) (F400400.step4004f1 inv on loc step).2.2.1) ?_ (by decide +kernel)
    have eff := (F400400.row4004f1.step inv.endpoint.refined.machine on loc step).1
    apply measured_cons
    · have v : u.regValue .r13 = ((s.regValue .r13).setWidth 32 ^^^ (s.regValue .r13).setWidth 32).setWidth 64 := eff.writes
      change ((u.regValue .r13).setWidth 8).setWidth 64 = 0
      simp [v]
    exact measured_nil _ _
  · have branch := (F400400.step4004f4 inv on loc step).2.2.2.2.2.2
    have dest : u.RIP = 0x400484 := branch.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    refine go (fall (next := 0x400484) (by decide) dest) ?_ (by decide +kernel)
    exact measured_nil _ _

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
