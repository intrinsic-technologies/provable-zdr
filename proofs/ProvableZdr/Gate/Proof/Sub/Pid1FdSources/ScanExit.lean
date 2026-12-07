import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanHistory

/-! # All six pipe words are cleared on a measured exit from a descriptor scan -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs CallSetup Census Sub.Kept

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def exits : List (Nat × Nat) := [(0x4004b6,0x4004f6),(0x4004e7,0x4004f6),
  (0x4006cf,0x4006e1),(0x400687,0x4006e1),(0x403a4f,0x4057dd),(0x403a07,0x4057dd)]

private theorem exit_guard {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (edge : (s.RIP.toNat,u.RIP.toNat) ∈ exits) :
    Follows s.RIP.toNat s u := by
  simp only [exits,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edge
  rcases edge with ⟨before,after⟩ | ⟨before,after⟩ | ⟨before,after⟩ | ⟨before,after⟩ |
    ⟨before,after⟩ | ⟨before,after⟩
  all_goals rw [before]
  case inl => exact ⟨none,after ▸ (by decide),trivial⟩
  case inr.inr.inl => exact ⟨none,after ▸ (by decide),trivial⟩
  case inr.inr.inr.inr.inl => exact ⟨none,after ▸ (by decide),trivial⟩
  all_goals
    refine ⟨some (.zero,1),after ▸ (by decide),?_⟩
    change flagWord (StatusFlags.ofRFLAGS s.RFLAGS).ZF = 1
    cases z : (StatusFlags.ofRFLAGS s.RFLAGS).ZF
    case true => rfl
  · have ip : s.RIP = 0x4004e7 := BitVec.eq_of_toNat_eq before
    have back := (Receive.jumpForm_step_exact (.jcc8 4 0xd) inv.endpoint.refined.machine on
      (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) run).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at back
    have off : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := z
    simp only [off,Bool.false_eq_true,↓reduceIte,ip] at back
    rw [back] at after; contradiction
  · have ip : s.RIP = 0x400687 := BitVec.eq_of_toNat_eq before
    have back := (Receive.jumpForm_step_exact (.jcc8 4 0x58) inv.endpoint.refined.machine on
      (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) run).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at back
    have off : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := z
    simp only [off,Bool.false_eq_true,↓reduceIte,ip] at back
    rw [back] at after; contradiction
  · have ip : s.RIP = 0x403a07 := BitVec.eq_of_toNat_eq before
    have back := (Receive.jumpForm_step_exact (.jcc32 4 0x1dd0) inv.endpoint.refined.machine on
      (by rw [ip]; decide) (by rw [ip]; decide) (by rw [ip]; decide +kernel) run).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 6) at back
    have off : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := z
    simp only [off,Bool.false_eq_true,↓reduceIte,ip] at back
    rw [back] at after; contradiction

theorem cleared_on_exit (bss : BssFdStepSrc) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (edge : (s.RIP.toNat,u.RIP.toNat) ∈ exits) :
    Cleared s 6 ∧ Cleared u 6 := by
  have cert : exits.all (fun p => sources.contains p.1 && nodes.contains p.1 &&
      !nodes.contains p.2 && !returnNodes.contains p.2 && !bssFdWriterPCs.contains (BitVec.ofNat 64 p.1)) = true := by decide +kernel
  have info := List.all_eq_true.mp cert _ edge
  simp only [Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true',BitVec.ofNat_toNat] at info
  obtain ⟨⟨⟨⟨source,inside⟩,out⟩,ret⟩,writer⟩ := info
  obtain ⟨p,mem,held⟩ := selected_pattern bss inv src on rfl inside
  obtain ⟨guard,hit,cond⟩ := exit_guard inv on run edge
  have t := List.all_eq_true.mp (List.all_eq_true.mp transfers _ source) _ hit
  simp only [out,ret,Bool.false_or,Bool.false_eq_true,↓reduceIte] at t
  have yes := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanPatterns
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.compatible_of) held cond
  have count := List.all_eq_true.mp t _ mem
  simp only [yes,Bool.not_true,Bool.false_or,beq_iff_eq] at count
  have clears : Cleared s 6 := count ▸ held.1
  exact ⟨clears,clears.keep (by decide) (bss inv src run (fun _ _ _ wr => by
    have neg : bssFdWriterPCs.contains s.RIP = false := by simpa using writer
    exact Bool.noConfusion (neg.symm.trans (List.contains_iff_mem.mpr wr))) (fun _ _ no => nomatch no))⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
