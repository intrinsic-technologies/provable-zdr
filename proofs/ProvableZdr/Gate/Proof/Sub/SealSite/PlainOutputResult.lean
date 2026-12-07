import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputGrow

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86Proofs.Lift
open Census WriteCensus Sub.Kept Launch

inductive ResultTests (val : BitVec 64) (v : ThreadContext) : Prop where
  | ret (ip : v.RIP = 0x4000d0)
  | cmp (ip : v.RIP = 0x405786)
  | retry (ip : v.RIP = 0x40578a) (zf : (fl v).ZF = (val == eintr))
  | test (ip : v.RIP = 0x40578c) (other : val ≠ eintr)
  | sign (ip : v.RIP = 0x40578f) (sf : (fl v).SF = val.msb)
  | count (ip : v.RIP = 0x405791) (sign : val.msb = false)
  | bounds (ip : v.RIP = 0x405794) (sign : val.msb = false)
  | zero (ip : v.RIP = 0x405796) (sign : val.msb = false)
  | restore (ip : v.RIP = 0x405799) (sign : val.msb = false) (zf : (fl v).ZF = (val == 0))
  | dispatch (ip : v.RIP = 0x40579c) (sign : val.msb = false) (zf : (fl v).ZF = (val == 0)) (si : v.get .rsi = v.get .rbx)

structure OutputResult (old : Nat) (val : BitVec 64) (v : ThreadContext) : Prop where
  regs : DrainRegs (min old 0x3618) v.get
  value : v.get .rax = val
  tests : ResultTests val v

inductive ResultNext (old : Nat) (val : BitVec 64) (v : ThreadContext) : Prop where
  | testing (result : OutputResult old val v)
  | retry (intr : val = eintr) (issue : OutputIssue (min old 0x3618) v)
  | fatal (ip : v.RIP = 0x4057d3)
  | grow (positive : 0 < val.toInt) (control : GrowControl old val v)
  | eof (zero : val = 0) (ip : v.RIP = 0x405cee) (si : v.get .rsi = BitVec.ofNat 64 (min old 0x3618))

set_option hygiene false in
local macro "test_reg " row:ident wr:ident dest:term : tactic => `(tactic|
  (obtain ⟨eff,su,keep,same⟩ := reg_step $row (d := $dest) (fun _ => rfl) $wr inv sel ip run
   refine ⟨su,same,.testing ⟨regs.keep (fun r m => keep r (by simp at m; rcases m with rfl | rfl | rfl <;> decide)),
     (keep .rax (by decide)).trans ax,?_⟩⟩))

set_option hygiene false in
local macro "test_branch " spec:ident cc:num disp:num wr:ident : tactic => `(tactic|
  (obtain ⟨ext,gpr,flags,_,_,br⟩ := $spec $cc $disp inv.endpoint.refined.machine sel ip
     (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
   obtain ⟨su,keep,_⟩ := jump_view sel ext gpr flags
   have nextRegs : DrainRegs (min old 0x3618) u.regValue := regs.keep fun r _ => keep r
   have nextAx := (keep .rax).trans ax
   refine ⟨su,none_frame $wr inv sel ip run,?_⟩
   rcases br with ⟨taken,rip⟩ | ⟨fall,rip⟩))

/-- The return tests route EINTR to the same window, positive results to the counter update,
fatal errors to cleanup, and zero alone to the output exit with RSI restored. -/
theorem outputResult_step (source : ReachedSource) {h s w i u es old val}
    (inv : Invariant installed h s w) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (caller : s.RIP = 0x4000d0 → [0x405781] <+: callSites h)
    (stage : OutputResult old val (ThreadContext.capture s)) :
    Control.selected u ∧ (∀ a, Control.gateByte u a = Control.gateByte s a) ∧ ResultNext old val (ThreadContext.capture u) := by
  obtain ⟨regs,ax,tests⟩ := stage
  change DrainRegs (min old 0x3618) s.regValue at regs
  change s.regValue .rax = val at ax
  cases tests with
  | ret ip =>
    obtain ⟨su,pc,keep,same⟩ := ret_step source F4000c0.step4000d0 W4000c0.write4000d0 (by decide +kernel)
      (regs := [.rbx,.rbp,.r13,.rax]) (by decide) (by decide +kernel) inv sel ip run (caller ip)
    exact ⟨su,same,.testing ⟨regs.keep (fun r m => keep r (by simp at m; rcases m with rfl | rfl | rfl <;> simp)),
      (keep .rax (by simp)).trans ax,.cmp (BitVec.toNat_inj.mp pc)⟩⟩
  | cmp ip =>
    test_reg F4011a0P18.row405786 W4011a0P18.write405786 .r8
    exact .retry eff.rip ((zf_cmp (a := s.regValue .rax) (b := eintr) eff.flags).trans (by rw [ax]))
  | retry ip zf =>
    test_branch jcc8_exact_step 4 0xec W4011a0P18.write40578a
    · exact .retry (beq_iff_eq.mp (zf.symm.trans taken)) ⟨nextRegs,.fd rip⟩
    · exact .testing ⟨nextRegs,nextAx,.test rip (beq_eq_false_iff_ne.mp (zf.symm.trans fall))⟩
  | test ip other =>
    test_reg F4011a0P18.row40578c W4011a0P18.write40578c .r8
    have sign : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb := eff.flags.2.2.2.2.1
    exact .sign eff.rip (by rwa [BitVec.and_self,ax] at sign)
  | sign ip sf =>
    test_branch jcc8_exact_step 8 0x42 W4011a0P18.write40578f
    · exact .fatal rip
    · exact .testing ⟨nextRegs,nextAx,.count rip (sf.symm.trans fall)⟩
  | count ip sign =>
    test_reg F4011a0P18.row405791 W4011a0P18.write405791 .r8
    exact .bounds eff.rip sign
  | bounds ip sign =>
    test_branch jcc8_exact_step 7 0x3d W4011a0P18.write405794
    · exact .fatal rip
    · exact .testing ⟨nextRegs,nextAx,.zero rip sign⟩
  | zero ip sign =>
    test_reg F4011a0P18.row405796 W4011a0P18.write405796 .r8
    exact .restore eff.rip sign ((zf_test (a := s.regValue .rax) eff.flags).trans (by rw [ax]))
  | restore ip sign flag =>
    test_reg F4011a0P18.row405799 W4011a0P18.write405799 .rsi
    exact .dispatch eff.rip sign (by change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = _; rw [flags_of_effect eff rfl]; exact flag)
      ((show u.regValue .rsi = s.regValue .rbx from eff.writes).trans (keep .rbx (by decide)).symm)
  | dispatch ip sign flag si =>
    test_branch jcc32_exact_step 4 0x54c W4011a0P18.write40579c
    · exact .eof (beq_iff_eq.mp (flag.symm.trans taken)) rip ((keep .rsi).trans (si.trans regs.saved))
    · have nonzero := beq_eq_false_iff_ne.mp (flag.symm.trans fall)
      have nz : val.toNat ≠ 0 := fun eq => nonzero (BitVec.toNat_inj.mp eq)
      exact .grow (by rw [BitVec.toInt_eq_toNat_of_msb sign]; omega)
        (.cmp rip nextRegs ((keep .rsi).trans (si.trans (keep .rbx).symm)) nextAx)

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
