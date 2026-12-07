import ProvableZdr.Gate.Proof.Sub.SealSite.PlainKillMarked

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census WriteCensus Sub.Kept Launch CryptoBridge X86Proofs.Lift

private theorem rejectedNext {st mb h e} (sel : Control.selected e.after)
    (k : KStage st mb e.after.RIP e.after.regValue (StatusFlags.ofRFLAGS e.after.RFLAGS).ZF
      (StatusFlags.ofRFLAGS e.after.RFLAGS).CF .off) : KNext st mb .off h e :=
  KNext.sel sel fun _ => ⟨st, mb, .off, k, trivial, fun _ _ => trivial⟩

/-- A mismatched wait or a negative, non-EINTR marker result goes to cleanup.
The step past a successful count store leaves the row through memset. -/
theorem killW_ownRejected (source : ReachedSource) {h s w u es i st mb}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (onRow : ∃ p ∈ KillW.live ++ KillW.anchors, onSpan h (ThreadContext.capture s) p)
    (stage : KStage st mb s.RIP s.regValue (StatusFlags.ofRFLAGS s.RFLAGS).ZF (StatusFlags.ofRFLAGS s.RFLAGS).CF .off) :
    KNext st mb .off h ⟨s, .run i, u, es⟩ := by
  cases stage with
  | waitBad pcs val =>
    rcases List.mem_cons.mp pcs with ip | ip
    · have chain := chain_of_on (site := 0x403895) (by decide +kernel)
          (show (ThreadContext.capture s).RIP.toNat = 0x400272 from ip) onRow
      obtain ⟨su, next, regs, _⟩ := ret_step source F400260.step400272 W400260.write400272
        (by decide +kernel) (regs := [.rax,.r13]) (by decide) (by decide +kernel) inv sel (ip_of ip) run chain
      exact rejectedNext su (.waitBad (by rw [next]; decide)
        (by rw [regs .rax (by simp), regs .r13 (by simp)]; exact val))
    · obtain ⟨eff, su, _, _⟩ := reg_step F4011a0P10.row40389a (d := .r8) (fun _ => rfl)
        W4011a0P10.write40389a inv sel (ip_of (List.mem_singleton.mp ip)) run
      exact rejectedNext su (.waitJneBad eff.rip ((zf_cmp (a := s.regValue .rax)
        (b := s.regValue .r13) eff.flags).trans (beq_eq_false_iff_ne.mpr val)))
  | waitJneBad ip flag =>
    obtain ⟨ext, gpr, flags, _, _, br⟩ := jcc32_exact_step 5 0x1f30 inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
    have su := (jump_view sel ext gpr flags).1
    rcases br with ⟨_, next⟩ | ⟨opposed, _⟩
    · exact KNext.off su (show u.RIP.toNat = 0x4057d3 from congrArg BitVec.toNat next) (by decide +kernel)
    · change (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = false at opposed
      simp [flag] at opposed
  | failed pcs neg val =>
    rcases List.mem_cons.mp pcs with ip | ip
    · have chain := chain_of_on (site := 0x4038d7) (by decide +kernel)
          (show (ThreadContext.capture s).RIP.toNat = 0x4000d0 from ip) onRow
      obtain ⟨su, next, regs, _⟩ := ret_step source F4000c0.step4000d0 W4000c0.write4000d0
        (by decide +kernel) (regs := [.rax]) (by decide) (by decide +kernel) inv sel (ip_of ip) run chain
      exact rejectedNext su (.failed (by rw [next]; decide) (by rw [regs .rax (by simp)]; exact neg)
        (by rw [regs .rax (by simp)]; exact val))
    · obtain ⟨eff, su, regs, _⟩ := reg_step F4011a0P10.row4038dc (d := .r8) (fun _ => rfl)
        W4011a0P10.write4038dc inv sel (ip_of (List.mem_singleton.mp ip)) run
      exact rejectedNext su (.failedJe eff.rip (by rw [regs .rax (by decide)]; exact neg)
        ((zf_cmp (a := s.regValue .rax) (b := eintr) eff.flags).trans (beq_eq_false_iff_ne.mpr val)))
  | failedJe ip neg flag =>
    obtain ⟨ext, gpr, flags, _, _, br⟩ := jcc8_exact_step 4 0xea inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
    obtain ⟨su, regs, _⟩ := jump_view sel ext gpr flags
    rcases br with ⟨opposed, _⟩ | ⟨_, next⟩
    · exact Bool.noConfusion (flag.symm.trans opposed)
    · exact rejectedNext su (.failedCmp next (by rw [regs .rax]; exact neg))
  | failedCmp ip neg =>
    obtain ⟨eff, su, _, _⟩ := reg_step F4011a0P10.row4038e2 (d := .r8) (fun _ => rfl)
      W4011a0P10.write4038e2 inv sel ip run
    have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .rax).toNat < 2) := eff.flags.1
    have high := BitVec.msb_eq_true_iff_two_mul_ge.mp neg
    exact rejectedNext su (.failedJae eff.rip (cf.trans (decide_eq_false (by omega))))
  | failedJae ip flag =>
    obtain ⟨ext, gpr, flags, _, _, br⟩ := jcc32_exact_step 3 0x1ee7 inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
    have su := (jump_view sel ext gpr flags).1
    rcases br with ⟨_, next⟩ | ⟨opposed, _⟩
    · exact KNext.off su (show u.RIP.toNat = 0x4057d3 from congrArg BitVec.toNat next) (by decide +kernel)
    · change (!(StatusFlags.ofRFLAGS s.RFLAGS).CF) = false at opposed
      simp [flag] at opposed
  | done ip =>
    obtain ⟨row, _, next⟩ := F4011a0P10.step40390a inv sel ip run
    exact KNext.off (selected_of_run sel row) (congrArg BitVec.toNat next.1) (by decide +kernel)

/-- Every selected step of the KillW walk, including the three syscall issues. -/
theorem killW_own (source : ReachedSource) (bx : RowHolds Bx) (r15 : RowHolds R15)
    {h s w u es i st mb j w'} (inv : Invariant installed h s w) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (onRow : ∃ p ∈ KillW.live ++ KillW.anchors, onSpan h (ThreadContext.capture s) p)
    (stage : KStage st mb s.RIP s.regValue (StatusFlags.ofRFLAGS s.RFLAGS).ZF (StatusFlags.ofRFLAGS s.RFLAGS).CF j)
    (mem : KMem st s j) : KNext st mb j h ⟨s, .run i, u, es⟩ := by
  cases j with
  | k0 => exact killW_ownBeforeWait source inv sel run onRow stage
  | w1 => exact killW_ownWaited source bx r15 inv sel run after onRow stage mem
  | w2 => exact killW_ownLoad inv sel run stage mem
  | w3 => exact killW_ownMarker source inv sel run onRow stage mem
  | m4 => exact killW_ownMarked source inv sel run after onRow stage mem
  | m5 => exact killW_ownTail inv sel run stage mem
  | off => exact killW_ownRejected source inv sel run onRow stage

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
