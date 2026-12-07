import ProvableZdr.Gate.Proof.Sub.SealSite.PlainKillBeforeWait

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census WriteCensus Sub.Kept Launch CryptoBridge X86Proofs.Lift

/-- The wait wrapper returns the child's PID unchanged; the following comparison succeeds.
The pointer spill then protects the record address while the status is loaded. -/
theorem killW_ownWaited (source : ReachedSource) (bx : RowHolds Bx) (r15 : RowHolds R15)
    {h s w u es i st mb w'} (inv : Invariant installed h s w) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (onRow : ∃ p ∈ KillW.live ++ KillW.anchors, onSpan h (ThreadContext.capture s) p)
    (stage : KStage st mb s.RIP s.regValue (StatusFlags.ofRFLAGS s.RFLAGS).ZF (StatusFlags.ofRFLAGS s.RFLAGS).CF .w1)
    (mem : KMem st s .w1) : KNext st mb .w1 h ⟨s, .run i, u, es⟩ := by
  cases stage with
  | waited ips result =>
    rcases List.mem_cons.mp ips with ip | ip
    · have chain := chain_of_on (site := 0x403895) (by decide +kernel)
          (show (ThreadContext.capture s).RIP.toNat = 0x400272 from ip) onRow
      obtain ⟨su, nxt, keep, bytes⟩ := ret_step source F400260.step400272 W400260.write400272
        (by decide +kernel) (regs := [.rax,.r13]) (by decide) (by decide +kernel) inv sel (ip_of ip) run chain
      exact KNext.sel su fun _ => ⟨st, mb, .w1, .waited (by rw [nxt]; decide)
        ((keep .rax (by simp)).trans (result.trans (keep .r13 (by simp)).symm)),
        mem.of_same (fun a _ _ => bytes a), fun _ m => m⟩
    · have pc := ip_of (List.mem_singleton.mp ip)
      obtain ⟨eff, su, _, same⟩ := reg_step F4011a0P10.row40389a (d := .r8) (fun _ => rfl)
        W4011a0P10.write40389a inv sel pc run
      have z := zf_cmp (a := s.regValue .rax) (b := s.regValue .r13) eff.flags
      exact KNext.sel su fun _ => ⟨st, mb, .w1, .waitJne eff.rip (by simpa [result] using z),
        mem.of_same (fun a _ _ => same a), fun _ m => m⟩
  | waitJne ip flag =>
    obtain ⟨ext, gpr, flags, _, _, br⟩ := jcc32_exact_step 5 0x1f30 inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
    obtain ⟨su, _, _⟩ := jump_view sel ext gpr flags
    rcases br with ⟨taken, _⟩ | ⟨_, pc⟩
    · change (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = true at taken
      simp [flag] at taken
    · have same := none_frame W4011a0P10.write40389d inv sel ip run
      exact KNext.sel su fun _ => ⟨st, mb, .w1, .spill pc, mem.of_same (fun a _ _ => same a), fun _ m => m⟩
  | spill ip =>
    obtain ⟨su, next, mem'⟩ := killW_spill source bx r15 inv sel ip run after mem
    exact KNext.sel su fun _ => ⟨st, mb, .w2, .load next, mem', fun _ m => m⟩

/-- Loading the collected status lets the marker read reuse the same stack slot. -/
theorem killW_ownLoad {h s w u es i st mb} (inv : Invariant installed h s w) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (stage : KStage st mb s.RIP s.regValue (StatusFlags.ofRFLAGS s.RFLAGS).ZF (StatusFlags.ofRFLAGS s.RFLAGS).CF .w2)
    (mem : KMem st s .w2) : KNext st mb .w2 h ⟨s, .run i, u, es⟩ := by
  cases stage with
  | load ip =>
    obtain ⟨su, next, status, mem'⟩ := killW_load inv sel ip run mem
    exact KNext.sel su fun _ => ⟨st, mb, .w3, .prep (by rw [next]; decide) status, mem', fun _ m => m⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
