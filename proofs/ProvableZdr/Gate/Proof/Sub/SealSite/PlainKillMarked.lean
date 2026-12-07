import ProvableZdr.Gate.Proof.Sub.SealSite.PlainKillMarker

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census WriteCensus Sub.Kept Launch CryptoBridge X86Proofs.Lift

private theorem keepLevel {st mb j h e} (sel : Control.selected e.after)
    (k : KStage st mb e.after.RIP e.after.regValue (StatusFlags.ofRFLAGS e.after.RFLAGS).ZF
      (StatusFlags.ofRFLAGS e.after.RFLAGS).CF j) (mem : KMem st e.after j) : KNext st mb j h e :=
  KNext.sel sel fun _ => ⟨st, mb, j, k, mem, fun _ m => m⟩

/-- A successful marker read returns its actual byte count, passes both comparisons and
stores the low 32 bits of the collected wait status. -/
theorem killW_ownMarked (source : ReachedSource) {h s w u es i st mb w'}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w')
    (onRow : ∃ p ∈ KillW.live ++ KillW.anchors, onSpan h (ThreadContext.capture s) p)
    (stage : KStage st mb s.RIP s.regValue (StatusFlags.ofRFLAGS s.RFLAGS).ZF (StatusFlags.ofRFLAGS s.RFLAGS).CF .m4)
    (mem : KMem st s .m4) : KNext st mb .m4 h ⟨s, .run i, u, es⟩ := by
  cases stage with
  | marked pcs ebp val size =>
    rcases List.mem_cons.mp pcs with ip | ip
    · have chain := chain_of_on (site := 0x4038d7) (by decide +kernel)
          (show (ThreadContext.capture s).RIP.toNat = 0x4000d0 from ip) onRow
      obtain ⟨su, next, regs, same⟩ := ret_step source F4000c0.step4000d0 W4000c0.write4000d0
        (by decide +kernel) (regs := [.rbp,.rax]) (by decide) (by decide +kernel) inv sel (ip_of ip) run chain
      exact keepLevel su (.marked (by rw [next]; decide) (by rw [regs .rbp (by simp)]; exact ebp)
        (by rw [regs .rax (by simp)]; exact val) size) (mem.of_same (fun a _ _ => same a))
    · obtain ⟨eff, su, regs, same⟩ := reg_step F4011a0P10.row4038dc (d := .r8) (fun _ => rfl)
        W4011a0P10.write4038dc inv sel (ip_of (List.mem_singleton.mp ip)) run
      have z := zf_cmp (a := s.regValue .rax) (b := eintr) eff.flags
      have ne : s.regValue .rax ≠ eintr := by
        intro eq
        rw [eq] at val
        change 18446744073709551612 = mb.size at val
        omega
      exact keepLevel su (.markedJe eff.rip (by rw [regs .rbp (by decide)]; exact ebp)
        (by rw [regs .rax (by decide)]; exact val) size (z.trans (beq_eq_false_iff_ne.mpr ne)))
        (mem.of_same (fun a _ _ => same a))
  | markedJe ip ebp val size flag =>
    obtain ⟨ext, gpr, flags, _, _, br⟩ := jcc8_exact_step 4 0xea inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
    obtain ⟨su, regs, _⟩ := jump_view sel ext gpr flags
    rcases br with ⟨opposed, _⟩ | ⟨_, next⟩
    · exact Bool.noConfusion (flag.symm.trans opposed)
    · have same := none_frame W4011a0P10.write4038e0 inv sel ip run
      exact keepLevel su (.markedCmp next (by rw [regs .rbp]; exact ebp) (by rw [regs .rax]; exact val) size)
        (mem.of_same (fun a _ _ => same a))
  | markedCmp ip ebp val size =>
    obtain ⟨eff, su, regs, same⟩ := reg_step F4011a0P10.row4038e2 (d := .r8) (fun _ => rfl)
      W4011a0P10.write4038e2 inv sel ip run
    have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .rax).toNat < 2) := eff.flags.1
    exact keepLevel su (.markedJae eff.rip (by rw [regs .rbp (by decide)]; exact ebp)
      (by rw [regs .rax (by decide)]; exact val) size (cf.trans (decide_eq_true (by omega))))
      (mem.of_same (fun a _ _ => same a))
  | markedJae ip ebp val size flag =>
    obtain ⟨ext, gpr, flags, _, _, br⟩ := jcc32_exact_step 3 0x1ee7 inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
    obtain ⟨su, regs, _⟩ := jump_view sel ext gpr flags
    rcases br with ⟨opposed, _⟩ | ⟨_, next⟩
    · change (!(StatusFlags.ofRFLAGS s.RFLAGS).CF) = true at opposed
      simp [flag] at opposed
    · have same := none_frame W4011a0P10.write4038e6 inv sel ip run
      exact keepLevel su (.status next (by rw [regs .rbp]; exact ebp) (by rw [regs .rax]; exact val) size)
        (mem.of_same (fun a _ _ => same a))
  | status ip ebp val size =>
    obtain ⟨su, next, regs⟩ := fall_at F4011a0P10.step4038ec (regs := [.rax]) (by decide) inv sel ip run
    obtain ⟨eff, _⟩ := F4011a0P10.row4038ec.step inv.endpoint.refined.machine sel ip run
    have stored : memLoad u.external (s.regValue .rsp + 0xf4) 32 = (s.regValue .rbp).setWidth 32 := eff.writes
    rw [phaseRsp_eq inv.endpoint.refined.machine sel ip (.inl (by decide)), ebp] at stored
    have frame := const_frame W4011a0P10.write4038ec (by decide) inv sel ip run
    refine KNext.sel su fun _ => ⟨st, mb, .m5, .tail (by rw [next]; decide)
      (by rw [regs .rax (by simp)]; exact val) size, ⟨?_, ?_⟩, fun _ m => m⟩
    · exact Word.of_bytes mem (fun k _ => frame _ (.inr (by change 0x447ac4 + 4 ≤ 0x447b98 + k; omega)))
    · exact Word.stored after.endpoint.refined.machine su stored (by decide) (by decide)

set_option hygiene false in
local macro "finish_at " spec:ident wr:ident : tactic => `(tactic|
  (obtain ⟨su, next, regs, same⟩ := plain_step $spec $wr (regs := [.rax]) (by decide) inv sel (ip_of ip) run
   exact keepLevel su (.tail (by rw [next.1]; decide) (by rw [regs .rax (by simp)]; exact val) size)
     (mem.of_same (fun a _ _ => same a))))

/-- Both saved words and the marker count are available at the instruction that stores the count. -/
theorem killW_ownTail {h s w u es i st mb} (inv : Invariant installed h s w) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (stage : KStage st mb s.RIP s.regValue (StatusFlags.ofRFLAGS s.RFLAGS).ZF (StatusFlags.ofRFLAGS s.RFLAGS).CF .m5)
    (mem : KMem st s .m5) : KNext st mb .m5 h ⟨s, .run i, u, es⟩ := by
  cases stage with
  | tail pcs val size =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pcs
    rcases pcs with ip | ip | ip | ip
    · finish_at F4011a0P10.step4038f3 W4011a0P10.write4038f3
    · finish_at F4011a0P10.step4038fb W4011a0P10.write4038fb
    · finish_at F4011a0P10.step403900 W4011a0P10.write403900
    · obtain ⟨su, next, _⟩ := fall_at F4011a0P10.step403902 (regs := []) (by decide) inv sel (ip_of ip) run
      exact KNext.sel su fun _ => ⟨st, mb, .off, .done next, trivial, fun _ _ => trivial⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
