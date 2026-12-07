import ProvableZdr.Gate.Proof.Sub.SealSite.PlainKillWaited

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census WriteCensus Sub.Kept Launch CryptoBridge X86Proofs.Lift

private theorem markerNext {st mb h e} (sel : Control.selected e.after)
    (k : KStage st mb e.after.RIP e.after.regValue (StatusFlags.ofRFLAGS e.after.RFLAGS).ZF
      (StatusFlags.ofRFLAGS e.after.RFLAGS).CF .w3) (mem : KMem st e.after .w3) : KNext st mb .w3 h e :=
  KNext.sel sel fun _ => ⟨st, mb, .w3, k, mem, fun _ m => m⟩

set_option hygiene false in
local macro "read_prelude " spec:ident wr:ident : tactic => `(tactic|
  (obtain ⟨su, next, regs, same⟩ := plain_step $spec $wr (regs := [.rbp, .r13, .rdx, .rsi])
     (by decide) inv sel (ip_of ip) run
   exact markerNext su (.readCall (by rw [next.1]; decide)
     (by rw [regs .rbp (by simp)]; exact ebp) ((regs .r13 (by simp)).trans ptr)
     ((regs .rdx (by simp)).trans one) ((regs .rsi (by simp)).trans buf))
     (mem.of_same (fun a _ _ => same a))))

/-- PID 1 sets up a one-byte read into its marker slot. EINTR loops with both the collected
status and the slot address preserved. -/
theorem killW_ownMarker (source : ReachedSource) {h s w u es i st mb}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (onRow : ∃ p ∈ KillW.live ++ KillW.anchors, onSpan h (ThreadContext.capture s) p)
    (stage : KStage st mb s.RIP s.regValue (StatusFlags.ofRFLAGS s.RFLAGS).ZF (StatusFlags.ofRFLAGS s.RFLAGS).CF .w3)
    (mem : KMem st s .w3) : KNext st mb .w3 h ⟨s, .run i, u, es⟩ := by
  cases stage with
  | prep pcs ebp =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pcs
    rcases pcs with ip | ip | ip | ip
    · obtain ⟨su, next, regs, same⟩ := plain_step F4011a0P10.step4038b2 W4011a0P10.write4038b2
        (regs := [.rbp]) (by decide) inv sel (ip_of ip) run
      exact markerNext su (.prep (by rw [next.1]; decide) (by rw [regs .rbp (by simp)]; exact ebp))
        (mem.of_same (fun a _ _ => same a))
    · obtain ⟨su, next, regs, same⟩ := plain_step F4011a0P10.step4038b9 W4011a0P10.write4038b9
        (regs := [.rbp]) (by decide) inv sel (ip_of ip) run
      exact markerNext su (.prep (by rw [next.1]; decide) (by rw [regs .rbp (by simp)]; exact ebp))
        (mem.of_same (fun a _ _ => same a))
    · obtain ⟨su, next, regs⟩ := fall_at F4011a0P10.step4038bc (regs := [.rbp]) (by decide) inv sel (ip_of ip) run
      have frame := const_frame W4011a0P10.write4038bc (by decide) inv sel (ip_of ip) run
      exact markerNext su (.prep (by rw [next]; decide) (by rw [regs .rbp (by simp)]; exact ebp))
        (Word.of_bytes mem (fun k hk => frame _ (.inl (by change k < 8 at hk; change 0x447b98 + k < 0x447bb0; omega))))
    · have pc := ip_of ip
      obtain ⟨eff, su, regs, same⟩ := reg_step F4011a0P10.row4038c4 (d := .r13) (fun _ => rfl)
        W4011a0P10.write4038c4 inv sel pc run
      have addr : u.regValue .r13 = s.regValue .rsp + 0x1e0 := eff.writes
      rw [phaseRsp_eq inv.endpoint.refined.machine sel pc (.inl (by decide))] at addr
      exact markerNext su (.loop eff.rip (by rw [regs .rbp (by decide)]; exact ebp) addr)
        (mem.of_same (fun a _ _ => same a))
  | loop ip ebp ptr =>
    obtain ⟨eff, su, regs, same⟩ := reg_step F4011a0P10.row4038cc (d := .rdx) (fun _ => rfl)
      W4011a0P10.write4038cc inv sel ip run
    exact markerNext su (.loopDx (by rw [show u.RIP = 0x4038d1 from eff.rip]; decide)
      (by rw [regs .rbp (by decide)]; exact ebp) ((regs .r13 (by decide)).trans ptr) eff.writes)
      (mem.of_same (fun a _ _ => same a))
  | loopDx pcs ebp ptr one =>
    rcases List.mem_cons.mp pcs with ip | ip
    · obtain ⟨su, next, regs, same⟩ := plain_step F4011a0P10.step4038d1 W4011a0P10.write4038d1
        (regs := [.rdx, .rbp, .r13]) (by decide) inv sel (ip_of ip) run
      exact markerNext su (.loopDx (by rw [next.1]; decide) (by rw [regs .rbp (by simp)]; exact ebp)
        ((regs .r13 (by simp)).trans ptr) ((regs .rdx (by simp)).trans one)) (mem.of_same (fun a _ _ => same a))
    · obtain ⟨eff, su, regs, same⟩ := reg_step F4011a0P10.row4038d4 (d := .rsi) (fun _ => rfl)
        W4011a0P10.write4038d4 inv sel (ip_of (List.mem_singleton.mp ip)) run
      exact markerNext su (.readCall (by rw [show u.RIP = 0x4038d7 from eff.rip]; decide)
        (by rw [regs .rbp (by decide)]; exact ebp) ((regs .r13 (by decide)).trans ptr)
        ((regs .rdx (by decide)).trans one) ((show u.regValue .rsi = s.regValue .r13 from eff.writes).trans ptr))
        (mem.of_same (fun a _ _ => same a))
  | readCall pcs ebp ptr one buf =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pcs
    rcases pcs with ip | ip | ip | ip | ip | ip
    · have pc := ip_of ip
      have sp : (s.regValue .rsp).toNat = 0x4479d0 := by
        rw [phaseRsp_eq inv.endpoint.refined.machine sel pc (.inl (by decide))]; rfl
      obtain ⟨su, next, regs, same⟩ := call_step F4011a0P10.step4038d7 W4011a0P10.write4038d7
        (regs := [.rbp, .r13, .rsi, .rdx]) (by decide) inv sel pc run sp (by decide)
      exact markerNext su (.readCall (by rw [next]; decide) (by rw [regs .rbp (by simp)]; exact ebp)
        ((regs .r13 (by simp)).trans ptr) ((regs .rdx (by simp)).trans one) ((regs .rsi (by simp)).trans buf))
        (Word.of_bytes mem (fun k _ => same _ (.inr (by change 0x4479d0 ≤ 0x447b98 + k; omega))))
    · read_prelude F4000c0.step4000c0 W4000c0.write4000c0
    · read_prelude F4000c0.step4000c3 W4000c0.write4000c3
    · read_prelude F4000c0.step4000c6 W4000c0.write4000c6
    · read_prelude F4000c0.step4000c9 W4000c0.write4000c9
    · obtain ⟨entry, atPC, regs, same, only⟩ := issue_step F4000c0.step4000ce W4000c0.write4000ce
        (by decide +kernel) inv sel (ip_of ip) run
      intro v here _
      cases only v here
      exact ⟨st, mb, .w3, .readCall (by rw [atPC]; decide) (by rw [regs .rbp (by decide)]; exact ebp)
        ((regs .r13 (by decide)).trans ptr) ((regs .rdx (by decide)).trans one) ((regs .rsi (by decide)).trans buf),
        mem.of_same (fun a _ _ => same a), fun _ m => m⟩
  | intr pcs ebp ptr val =>
    rcases List.mem_cons.mp pcs with ip | ip
    · have chain := chain_of_on (site := 0x4038d7) (by decide +kernel)
          (show (ThreadContext.capture s).RIP.toNat = 0x4000d0 from ip) onRow
      obtain ⟨su, next, regs, same⟩ := ret_step source F4000c0.step4000d0 W4000c0.write4000d0
        (by decide +kernel) (regs := [.rbp,.r13,.rax]) (by decide) (by decide +kernel) inv sel (ip_of ip) run chain
      exact markerNext su (.intr (by rw [next]; decide) (by rw [regs .rbp (by simp)]; exact ebp)
        ((regs .r13 (by simp)).trans ptr) ((regs .rax (by simp)).trans val)) (mem.of_same (fun a _ _ => same a))
    · obtain ⟨eff, su, regs, same⟩ := reg_step F4011a0P10.row4038dc (d := .r8) (fun _ => rfl)
        W4011a0P10.write4038dc inv sel (ip_of (List.mem_singleton.mp ip)) run
      have z := zf_cmp (a := s.regValue .rax) (b := eintr) eff.flags
      exact markerNext su (.intrJe eff.rip (by rw [regs .rbp (by decide)]; exact ebp)
        ((regs .r13 (by decide)).trans ptr) (by simpa [val] using z)) (mem.of_same (fun a _ _ => same a))
  | intrJe ip ebp ptr flag =>
    obtain ⟨ext, gpr, flags, _, _, br⟩ := jcc8_exact_step 4 0xea inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
    obtain ⟨su, regs, _⟩ := jump_view sel ext gpr flags
    rcases br with ⟨_, next⟩ | ⟨falseFlag, _⟩
    · have same := none_frame W4011a0P10.write4038e0 inv sel ip run
      exact markerNext su (.loop next (by rw [regs .rbp]; exact ebp) ((regs .r13).trans ptr))
        (mem.of_same (fun a _ _ => same a))
    · exact Bool.noConfusion (flag.symm.trans falseFlag)

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
