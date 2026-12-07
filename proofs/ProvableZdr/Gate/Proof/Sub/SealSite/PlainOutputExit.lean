import ProvableZdr.Gate.Proof.Sub.SealSite.PlainKillWalk
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainOutputPhase

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census WriteCensus Sub.Kept Launch CryptoBridge X86Proofs.Lift

/-- All code between the marker-count store and departure from the two output loops.
The two EOF exits and the fatal cleanup entry are outside this row. -/
def OutputWalk : Row where
  anchors := [.at 0x403902]
  live := [⟨0x40390a, 0x40398b, []⟩, memsetAt 0x40390a, sys0 0x403954,
    ⟨0x405734, 0x4057ce, []⟩, sys0 0x405781]

theorem outputWalk_closed : OutputWalk.closed = true := by decide +kernel

/-- A read result which sends its caller out of the loop. -/
def LastRead (n : BitVec 64) := n = 0 ∨ (n.msb = true ∧ n ≠ eintr)

theorem LastRead.not_intr {n} (last : LastRead n) : n ≠ eintr := by
  rcases last with rfl | ⟨_, other⟩
  · decide
  · exact other

/-- The instructions traversed by EOF and non-EINTR errors up to the exit. -/
inductive OutputExit (pc rax : BitVec 64) (flags : StatusFlags) : Prop where
  | ret (ip : pc = 0x4000d0) (result : LastRead rax)
  | cmp (ip : pc ∈ [0x403959, 0x405786]) (result : LastRead rax)
  | retry (ip : pc ∈ [0x40395d, 0x40578a]) (result : LastRead rax) (flag : flags.ZF = false)
  | check (ip : pc ∈ [0x40395f, 0x40578c]) (result : LastRead rax)
  | range (ip : pc = 0x403965) (route : rax = 0 ∨ (flags.CF = false ∧ flags.ZF = false))
  | sign (ip : pc = 0x40578f) (route : rax = 0 ∨ flags.SF = true)
  | zero (ip : pc ∈ [0x40396b, 0x405791, 0x405794, 0x405796]) (result : rax = 0)
  | dispatch (ip : pc ∈ [0x40396e, 0x405799, 0x40579c]) (flag : flags.ZF = true)

theorem OutputExit.not_issue {pc n f} (x : OutputExit pc n f) (ip : pc = 0x4000ce) : False := by
  subst pc; cases x <;> simp_all

private theorem output_caller {h v} (onRow : ∃ p ∈ OutputWalk.live ++ OutputWalk.anchors, onSpan h v p)
    (ip : v.RIP = 0x4000d0) : OutputCaller h := by
  obtain ⟨p, mem, lo, hi, chain⟩ := onRow
  change p.lo ≤ v.RIP.toNat at lo
  change v.RIP.toNat ≤ p.hi at hi
  rw [ip] at lo hi
  simp only [OutputWalk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact Or.inl chain
    | exact Or.inr chain
    | contradiction
    | (simp [Span.at, sys0, memsetAt] at lo hi)

set_option hygiene false in
local macro "out_branch " branch:ident cc:num disp:num : tactic => `(tactic|
  (obtain ⟨ext, gpr, flags, _, _, br⟩ := $branch $cc $disp inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
   obtain ⟨su, regs, fs⟩ := jump_view sel ext gpr flags
   refine ⟨su, ?_⟩
   intro onU
   rcases br with ⟨taken, nxt⟩ | ⟨fall, nxt⟩))

set_option hygiene false in
local macro "out_cmp " row:ident wr:ident next:num : tactic => `(tactic|
  (obtain ⟨eff, su, regs, _⟩ := reg_step $row (d := .r8) (fun _ => rfl) $wr inv sel ip run
   refine ⟨su, fun _ => .retry (by rw [show u.RIP = $next from eff.rip]; decide) (by rw [regs .rax (by decide)]; exact last) ?_⟩
   exact (zf_cmp (a := s.regValue .rax) (b := eintr) eff.flags).trans (beq_eq_false_iff_ne.mpr last.not_intr)))

private theorem outside {h n} {s : KernelState} (ip : s.RIP = BitVec.ofNat 64 n)
    (off : offRow (OutputWalk.live ++ OutputWalk.anchors) n = true) (bound : n < 2^64)
    (on : ∃ p ∈ OutputWalk.live ++ OutputWalk.anchors, onSpan h (ThreadContext.capture s) p) : False :=
  not_on off (by change s.RIP.toNat = n; simp [ip, Nat.mod_eq_of_lt bound]) on

/-- After EOF or a fatal read, PID 1 traverses the result checks and cannot issue a further
read inside this collection. -/
theorem outputExit_own (source : ReachedSource) {h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (onRow : ∃ p ∈ OutputWalk.live ++ OutputWalk.anchors, onSpan h (ThreadContext.capture s) p)
    (bad : OutputExit s.RIP (s.regValue .rax) (StatusFlags.ofRFLAGS s.RFLAGS)) :
    Control.selected u ∧ ((∃ p ∈ OutputWalk.live ++ OutputWalk.anchors,
      onSpan (h ++ [⟨s, .run i, u, es⟩]) (ThreadContext.capture u) p) →
        OutputExit u.RIP (u.regValue .rax) (StatusFlags.ofRFLAGS u.RFLAGS)) := by
  cases bad with
  | ret ip last =>
    obtain ⟨site, ch, loc⟩ : ∃ site, [site] <+: callSites h ∧ (site = 0x403954 ∨ site = 0x405781) := by
      rcases output_caller onRow ip with a | b
      · exact ⟨_, a, Or.inl rfl⟩
      · exact ⟨_, b, Or.inr rfl⟩
    have size : gateCallLength site = some 5 := by rcases loc with rfl | rfl <;> decide +kernel
    obtain ⟨su, next, regs, _⟩ := ret_step source F4000c0.step4000d0 W4000c0.write4000d0
      (by decide +kernel) (regs := [.rax]) (by decide) size inv sel ip run ch
    refine ⟨su, fun _ => .cmp ?_ (by rw [regs .rax (by simp)]; exact last)⟩
    rw [ip_of next]; rcases loc with rfl | rfl <;> decide
  | cmp ips last =>
    rcases List.mem_cons.mp ips with ip | ip
    · out_cmp F4011a0P10.row403959 W4011a0P10.write403959 0x40395d
    · have ip := List.mem_singleton.mp ip
      out_cmp F4011a0P18.row405786 W4011a0P18.write405786 0x40578a
  | retry ips last flag =>
    rcases List.mem_cons.mp ips with ip | ip
    · out_branch jcc8_exact_step 4 0xea
      · exact Bool.noConfusion (flag.symm.trans taken)
      · exact .check (by rw [nxt]; decide) (by rw [regs .rax]; exact last)
    · have ip := List.mem_singleton.mp ip
      out_branch jcc8_exact_step 4 0xec
      · exact Bool.noConfusion (flag.symm.trans taken)
      · exact .check (by rw [nxt]; decide) (by rw [regs .rax]; exact last)
  | check ips last =>
    rcases List.mem_cons.mp ips with ip | ip
    · obtain ⟨eff, su, regs, _⟩ := reg_step F4011a0P10.row40395f (d := .r8) (fun _ => rfl)
        W4011a0P10.write40395f inv sel ip run
      refine ⟨su, fun _ => .range eff.rip ?_⟩
      rcases last with z | ⟨neg, _⟩
      · exact .inl ((regs .rax (by decide)).trans z)
      · have high := BitVec.msb_eq_true_iff_two_mul_ge.mp neg
        have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF = decide ((s.regValue .rax).toNat < 0x400) := eff.flags.1
        exact .inr ⟨cf.trans (decide_eq_false (by omega)), (zf_cmp (a := s.regValue .rax) (b := 0x400)
          eff.flags).trans (beq_eq_false_iff_ne.mpr (fun eq => by rw [eq] at neg; contradiction))⟩
    · have ip := List.mem_singleton.mp ip
      obtain ⟨eff, su, regs, _⟩ := reg_step F4011a0P18.row40578c (d := .r8) (fun _ => rfl)
        W4011a0P18.write40578c inv sel ip run
      refine ⟨su, fun _ => .sign eff.rip ?_⟩
      rcases last with z | ⟨neg, _⟩
      · exact .inl ((regs .rax (by decide)).trans z)
      · have sf : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb := eff.flags.2.2.2.2.1
        exact .inr (by rwa [sf, BitVec.and_self])
  | range ip route =>
    out_branch jcc32_exact_step 7 0x1e68
    · exact (outside (n := 0x4057d3) nxt (by decide +kernel) (by decide) onU).elim
    · rcases route with z | ⟨cf, zf⟩
      · exact .zero (by rw [nxt]; decide) ((regs .rax).trans z)
      · change (!((StatusFlags.ofRFLAGS s.RFLAGS).CF || (StatusFlags.ofRFLAGS s.RFLAGS).ZF)) = false at fall
        simp [cf, zf] at fall
  | sign ip route =>
    out_branch jcc8_exact_step 8 0x42
    · exact (outside (n := 0x4057d3) nxt (by decide +kernel) (by decide) onU).elim
    · rcases route with z | sf
      · exact .zero (by rw [nxt]; decide) ((regs .rax).trans z)
      · exact Bool.noConfusion (sf.symm.trans fall)
  | zero ips z =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ips
    rcases ips with ip | ip | ip | ip
    · obtain ⟨eff, su, _, _⟩ := reg_step F4011a0P10.row40396b (d := .r8) (fun _ => rfl) W4011a0P10.write40396b inv sel ip run
      exact ⟨su, fun _ => .dispatch (by rw [show u.RIP = 0x40396e from eff.rip]; decide) (by rw [zf_test (a := s.regValue .rax) eff.flags, z]; decide)⟩
    · obtain ⟨su, next, regs⟩ := fall_at F4011a0P18.step405791 (regs := [.rax]) (by decide) inv sel ip run
      exact ⟨su, fun _ => .zero (by rw [next]; decide) ((regs .rax (by simp)).trans z)⟩
    · out_branch jcc8_exact_step 7 0x3d
      · exact (outside (n := 0x4057d3) nxt (by decide +kernel) (by decide) onU).elim
      · exact .zero (by rw [nxt]; decide) ((regs .rax).trans z)
    · obtain ⟨eff, su, _, _⟩ := reg_step F4011a0P18.row405796 (d := .r8) (fun _ => rfl) W4011a0P18.write405796 inv sel ip run
      exact ⟨su, fun _ => .dispatch (by rw [show u.RIP = 0x405799 from eff.rip]; decide) (by rw [zf_test (a := s.regValue .rax) eff.flags, z]; decide)⟩
  | dispatch ips flag =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ips
    rcases ips with ip | ip | ip
    · out_branch jcc32_exact_step 4 0x2376
      · exact (outside (n := 0x405cea) nxt (by decide +kernel) (by decide) onU).elim
      · exact Bool.noConfusion (flag.symm.trans fall)
    · obtain ⟨eff, su, _, _⟩ := reg_step F4011a0P18.row405799 (d := .rsi) (fun _ => rfl) W4011a0P18.write405799 inv sel ip run
      exact ⟨su, fun _ => .dispatch (by rw [show u.RIP = 0x40579c from eff.rip]; decide) (by rw [flags_of_effect eff rfl]; exact flag)⟩
    · out_branch jcc32_exact_step 4 0x54c
      · exact (outside (n := 0x405cee) nxt (by decide +kernel) (by decide) onU).elim
      · exact Bool.noConfusion (flag.symm.trans fall)

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
