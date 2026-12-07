import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPremises
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4011a0P18
import ProvableZdr.Gate.Census.Rows.F4000c0
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P10
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P18
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4000c0

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census WriteCensus Sub.Kept Launch CryptoBridge X86Proofs.Lift

/-- Both output-read continuations up to the join. A retry or a nonzero result leaves this row. -/
def ReturnToJoin : Row where
  anchors := [⟨0x4000d0, 0x4000d0, [0x403954]⟩, ⟨0x4000d0, 0x4000d0, [0x405781]⟩]
  live := [⟨0x403959, 0x40396e, []⟩, ⟨0x405786, 0x40579c, []⟩, ⟨0x405cea, 0x405cf0, []⟩]

theorem returnJoin_closed : ReturnToJoin.closed = true := by decide +kernel

private def testing : List (BitVec 64) :=
  [0x403959, 0x40395d, 0x40395f, 0x403965, 0x40396b,
   0x405786, 0x40578a, 0x40578c, 0x40578f, 0x405791, 0x405794, 0x405796]

private def exits : List (BitVec 64) := [0x403949, 0x4057d3, 0x405778, 0x403974, 0x4057a2]

private inductive NonEof (pc rax : BitVec 64) (zf : Bool) : Prop where
  | testing (atTest : pc ∈ Plain.testing) (nz : rax ≠ 0)
  | tested (pc' : pc ∈ [0x40396e, 0x405799, 0x40579c]) (flag : zf = false)
  | leftRow (exitPC : pc ∈ exits)

private theorem nonEof_step {h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (stay : ∀ v, Here s v → ReleasePC.reached v.RIP.toNat = true →
      ∃ p ∈ ReturnToJoin.live ++ ReturnToJoin.anchors, onSpan h v p)
    (bad : NonEof s.RIP (s.regValue .rax) (StatusFlags.ofRFLAGS s.RFLAGS).ZF) :
    Control.selected u ∧ NonEof u.RIP (u.regValue .rax) (StatusFlags.ofRFLAGS u.RFLAGS).ZF := by
  cases bad with
  | leftRow out =>
    have left : exits.all (fun pc => ReleasePC.reached pc.toNat &&
        (ReturnToJoin.live ++ ReturnToJoin.anchors).all (fun p => decide (pc.toNat < p.lo ∨ p.hi < pc.toNat))) = true := by decide +kernel
    obtain ⟨reach, all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp left _ out)
    obtain ⟨p, listed, lo, hi, _⟩ := stay _ (here_capture sel) reach
    exact False.elim ((of_decide_eq_true (List.all_eq_true.mp all _ listed)).elim
      (fun lt => Nat.not_lt_of_ge lo lt) (fun gt => Nat.not_lt_of_ge hi gt))
  | testing pcs nz =>
    simp only [testing, List.mem_cons, List.not_mem_nil, or_false] at pcs
    rcases pcs with ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip
    · obtain ⟨selected, next, regs, _⟩ := plain_step F4011a0P10.step403959 W4011a0P10.write403959
        (regs := [.rax]) (by decide) inv sel ip run
      exact ⟨selected, .testing (by rw [next.1]; decide) (by rw [regs .rax (by simp)]; exact nz)⟩
    · obtain ⟨selected, next, regs, _⟩ := plain_step F4011a0P10.step40395d W4011a0P10.write40395d
        (regs := [.rax]) (by decide) inv sel ip run
      rcases next.2.2.2.2 with taken | ⟨_, rflNext, fall, _⟩
      · exact ⟨selected, .leftRow (by rw [taken]; decide)⟩
      · cases rflNext
        exact ⟨selected, .testing (by rw [fall]; decide) (by rw [regs .rax (by simp)]; exact nz)⟩
    · obtain ⟨selected, next, regs, _⟩ := plain_step F4011a0P10.step40395f W4011a0P10.write40395f
        (regs := [.rax]) (by decide) inv sel ip run
      exact ⟨selected, .testing (by rw [next.1]; decide) (by rw [regs .rax (by simp)]; exact nz)⟩
    · obtain ⟨selected, next, regs, _⟩ := plain_step F4011a0P10.step403965 W4011a0P10.write403965
        (regs := [.rax]) (by decide) inv sel ip run
      rcases next.2.2.2.2 with taken | ⟨_, rflNext, fall, _⟩
      · exact ⟨selected, .leftRow (by rw [taken]; decide)⟩
      · cases rflNext
        exact ⟨selected, .testing (by rw [fall]; decide) (by rw [regs .rax (by simp)]; exact nz)⟩
    · obtain ⟨eff, selected, _, _⟩ := reg_step F4011a0P10.row40396b (d := .r8) (fun _ => rfl)
        W4011a0P10.write40396b inv sel ip run
      exact ⟨selected, .tested (by rw [show u.RIP = 0x40396e from eff.rip]; decide) ((zf_test (a := s.regValue .rax) eff.flags).trans (beq_eq_false_iff_ne.mpr nz))⟩
    · obtain ⟨selected, next, regs, _⟩ := plain_step F4011a0P18.step405786 W4011a0P18.write405786
        (regs := [.rax]) (by decide) inv sel ip run
      exact ⟨selected, .testing (by rw [next.1]; decide) (by rw [regs .rax (by simp)]; exact nz)⟩
    · obtain ⟨selected, next, regs, _⟩ := plain_step F4011a0P18.step40578a W4011a0P18.write40578a
        (regs := [.rax]) (by decide) inv sel ip run
      rcases next.2.2.2.2 with taken | ⟨_, rflNext, fall, _⟩
      · exact ⟨selected, .leftRow (by rw [taken]; decide)⟩
      · cases rflNext
        exact ⟨selected, .testing (by rw [fall]; decide) (by rw [regs .rax (by simp)]; exact nz)⟩
    · obtain ⟨selected, next, regs, _⟩ := plain_step F4011a0P18.step40578c W4011a0P18.write40578c
        (regs := [.rax]) (by decide) inv sel ip run
      exact ⟨selected, .testing (by rw [next.1]; decide) (by rw [regs .rax (by simp)]; exact nz)⟩
    · obtain ⟨selected, next, regs, _⟩ := plain_step F4011a0P18.step40578f W4011a0P18.write40578f
        (regs := [.rax]) (by decide) inv sel ip run
      rcases next.2.2.2.2 with taken | ⟨_, rflNext, fall, _⟩
      · exact ⟨selected, .leftRow (by rw [taken]; decide)⟩
      · cases rflNext
        exact ⟨selected, .testing (by rw [fall]; decide) (by rw [regs .rax (by simp)]; exact nz)⟩
    · obtain ⟨selected, next, regs, _⟩ := plain_step F4011a0P18.step405791 W4011a0P18.write405791
        (regs := [.rax]) (by decide) inv sel ip run
      exact ⟨selected, .testing (by rw [next.1]; decide) (by rw [regs .rax (by simp)]; exact nz)⟩
    · obtain ⟨selected, next, regs, _⟩ := plain_step F4011a0P18.step405794 W4011a0P18.write405794
        (regs := [.rax]) (by decide) inv sel ip run
      rcases next.2.2.2.2 with taken | ⟨_, rflNext, fall, _⟩
      · exact ⟨selected, .leftRow (by rw [taken]; decide)⟩
      · cases rflNext
        exact ⟨selected, .testing (by rw [fall]; decide) (by rw [regs .rax (by simp)]; exact nz)⟩
    · obtain ⟨eff, selected, _, _⟩ := reg_step F4011a0P18.row405796 (d := .r8) (fun _ => rfl)
        W4011a0P18.write405796 inv sel ip run
      exact ⟨selected, .tested (by rw [show u.RIP = 0x405799 from eff.rip]; decide) ((zf_test (a := s.regValue .rax) eff.flags).trans (beq_eq_false_iff_ne.mpr nz))⟩
  | tested pcs flag =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pcs
    rcases pcs with ip | ip | ip
    · obtain ⟨ext, gpr, flags, _, _, branch⟩ := jcc32_exact_step 4 0x2376 inv.endpoint.refined.machine sel ip
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
      refine ⟨(jump_view sel ext gpr flags).1, ?_⟩
      rcases branch with ⟨taken, _⟩ | ⟨_, rip⟩
      · exact Bool.noConfusion (flag.symm.trans taken)
      · apply NonEof.leftRow
        rw [rip]; decide +kernel
    · obtain ⟨eff, selected, _, _⟩ := reg_step F4011a0P18.row405799 (d := .rsi) (fun _ => rfl)
        W4011a0P18.write405799 inv sel ip run
      exact ⟨selected, .tested (by rw [show u.RIP = 0x40579c from eff.rip]; decide) (by rw [flags_of_effect eff rfl]; exact flag)⟩
    · obtain ⟨ext, gpr, flags, _, _, branch⟩ := jcc32_exact_step 4 0x54c inv.endpoint.refined.machine sel ip
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
      refine ⟨(jump_view sel ext gpr flags).1, ?_⟩
      rcases branch with ⟨taken, _⟩ | ⟨_, rip⟩
      · exact Bool.noConfusion (flag.symm.trans taken)
      · apply NonEof.leftRow
        rw [rip]; decide +kernel

/-- Phase observed at an EOF return from either output-pipe call. -/
def WaitingAtOutputReturn : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x4000d0 →
    ([0x403954] <+: callSites h ∨ [0x405781] <+: callSites h) → s.regValue .rax = 0 →
    ∃ keys j r f, W keys j r f (monAt installed h)

/-- Recover the zero read return on the branch leading to the chosen loop exit. -/
theorem eof_of_returnRow (machine : Receive.ReachedMachineInv) (source : ReachedSource) {row : Row} (holds : RowHolds row)
    (plain : row.returns = []) (quiet : quietSpans (row.live ++ row.anchors) = true)
    (inside : covers (ReturnToJoin.live ++ ReturnToJoin.anchors) (row.live ++ row.anchors) = true)
    (anchorPC : ∀ {h} {t : KernelState}, (∃ p ∈ row.anchors, onSpan h (ThreadContext.capture t) p) →
      t.RIP = 0x4000d0 ∧ ([0x403954] <+: callSites h ∨ [0x405781] <+: callSites h))
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (on : ∃ p ∈ row.live, onSpan h (ThreadContext.capture s) p) (ip : s.RIP ∈ [0x405cec,0x405cee,0x405cf0]) :
    ∃ h0 s0 w0, Invariant installed h0 s0 w0 ∧ Control.selected s0 ∧
      (∃ p ∈ row.anchors, onSpan h0 (ThreadContext.capture s0) p) ∧ s0.regValue .rax = 0 ∧
      ∀ {keys j r f}, W keys j r f (monAt installed h0) → W keys j r f (monAt installed h) := by
  have since := holds inv _ (here_capture sel) on
  obtain ⟨h0, s0, u0, i, es, _, _, ia, selected, anchor, run, ib, waiting, carry⟩ :=
    since_frame machine plain quiet inv since
  have start := anchorPC anchor
  by_cases zero : s0.regValue .rax = 0
  · exact ⟨h0,s0,_,ia,selected,anchor,zero,fun wm => waiting (waiting_run wm)⟩
  exfalso
  let bad (t : KernelState) := ∀ v, Here t v → NonEof v.RIP (v.get .rax) (StatusFlags.ofRFLAGS v.RFLAGS).ZF
  have first : bad u0 := by
    obtain ⟨site, ch, num⟩ : ∃ site, [site] <+: callSites h0 ∧ (site = 0x403954 ∨ site = 0x405781) := by
      rcases start.2 with a | b
      · exact ⟨_, a, .inl rfl⟩
      · exact ⟨_, b, .inr rfl⟩
    have size : gateCallLength site = some 5 := by rcases num with rfl | rfl <;> decide +kernel
    obtain ⟨selU, ripU, regs, _⟩ := ret_step source F4000c0.step4000d0 W4000c0.write4000d0
      (by decide +kernel) (regs := [.rax]) (by decide) size ia selected start.1 run ch
    intro v hv
    cases here_selected selU hv
    apply NonEof.testing
    · change u0.RIP ∈ testing
      rcases num with rfl | rfl
      · rw [show u0.RIP = 0x403959 from BitVec.toNat_inj.mp ripU]; decide
      · rw [show u0.RIP = 0x405786 from BitVec.toNat_inj.mp ripU]; decide
    · change u0.regValue .rax ≠ 0
      rw [regs .rax (by simp)]
      exact zero
  have last : bad s := by
    apply carry (J := bad) first
    intro h1 x wa wb before after stay old
    have step := reached_edge after.reached x (by simp)
    by_cases own : ∃ i, x.decision = .run i ∧ Control.selected x.before
    · obtain ⟨i, dec, on⟩ := own
      obtain ⟨b, d, u, es⟩ := x
      cases (show d = .run i from dec)
      obtain ⟨selU, badU⟩ := nonEof_step before on step (fun v hv hr => on_covered inside (stay v hv hr)) (old _ (here_capture on))
      intro v hv
      cases here_selected selU hv
      exact badU
    · have free := free_of_stay source (rfl : callFree (ReturnToJoin.live ++ ReturnToJoin.anchors) = true) before (fun v hv hr => on_covered inside (stay v hv hr))
      obtain ⟨back, _⟩ := peer_view source before step (fun i eq selected => own ⟨i, eq, selected⟩) free
      exact fun v hv => old v (back v hv)
  have impossible := last _ (here_capture sel)
  change NonEof s.RIP _ _ at impossible
  cases impossible with
  | testing no _ => simp [testing] at no; simp at ip; rcases ip with eq | eq | eq <;> simp_all
  | tested no _ => simp at ip; rcases ip with eq | eq | eq <;> simp_all
  | leftRow no => simp at ip; rcases ip with eq | eq | eq <;> simp_all [exits]

/-- Only an EOF return reaches the child join. Its waiting phase survives each subsequent
instruction and each intervening peer step. -/
theorem waitingAtJoin_of_outputReturn (machine : Receive.ReachedMachineInv) (source : ReachedSource)
    (returned : WaitingAtOutputReturn) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (ip : s.RIP = 0x405cf0) :
    ∃ keys j r f, W keys j r f (monAt installed h) := by
  have row : RowHolds ReturnToJoin := fun i => Row.holds_regs_src ReturnToJoin returnJoin_closed
    (fun _ mem => by simp [ReturnToJoin] at mem) rfl
    (fun _ mem => by simp [ReturnToJoin] at mem) i (source i)
  have on : ∃ p ∈ ReturnToJoin.live, onSpan h (ThreadContext.capture s) p := ⟨⟨0x405cea, 0x405cf0, []⟩, by simp [ReturnToJoin],
    by change 0x405cea ≤ s.RIP.toNat; rw [ip]; decide,
    by change s.RIP.toNat ≤ 0x405cf0; rw [ip]; decide, List.nil_prefix⟩
  have anchorPC {h0} {s0 : KernelState} (anchor : ∃ p ∈ ReturnToJoin.anchors, onSpan h0 (ThreadContext.capture s0) p) :
      s0.RIP = 0x4000d0 ∧ ([0x403954] <+: callSites h0 ∨ [0x405781] <+: callSites h0) := by
    obtain ⟨p, listed, lo, hi, chain⟩ := anchor
    simp only [ReturnToJoin, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨BitVec.toNat_inj.mp (Nat.le_antisymm hi lo), Or.inl chain⟩
    · exact ⟨BitVec.toNat_inj.mp (Nat.le_antisymm hi lo), Or.inr chain⟩
  obtain ⟨_,_,_,prior,sel0,anchor,zero,keep⟩ := eof_of_returnRow machine source row rfl (by decide +kernel)
    (by decide +kernel) anchorPC inv sel on (by rw [ip]; decide)
  obtain ⟨ret,caller⟩ := anchorPC anchor
  obtain ⟨keys,j,r,f,wm⟩ := returned prior sel0 ret caller zero
  exact ⟨keys,j,r,f,keep wm⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
