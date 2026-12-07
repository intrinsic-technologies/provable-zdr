import ProvableZdr.Gate.Proof.Pid1Prov.Sleep
import ProvableZdr.Gate.Proof.Pid1Prov.IssueComplete
import ProvableZdr.Gate.Census.Rows.F4011a0P09
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface

/-! # Slice C: `SleepSite`, the static part and the issue

The row `sleepRbp`, the argument setup at the issue (`issue_args_src`, at a state with source
facts) and the stack from the issue to the saved state (`stack_of_interval`), from
`SleepSite.lean`. This part does not import the history induction; `SleepSite.lean` keeps the
premises and `sleepSite_of` on the main proof's facts, `SleepSiteSrc.lean` has `sleepSite_at`. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov
open Sub.Kept Sub.Pid1OpenSites.Launch

namespace SleepSiteProof

/-! ## The row -/

/-- From the `lea rbp, [rsp+0x160]` at 0x403837 through the EINTR loop and the wrapper, `rbp` is
kept. -/
def sleepRbp : Row where
  anchors := [⟨0x403837, 0x403837, []⟩]
  live := [⟨0x40383f, 0x403852, []⟩, ⟨0x400330, 0x40034b, [0x403849]⟩]
  regs := [.rbp]

theorem sleepRbp_closed : sleepRbp.closed = true := by decide +kernel

theorem sleepRbp_holds_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    sleepRbp.Holds h s :=
  Row.holds_regs_src _ sleepRbp_closed (fun _ mem => nomatch mem) rfl (fun _ mem => nomatch mem) inv
    src

/-! ## Tools -/

-- Copy of `captureGet`, `edge_step` and `anchor_pc` (`Sub/ChildAssembly/WaitSite.lean`).
private theorem captureGet (s : KernelState) (r : X86.Syntax.Reg) :
    (ThreadContext.capture s).get r = s.regValue r := by
  cases r <;> rfl

private theorem edge_step {h : List Edge} {s : KernelState} (reached : Reached installed h s) :
    ∀ e ∈ h, Engine.step P e.before e.decision = .next e.after e.events := by
  induction reached with
  | boot => simp
  | @snoc pre state d u es _ accepted previous =>
    intro e mem
    rcases List.mem_append.mp mem with early | final
    · exact previous e early
    · obtain rfl := List.mem_singleton.mp final
      exact accepted

private theorem anchor_pc {r : Row} {h0 : List Edge} {e0 : Edge} {pc : Nat}
    (anchors : r.anchors = [⟨pc, pc, []⟩]) (returns : r.returns = []) (anch : r.Anchored h0 e0) :
    e0.before.RIP.toNat = pc := by
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · rw [anchors, List.mem_singleton] at mem
    subst mem
    exact Nat.le_antisymm hi lo
  · rw [returns] at mem
    cases mem

-- Copied from Census/Prov/ClockReadChecks.lean (`phaseRsp`, private there).
private theorem phaseRsp {h s w} (inv : Invariant installed h s w) (on : Control.selected s)
    (lo : 0x4011b1 ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (inv.endpoint.refined.machine.dispatcher.stack _
    (Control.activeContext on.1 on.2) (.inl (show 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4 from
      ⟨lo, hi⟩)))

-- Copied from Pid1Prov/Sleep.lean (the 0x403849 block of `sleepBlocks`, `xorZero`, `certified`).
private def launchSetup : Nat × List Census.Prov.Instruction :=
  (0x403849, [⟨0x40383f, 0x403844, .rdi, .immediate 1⟩, ⟨0x403844, 0x403847, .rsi, .copy .rbp⟩,
    ⟨0x403847, 0x403849, .rdx, .immediate 0⟩])

private theorem xorZero {x y : BitVec 64} {s : KernelState}
    (eq : y = ((x.setWidth 32 ^^^ x.setWidth 32).setWidth 64)) :
    y = (RegisterSource.immediate 0).value s := by
  rw [eq, BitVec.xor_self]
  rfl

private theorem launchCertified : ∀ op ∈ launchSetup.2, op.Certified := by
  intro op mem
  simp only [launchSetup, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P09.row40383f .rdi (.immediate 1) (fun _ _ _ ef => ef.writes),
      F4011a0P09.step40383f⟩
  · exact ⟨assignFast F4011a0P09.row403844 .rsi (.copy .rbp) (fun _ _ _ ef => ef.writes),
      F4011a0P09.step403844⟩
  · exact ⟨assignFast F4011a0P09.row403847 .rdx (.immediate 0)
      (fun s _ _ ef => xorZero (x := s.regValue .rdx) ef.writes), F4011a0P09.step403847⟩

private theorem launchProtected : ProtectedSetup launchSetup := by decide +kernel

private theorem launchModes :
    (launchSetup.2.foldl (fun rs op => op.apply rs) OperandValue.input) .rdi = .literal 1 ∧
    (launchSetup.2.foldl (fun rs op => op.apply rs) OperandValue.input) .rsi = .input .rbp ∧
    (launchSetup.2.foldl (fun rs op => op.apply rs) OperandValue.input) .rbp = .input .rbp := by
  decide +kernel

private theorem wrapperModes :
    (Wrappers.pre400349.foldl (fun rs op => op.apply rs) OperandValue.input) .rdi = .literal 1 ∧
    (Wrappers.pre400349.foldl (fun rs op => op.apply rs) OperandValue.input) .rsi = .input .rdi ∧
    (Wrappers.pre400349.foldl (fun rs op => op.apply rs) OperandValue.input) .rdx = .input .rsi ∧
    (Wrappers.pre400349.foldl (fun rs op => op.apply rs) OperandValue.input) .rbp = .input .rbp := by
  decide +kernel

private theorem lea403837 : Assigns 0x403837 .rbp (.stack 0x160) :=
  assignFast F4011a0P09.row403837 .rbp (.stack 0x160) (fun _ _ _ ef => ef.writes)

private theorem sleep_keeps : gateKeepsFrames 0x400349 = true := by decide +kernel

/-! ## At the issue -/

/-- At PID 1's SYSCALL 0x400349 under a caller other than 0x400951 and 0x400f56, the caller is
0x403849 and the arguments are CLOCK_MONOTONIC, TIMER_ABSTIME and 0x447b30. -/
theorem issue_args_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400349)
    (notOther : ¬ [0x400951] <+: callSites h ∧ ¬ [0x400f56] <+: callSites h) :
    [0x403849] <+: callSites h ∧ s.regValue .rdi = 1 ∧ s.regValue .rsi = 1 ∧
      s.regValue .rdx = 0x447b30 := by
  have past : PriorTransfers h := src.extra.transfers
  have archive : FrameArchive h := Pid1Prov.sourceFrameArchive src
  have machines : ∀ e ∈ h, MachineInv e.before := fun e mem => by
    obtain ⟨p, t, cut⟩ := List.append_of_mem mem
    exact (archive p e t cut).1
  obtain ⟨start, ⟨f, head, _, site, _, keep⟩, values⟩ :=
    callerAtIssue (b := (0x400349, Wrappers.pre400349)) (by decide +kernel) (by decide) inv past
      machines on (by rw [pc]; rfl)
  have callers : gateDirectSources (wrapperEntryPC (0x400349, Wrappers.pre400349)).toNat =
      [0x400951, 0x400f56, 0x403849] := by decide +kernel
  rw [callers] at site
  have top : [f.edge.before.RIP.toNat] <+: callSites h := by
    unfold callSites
    cases cs : callStack h with
    | nil => rw [cs] at head; cases head
    | cons g tail =>
      rw [cs] at head
      cases Option.some.inj head
      exact ⟨tail.map fun f => f.edge.before.RIP.toNat, by simp⟩
  have ip : f.edge.before.RIP.toNat = 0x403849 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at site
    rcases site with e | e | e
    · exact absurd (e ▸ top) notOther.1
    · exact absurd (e ▸ top) notOther.2
    · exact e
  have chain : [0x403849] <+: callSites h := ip ▸ top
  -- the caller's setup at its CALL
  obtain ⟨_, _, prior, earlier, frame, selected⟩ :=
    callerArchive inv past machines (List.mem_of_head? head)
  obtain ⟨_, _, start', _, _, regs⟩ :=
    registersFromSetup launchProtected launchCertified prior earlier frame selected ip
  obtain ⟨mdi, msi, mbp⟩ := launchModes
  obtain ⟨wdi, wsi, wdx, wbp⟩ := wrapperModes
  have callRdi := regs .rdi
  have callRsi := regs .rsi
  have callRbp := regs .rbp
  rw [mdi] at callRdi
  rw [msi] at callRsi
  rw [mbp] at callRbp
  have issueRdi := values .rdi
  have issueRsi := values .rsi
  have issueRdx := values .rdx
  have issueRbp := values .rbp
  rw [wdi] at issueRdi
  rw [wsi] at issueRsi
  rw [wdx] at issueRdx
  rw [wbp] at issueRbp
  have kdi := keep .rdi (by decide)
  have ksi := keep .rsi (by decide)
  have kbp := keep .rbp (by decide)
  -- `rbp` from the row
  obtain ⟨h0, e0, w0, rest, i, split, inv0, dec, sel0, anch, rowRegs, _, _, _⟩ :=
    sleepRbp_holds_src inv src (ThreadContext.capture s) (.inl (Control.activeContext on.1 on.2))
      ⟨⟨0x400330, 0x40034b, [0x403849]⟩, by simp [sleepRbp],
        show 0x400330 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x40034b ∧ _ from
          ⟨by rw [pc]; decide, by rw [pc]; decide, chain⟩⟩
  have at0 : e0.before.RIP.toNat = 0x403837 := anchor_pc rfl rfl anch
  have pc0 : e0.before.RIP = 0x403837 := BitVec.eq_of_toNat_eq at0
  have step0 : Engine.step P e0.before (.run i) = .next e0.after e0.events :=
    dec ▸ edge_step inv.reached e0 (by rw [split]; simp)
  have lea := lea403837 inv0.endpoint.refined.machine sel0 pc0 step0 .rbp
  have rsp0 := phaseRsp inv0 sel0 (by rw [at0]; decide) (by rw [at0]; decide)
  have kept := rowRegs .rbp (by simp [sleepRbp])
  rw [captureGet] at kept
  have rbpS : s.regValue .rbp = 0x447b30 := by
    rw [kept, lea, ite_eq_left rfl]
    simp only [RegisterSource.value, rsp0]
    rfl
  refine ⟨chain, issueRdi, ?_, ?_⟩
  · rw [issueRsi]
    exact kdi.trans callRdi
  · rw [issueRdx]
    change start.get .rsi = _
    rw [ksi, callRsi, ← callRbp, ← kbp]
    change start.get .rbp = _
    rw [← rbpS]
    exact issueRbp.symm

/-! ## From the saved entry to the issue -/

/-- PID 1's call stack does not move from the issue of a saved call to the saved state: the
SYSCALL keeps the frames and every later edge is not a PID-1 instruction. -/
theorem stack_of_interval {h pre first rest entry} (span : Contracts.Reply.EntryInterval h entry pre first rest)
    (atSleep : first.before.RIP = 0x400349) : callSites h = callSites pre := by
  have keeps : ∀ x ∈ rest, stackChange x = .keep := by
    intro x mem
    cases pi : parentInstruction x with
    | none => exact Coverage.stackChange_of_peer pi
    | some a =>
      exfalso
      obtain ⟨_, _, sel, _⟩ := parentInstruction_source pi
      obtain ⟨t, hit, ph⟩ := (span.continuous x mem).1
      have user := sel.2
      rcases ph with ph | ⟨_, ph⟩ <;> simp [hit, ph, Task.Phase.isUser] at user
  have suffix (start : List Edge) (tail : List Edge) (quiet : ∀ e ∈ tail, stackChange e = .keep) :
      callStack (start ++ tail) = callStack start := by
    induction tail generalizing start with
    | nil => simp
    | cons e rest ih =>
      rw [show start ++ e :: rest = (start ++ [e]) ++ rest by simp,
        ih _ (fun x mem => quiet x (List.mem_cons_of_mem _ mem)), callStack_snoc,
        quiet e List.mem_cons_self]
      rfl
  have firstKeeps : stackChange first = .keep :=
    stackChange_of_keepPC (by rw [atSleep]; exact sleep_keeps)
  unfold callSites
  rw [span.split, show pre ++ first :: rest = (pre ++ [first]) ++ rest by simp, suffix _ _ keeps,
    callStack_snoc, firstKeeps]
  rfl

end SleepSiteProof

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
