import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsWrapperResults

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

set_option maxRecDepth 100000

local instance : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0

open Lean in
local macro "wc%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Gate.Contracts.Receive.WeightsControl
    (`ProvableZdr.Gate.Proof.Receive ++ n.getId)))

open Lean Parser.Tactic in
local macro "unfold_control " n:ident loc:location : tactic =>
  `(tactic| unfold $(mkIdent (mkPrivateNameCore `ProvableZdr.Gate.Contracts.Receive.WeightsControl
    (`ProvableZdr.Gate.Proof.Receive ++ n.getId))) $loc:location)

/-- Reuse the receive proof's existing handler induction from its WEIGHTS marker. -/
private theorem carrierAt (entry : Receive.WeightsEntry) {h s w} (inv : Invariant installed h s w)
    (site : siteAt h s = .weights) : ∃ p base, (wc% SoloWeightsInv) p base h s := by
  have start {pre t v} (source : Invariant installed pre t v) (sel : Control.selected t) (pc : t.RIP = 0x400da8) :=
    (wc% siteWeights_start) entry source sel pc
      (FileAt.marker_noChild (walkGoal idleFrame readEdge_holds).2.1 source sel pc)
  rcases Receive.weights_site_origin inv site with mark | ⟨pre, first, tail, _, cut, old, mark, endClear, clear⟩
  · obtain ⟨sel, pc⟩ := Receive.weights_marker_pc mark
    obtain ⟨p, st⟩ := start inv sel pc
    exact ⟨p, _, st⟩
  · subst cut
    obtain ⟨sel, pc⟩ := Receive.weights_marker_pc mark
    obtain ⟨run, path⟩ := last_segment (e := first) inv.reached
    obtain ⟨_, after⟩ := Receive.archive_step inv (show pre ++ first :: tail = pre ++ first :: tail from rfl)
    have clear0 : enterSite first.after = none := by
      cases path with
      | nil => exact endClear
      | cons => exact clear _ List.mem_cons_self
    have site0 : siteAt pre first.before = .weights := by simp [siteAt, mark]
    obtain ⟨p, st0⟩ := start old sel pc
    have next := (wc% soloWeightsInv_step) machineInv_step mainStackPremises.liveFrames
      mainStackPremises.retAligned mainStackPremises.machine Crypto.LateCalls.gcmOpen old after site0
      run clear0 st0
    have fold : (pre ++ [first]).foldl (fun site e => (enterSite e.before).getD site) .boot = .weights := by
      simp [List.foldl_append, mark]
    have whole := (wc% soloWeightsInv_path) machineInv_step mainStackPremises.liveFrames
      mainStackPremises.retAligned mainStackPremises.machine Crypto.LateCalls.gcmOpen
      (by simpa [List.append_assoc] using inv) fold clear endClear first.after path next
    exact ⟨p, _, by simpa [List.append_assoc] using whole⟩

/-- The three error branches ruled out by the WEIGHTS length, write count and descriptor. -/
structure Guards (s : KernelState) : Prop where
  length : s.RIP = 0x401367 → condHolds 2 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  count : s.RIP = 0x403200 → condHolds 2 (StatusFlags.ofRFLAGS s.RFLAGS) = false
  descriptor : s.RIP = 0x4032ab → condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false

theorem guards (entry : Receive.WeightsEntry) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (site : siteAt h s = .weights) : Guards s := by
  obtain ⟨_, base, carrier⟩ := carrierAt entry inv site
  have hidden {task : LinuxUser.Task} {entry : SyscallEntry} (found : s.external.task? pid1 = some task)
      (phase : task.phase = .syscall entry) : False := Sub.Pid1Stack.noCarries_of_selected sel found (.inl phase)
  cases carrier with
  | prologue solo noChild mem file mon pc st =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
  | preCrypto solo noChild f_phase f_rec stk phCont recCont rbx rsp mem file mon pc st =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
    unfold_control PreCryptoState at st
    rw [ip] at st
    exact st.2.2
  | crypto solo noChild f_crypto f_phase f_rec stk phCont recCont preHist postHist callE histEq
      callInfo callPC callAfterRIP callAfterSel callRbx callR14 callR15 callR8 callR9 callRspBefore
      callRspAfter callArgs inside c r n path live jAt fdMem file mon =>
    have form := c.cert.covered live solo.current
    obtain ⟨_, site0, _⟩ := c.formBytes form
    have no := (wc% crypto_site_not_reached) ((c.active live solo.current).1.rip ▸ site0)
    change ReleasePC.reached s.RIP.toNat = false at no
    constructor <;> intro ip <;> rw [ip] at no <;> exact absurd no (by decide +kernel)
  | postCryptoFail solo noChild f_phase f_rec stk phCont recCont pc raxNz zfFalse =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
  | postCryptoOk plain solo noChild f_phase f_rec stk phCont recCont gcmOk plainSize rbx r14 rsp
      mem file mon pc st =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
  | header plain solo noChild f_phase f_rec phCont recCont jZero gcmOk plainSize mem file mon hs =>
    have range := (wc% export_header_rip) hs
    constructor <;> intro ip <;> rw [ip] at range <;> exact absurd range (by decide)
  | writeLoop plain fb solo noChild f_phase f_rec phCont recCont plainSize fbLt rbx r14 r15 mem
      file mon pc st =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
  | writePending plain fb noChild f_wr f_phase f_rec stk phCont recCont plainSize fbLt task entry
      curS found phaseS setupS procReady domNone fromIssue nr1 arg1 arg2 arg3 ctxRbx ctxR12 ctxR14
      ctxR15 ctxRsp slotBytes fdBytes plainAt jAt file mon =>
    exact (hidden found phaseS).elim
  | writePostErr solo noChild f_phase f_rec phCont recCont pc st =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
  | writePostOk plain fb n solo noChild f_phase f_rec phCont recCont plainSize fbLt nPos nLe rbx
      r12 mem file monPost pc st =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
    unfold_control WritePostOkState at st
    rw [ip] at st
    exact st.2.2.2.2.2
  | afterWriteNotLast j solo noChild f_phase f_rec stk phCont recCont jLt rbx pc st =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
  | afterWriteLast solo noChild f_phase f_rec phCont recCont lastChunk rbx file monPhase monFull
      pc st =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
    unfold_control AfterWriteLastState at st
    rw [ip] at st
    exact st.2.2.2
  | closePending noChild f_cl f_phase f_rec stk phCont recCont lastChunk task entry curS found
      phaseS setupS procReady domNone fromIssue nr3 arg1 ctxRsp slotBytes file monPhase monFull =>
    exact (hidden found phaseS).elim
  | closePost solo noChild f_cl f_phase f_rec stk phCont recCont pc rsp slot =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
  | phaseDone solo noChild f_phase f_rec stk phCont recCont pc =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
  | recordDone solo noChild f_rec stk recCont pc =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
  | wipe solo noChild f_wipe f_rec stk wipeCont recCont pc =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))
  | mainDone solo noChild stk pc =>
    constructor <;> intro ip <;> try (rw [ip] at pc; exact absurd pc (by decide))

/-- A live WEIGHTS caller frame fixes the site at any selected handler or wrapper PC. -/
theorem siteOfCaller {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (frame : 0x400dbe ∈ callSites h) (away : s.RIP.toNat ≠ 0x400083) : siteAt h s = .weights := by
  obtain ⟨f, mem, pc⟩ := List.mem_map.mp frame
  rcases (Sub.WeightsArm.winv_of_inv inv).frame f mem pc with site | ⟨_, stopped⟩
  · exact site
  · exact (away (stopped _ (here_capture sel))).elim

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
