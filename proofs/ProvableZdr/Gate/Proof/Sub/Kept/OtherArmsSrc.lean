import ProvableZdr.Gate.Proof.Sub.Kept.OtherArmsCore
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Contracts.CallSetup.PhaseJoin
import ProvableZdr.Gate.Contracts.CallSetup.PhaseSessionMachine

/-! # PID 1 never runs `gate_phase`'s other arms under the REP caller, from the source facts

`OtherArms.lean` proves the seven `never_*` (`Never (Span.at pc [0x400020, 0x400eca])`) with
the history induction's transfer coverage and machine invariants (`reply_ja_taken`,
`reply_je_taken`). Here the same chain runs on the source facts of one state: the history's
transfers (`SourceFacts.extra.transfers`) and the machine invariants of its earlier states
(`SourceFacts.past`). The results are `NeverSrc` (`never_*_src`), for rows whose dead spans are
these jumps and which hold through `Row.holds_srcN` (`raxExit`, `aesRet`, `sendRow`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Census CallSetup CryptoBridge

namespace Sub.Kept

/-- The machine invariants of the earlier states, from the source facts. -/
theorem machine_of_src {h s} (src : SourceFacts h s) : ∀ x ∈ h, MachineInv x.before := by
  intro x mem
  obtain ⟨p, t, eq⟩ := List.append_of_mem mem
  exact (src_prefix src eq).machine

/-! ## The dispatcher's two branches -/

set_option maxRecDepth 8192 in
/-- `phase_trace_history` (`OtherArms.lean`) from the history's transfers and the machine
invariants of its earlier states. -/
theorem phase_trace_history_on {h s w} (transfers : PriorTransfers h)
    (machine : ∀ x ∈ h, MachineInv x.before)
    (pcs : List (BitVec 64)) (firstPC : pcs = 0x4011a0 :: pcs.tail)
    (keeps : ∀ addr ∈ pcs, gateKeepsFrames addr.toNat = true)
    (inv : Invariant installed h s w)
    (history : ∃ past dispatch, h = past ++ dispatch ∧ dispatch.filterMap parentInstruction = pcs ∧
      ∀ e ∈ dispatch, ∃ addr, parentAt e.before addr) :
    ∃ (site : CallSetup.PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction =
        ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
          pcs ∧
      (∀ x ∈ body, ∃ addr, parentAt x.before addr) ∧
      [0x400025,(site.callPC + 5).toNat] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  obtain ⟨past,dispatch,split,trace,visible⟩ := history
  have consTrace : dispatch.filterMap parentInstruction =
      0x4011a0 :: pcs.tail := trace.trans firstPC
  obtain ⟨idle,e,rest,parts,_,first,later⟩ := List.filterMap_eq_cons_iff.mp consTrace
  have cut : h = (past ++ idle) ++ e :: rest := by rw [split,parts,List.append_assoc]
  have dst := cut ▸ inv
  obtain ⟨v,archive⟩ := dst.prefix (past ++ idle).length e (by simp)
  have src : Invariant installed (past ++ idle) e.before v := by
    simpa only [List.take_append_of_le_length (Nat.le_refl _),List.take_length] using archive
  obtain ⟨_,_,on,atEntry⟩ := parentInstruction_source first
  have tPre : PriorTransfers (past ++ idle) := by
    rw [cut] at transfers; exact PriorTransfers.prefix transfers
  have mPre : ∀ x ∈ past ++ idle, MachineInv x.before := fun x m =>
    machine x (by rw [cut]; exact List.mem_append_left _ m)
  obtain ⟨site,pre,mainBody,mainCut,mainTrace,mainVisible⟩ :=
    (gate_phase_session_history_on tPre src ⟨_,Control.activeContext on.1 on.2,atEntry⟩).resolve_right
      (Receive.phaseEntryVisible_on mPre src)
  have joined : h = pre ++ (mainBody ++ e :: rest) := by rw [cut,mainCut,List.append_assoc]
  have recorded : (mainBody ++ e :: rest).filterMap parentInstruction =
      ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
        pcs := by
    rw [List.filterMap_append,mainTrace,List.filterMap_cons,first,later]
    exact congrArg (_ ++ ·) firstPC.symm
  refine ⟨site,pre,mainBody ++ e :: rest,joined,recorded,?_,?_⟩
  · intro x mem
    exact (List.mem_append.mp mem).elim (mainVisible x)
      (fun inBody => visible x (parts ▸ List.mem_append_right idle inBody))
  · rw [joined]
    apply phase_caller_frames_of_trace site (pcs) (joined ▸ inv) recorded
    exact keeps

/-- `reply_ja_history` from the history's transfers and earlier machine invariants. -/
theorem reply_ja_history_on {h s w} (transfers : PriorTransfers h) (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4011ba) :
    ∃ (site : CallSetup.PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction =
        ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
          (List.range 10).map replyGuardPath.pc ∧
      (∀ x ∈ body, ∃ addr, parentAt x.before addr) ∧
      [0x400025,(site.callPC + 5).toNat] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  let pcs := (List.range 10).map replyGuardPath.pc
  have keeps : ∀ addr ∈ pcs, gateKeepsFrames addr.toNat = true :=
    List.all_eq_true.mp (by decide +kernel)
  apply phase_trace_history_on transfers machine pcs rfl keeps inv
  have away : ∀ j : Fin 10, replyGuardPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  exact noExceptional_visible_history (p := replyGuardPath)
    (transfers.noExceptional inv (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)) inv
    (fun n lt => away ⟨n,lt⟩) (k := 10) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩

/-- Copy of `ReadySealHistory.ready_jump_away` (private there). -/
private theorem ready_jump_away {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x4012a8)
    (step : Engine.step P s (.run i) = .next u es) : ¬ parentAt u 0x4012ad := by
  have mem : ((0x4012a8 : BitVec 64),JumpForm.jmp32 0x4530) ∈ Receive.reqEndJumps := by simp [Receive.reqEndJumps]
  obtain ⟨on,_,_,jump | ⟨no,_⟩⟩ := Receive.reqEnd_jump_step mem inv.endpoint.refined.machine sel pc step
  · rintro ⟨ctx,found,atPC⟩
    cases Option.some.inj ((Control.activeContext on.1 on.2).symm.trans found)
    have next : u.RIP = 0x4057dd := jump
    change u.RIP = 0x4012ad at atPC
    rw [next] at atPC
    contradiction
  · cases no

set_option maxRecDepth 8192 in
/-- `ReadySealHistory.ready_seal_incoming` (private there) from the history's transfers and
earlier machine invariants (`seal_trace_incoming_on`). -/
theorem ready_seal_incoming_on {h s w} (transfers : PriorTransfers h)
    (machine : ∀ x ∈ h, MachineInv x.before) (inv : Invariant installed h s w) :
    ¬ ExceptionalIncoming h readySealPath := by
  let prev (j : Fin 27) := if j.val = 10 then 0x4012a8 else (readySealPath.pc j.val).toNat
  refine seal_trace_incoming_on readySealPath prev (by unfold SealTraceRows; decide +kernel) ?_
    transfers machine inv
  intro j h s w i u es inv sel before step arrived
  by_cases special : j.val = 10
  · have wrong : s.RIP = 0x4012a8 := BitVec.toNat_inj.mp (by simpa [prev,special] using before)
    have target : readySealPath.pc (j.val+1) = 0x4012ad := by rw [special]; rfl
    exact (ready_jump_away inv sel wrong step (target ▸ arrived)).elim
  · exact BitVec.toNat_inj.mp (by simpa [prev,special] using before)

/-- `reply_guard_caller_history` from the history's transfers and earlier machine invariants. -/
theorem reply_guard_caller_history_on {h s w} (transfers : PriorTransfers h)
    (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4012b3) :
    ∃ (site : PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction =
        ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
          (List.range 12).map readySealPath.pc ∧
      (∀ x ∈ body, ∃ addr, parentAt x.before addr) ∧
      [0x400025,(site.callPC + 5).toNat] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  let pcs := (List.range 12).map readySealPath.pc
  have keeps : ∀ addr ∈ pcs, gateKeepsFrames addr.toNat = true :=
    List.all_eq_true.mp (by decide +kernel)
  apply phase_trace_history_on transfers machine pcs rfl keeps inv
  have away : ∀ j : Fin 27, readySealPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  exact noExceptional_visible_history (p := readySealPath) (ready_seal_incoming_on transfers machine inv)
    inv (fun n lt => away ⟨n,lt⟩) (k := 12) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩

/-- `reply_ja_taken` at a state with source facts. -/
theorem reply_ja_taken_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4011ba) (chain : [0x400020, 0x400eca] <+: callSites h) :
    condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by
  obtain ⟨site, pre, body, split, recorded, _, frames⟩ :=
    reply_ja_history_on src.extra.transfers (machine_of_src src) inv sel pc
  have eq := reply_site chain frames
  subst eq
  exact (reply_context_on ((List.range 10).map replyGuardPath.pc) 19 (by omega) rfl
    (by decide +kernel) (machine_of_src src) inv sel split recorded).2

/-- `reply_je_taken` at a state with source facts. -/
theorem reply_je_taken_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4012b3) (chain : [0x400020, 0x400eca] <+: callSites h) :
    condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by
  obtain ⟨site, pre, body, split, recorded, _, frames⟩ :=
    reply_guard_caller_history_on src.extra.transfers (machine_of_src src) inv sel pc
  have eq := reply_site chain frames
  subst eq
  exact reply_context_on ((List.range 12).map readySealPath.pc) 21 (by omega) rfl
    (by decide +kernel) (machine_of_src src) inv sel split recorded

/-! ## PID 1 is never on the other arms -/

/-- `otherArms_never` at a state with source facts. PID 1 is never on row `otherArms`: its last anchor step was the JA or the JE, both taken
under the chain, to `0x4012ad` or `0x402bdf`, off the row. -/
theorem otherArms_never_src {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) :
    ¬ ∃ p ∈ otherArms.live, onSpan h ctx p := by
  intro on
  have holds := Row.holds_regs_src otherArms otherArms_closed (by simp [otherArms]) rfl
    (by simp [otherArms]) inv src
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, _, _, stay, _⟩ := holds ctx here on
  have anch' : ∃ p ∈ otherArms.anchors, onSpan h0 (Machine.ThreadContext.capture e0.before) p := by
    rcases anch with a | ⟨p, pm, _⟩
    · exact a.2
    · simp [otherArms] at pm
  obtain ⟨p, pm, lo, hi, chain⟩ := anch'
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  have step0 := (after_edge reach).1
  have src0 : SourceFacts h0 e0.before := src_prefix src hEq
  rw [dec] at step0
  have m0 := inv0.endpoint.refined.machine
  simp only [otherArms, List.mem_cons, List.not_mem_nil, or_false] at pm
  rcases pm with rfl | rfl
  · have ip0 : e0.before.RIP = 0x4011ba := by
      apply BitVec.eq_of_toNat_eq
      change _ ≤ (Machine.ThreadContext.capture e0.before).RIP.toNat at lo
      change (Machine.ThreadContext.capture e0.before).RIP.toNat ≤ _ at hi
      exact Nat.le_antisymm hi lo
    have flag := reply_ja_taken_src inv0 src0 sel0 ip0 chain
    obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact (.jcc32 7 0xed) m0 sel0
      (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) step0
    change e0.after.RIP = (if condHolds 7 (StatusFlags.ofRFLAGS e0.before.RFLAGS) then
      (JumpForm.jcc32 7 0xed).target e0.before.RIP
      else BitVec.add e0.before.RIP (BitVec.ofNat 64 6)) at dest
    rw [flag, ip0] at dest
    have dest' : e0.after.RIP = 0x4012ad := dest.trans (by decide +kernel)
    have selU : Control.selected e0.after :=
      Receive.selected_of_tables sel0 (by unfold KernelTables; rw [ext])
    obtain ⟨g, p, pm, pon⟩ :=
      after_anchor_on inv here on hEq stay selU (by rw [dest']; decide +kernel)
    exact not_on_of_all (L := otherArms.live ++ otherArms.anchors) (pc := 0x4012ad) (by decide)
      (by show e0.after.RIP.toNat = _; rw [dest']; rfl) ⟨p, pm, pon⟩
  · have ip0 : e0.before.RIP = 0x4012b3 := by
      apply BitVec.eq_of_toNat_eq
      change _ ≤ (Machine.ThreadContext.capture e0.before).RIP.toNat at lo
      change (Machine.ThreadContext.capture e0.before).RIP.toNat ≤ _ at hi
      exact Nat.le_antisymm hi lo
    have flag := reply_je_taken_src inv0 src0 sel0 ip0 chain
    obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact (.jcc32 4 0x1926) m0 sel0
      (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) step0
    change e0.after.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS e0.before.RFLAGS) then
      (JumpForm.jcc32 4 0x1926).target e0.before.RIP
      else BitVec.add e0.before.RIP (BitVec.ofNat 64 6)) at dest
    rw [flag, ip0] at dest
    have dest' : e0.after.RIP = 0x402bdf := dest.trans (by decide +kernel)
    have selU : Control.selected e0.after :=
      Receive.selected_of_tables sel0 (by unfold KernelTables; rw [ext])
    obtain ⟨g, p, pm, pon⟩ :=
      after_anchor_on inv here on hEq stay selU (by rw [dest']; decide +kernel)
    exact not_on_of_all (L := otherArms.live ++ otherArms.anchors) (pc := 0x402bdf) (by decide)
      (by show e0.after.RIP.toNat = _; rw [dest']; rfl) ⟨p, pm, pon⟩

/-- A position some live span of `otherArms` covers is `NeverSrc`. -/
theorem otherArms_covers_never_src {pc : Nat} {k : List Nat} (cov : covers otherArms.live pc k = true) :
    NeverSrc (Span.at pc k) := by
  intro h s w src inv _ _ ctx here on
  obtain ⟨lo, hi, pre⟩ := on
  change pc ≤ ctx.RIP.toNat at lo
  change ctx.RIP.toNat ≤ pc at hi
  obtain ⟨p, pm, ok⟩ := List.any_eq_true.mp cov
  simp only [Span.has, Bool.and_eq_true, decide_eq_true_eq] at ok
  apply otherArms_never_src inv src here
  exact ⟨p, pm, by omega, by omega, (List.isPrefixOf_iff_prefix.mp ok.2).trans pre⟩

/-! ## The other arms' jumps into the REP arm's exits -/

/-- The seven jumps of `gate_phase`'s other arms into the REP arm's exits (`0x402bd8`, `0x4057e4`)
are `NeverSrc` under the REP caller's chain. -/
theorem replyExits_never_src :
    ∀ pc ∈ [0x401327, 0x402bd1, 0x403221, 0x4032c2, 0x4030db, 0x4030e6, 0x40310c],
      NeverSrc (Span.at pc [0x400020, 0x400eca]) := by
  have all : [0x401327, 0x402bd1, 0x403221, 0x4032c2, 0x4030db, 0x4030e6, 0x40310c].all
      (fun pc => covers otherArms.live pc [0x400020, 0x400eca]) = true := by decide
  intro pc mem
  exact otherArms_covers_never_src (List.all_eq_true.mp all pc mem)

theorem never_401327_src : NeverSrc (Span.at 0x401327 [0x400020, 0x400eca]) :=
  replyExits_never_src _ (by simp)
theorem never_402bd1_src : NeverSrc (Span.at 0x402bd1 [0x400020, 0x400eca]) :=
  replyExits_never_src _ (by simp)
theorem never_403221_src : NeverSrc (Span.at 0x403221 [0x400020, 0x400eca]) :=
  replyExits_never_src _ (by simp)
theorem never_4032c2_src : NeverSrc (Span.at 0x4032c2 [0x400020, 0x400eca]) :=
  replyExits_never_src _ (by simp)
theorem never_4030db_src : NeverSrc (Span.at 0x4030db [0x400020, 0x400eca]) :=
  replyExits_never_src _ (by simp)
theorem never_4030e6_src : NeverSrc (Span.at 0x4030e6 [0x400020, 0x400eca]) :=
  replyExits_never_src _ (by simp)
theorem never_40310c_src : NeverSrc (Span.at 0x40310c [0x400020, 0x400eca]) :=
  replyExits_never_src _ (by simp)

end Sub.Kept
end ProvableZdr.Gate.Proof
