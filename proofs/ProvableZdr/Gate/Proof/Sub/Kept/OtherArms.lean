import ProvableZdr.Gate.Proof.Sub.Kept.OtherArmsRow
import ProvableZdr.Gate.Proof.Sub.Kept.OtherArmsCore
import ProvableZdr.Gate.Proof.Sub.Kept.AnchorStep
import ProvableZdr.Gate.Proof.ReadySealHistory
import ProvableZdr.Gate.Proof.RecordedContext
import ProvableZdr.Gate.Contracts.CallSetup.PhaseArgCode
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherRun
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept

/-! # PID 1 never runs `gate_phase`'s other arms under the REP caller

Under the call chain `[0x400020, 0x400eca]` (`gate_phase` called by `record_phase`, called by
`gate_main` at `0x400eca`), PID 1 is never on row `otherArms` (`OtherArmsRow.lean`): the other
arms of `gate_phase` and their callees. In particular it never executes the seven jumps of those
arms into the REP arm's exits, four into `0x402bd8` and three into the epilogue `0x4057e4`
(`replyExits_never`, `never_401327` …, each a `Never (Span.at pc [0x400020, 0x400eca])`).

* The only caller at `0x400eca` loads `edx = 0x82` (`0x400ec3`). Along its measured trace into
  `gate_phase` EDX stays `0x82` (`reply_context`, the REP case of `ReadySealCaller`'s private
  `caller_context`), so the JA at `0x4011ba` is taken (`reply_ja_taken`: `eax = 0x81 > 5`) and so
  is the JE at `0x4012b3` (`reply_je_taken`).
* `reply_site`: the frames of the trace name the caller; the chain's `0x400eca` makes it REP.
* `otherArms_never`: PID 1's last anchor step went to `0x4012ad` or `0x402bdf`, off the row. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Census CallSetup CryptoBridge

namespace Sub.Kept

/-- The tag at the end of a recorded REP trace (the REP case of `ReadySealCaller.caller_context`,
without the R12 premise). -/
theorem reply_context (dispatch : List (BitVec 64)) (n : Nat) (bound : n ≤ 21)
    (size : (replyTrace dispatch).length = n)
    (check : ∀ j : Fin n, (replyTrace dispatch)[j.val]? = some (replyPC j.val))
    {h s w pre body} (inv : Invariant installed h s w) (sel : Control.selected s)
    (split : h = pre ++ body)
    (recorded : body.filterMap parentInstruction = replyTrace dispatch) :
    replyTag n (Machine.ThreadContext.capture s) := by
  have machine : Receive.ReachedMachineInv := fun inv => (parts_of_inv inv).machine
  let pcs := replyTrace dispatch
  have first : body.filterMap parentInstruction = CallSetup.PhaseCaller.reply.path.pc 0 :: pcs.tail :=
    recorded
  obtain ⟨idle, e, tail, parts, silent, atFirst, _⟩ := List.filterMap_eq_cons_iff.mp first
  have filtered : (e :: tail).filterMap parentInstruction = pcs := by
    have empty := List.filterMap_eq_nil_iff.mpr silent
    simpa only [parts, List.filterMap_append, empty, List.nil_append] using recorded
  have cut : h = (pre ++ idle) ++ e :: tail := by rw [split, parts, List.append_assoc]
  have dst := cut ▸ inv
  obtain ⟨_, _, on, _⟩ := parentInstruction_source atFirst
  obtain ⟨step, path⟩ := last_segment (e := e) dst.reached
  have all : DispatcherPath e.before (e :: tail) s := by
    cases e; exact .cons step (fun _ => trivial) path
  obtain ⟨final, seen, result⟩ := context_on_trace (n := n) replyPC replyTag machine
    Receive.pid1VisibleKept_closed
    (fun j => reply_step ⟨j.val, Nat.lt_of_lt_of_le j.isLt bound⟩)
    all dst 0 (Control.activeContext on.1 on.2) (by simp [replyTag]) (by simpa [filtered] using size)
    (fun j lt => by rw [filtered]; simpa using check ⟨j, by omega⟩)
  exact Option.some.inj (seen.symm.trans (Control.activeContext sel.1 sel.2)) ▸ result

/-! ## The dispatcher's two branches -/


set_option maxRecDepth 8192 in
theorem reply_guard_incoming (coverage : GateTransferCoverage) :
    NoExceptionalIncoming replyGuardPath :=
  NoExceptionalIncoming.of_transfers (by unfold ProtectedInterior; decide +kernel)
    (by decide +kernel) coverage

/-- Copy of `ReadySealHistory.phase_caller_trace_history` (private there): a visible history
from `gate_phase`'s entry extends to the main caller's trace, with both frames. -/
private theorem phase_trace_history (coverage : GateTransferCoverage)
    (machine : Receive.ReachedMachineInv)
    (pcs : List (BitVec 64)) (firstPC : pcs = 0x4011a0 :: pcs.tail)
    (keeps : ∀ addr ∈ pcs, gateKeepsFrames addr.toNat = true)
    {h s w} (inv : Invariant installed h s w)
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
  obtain ⟨site,pre,mainBody,mainCut,mainTrace,mainVisible⟩ :=
    (gate_phase_session_history coverage src ⟨_,Control.activeContext on.1 on.2,atEntry⟩).resolve_right
      (Receive.phaseEntryVisible_of_machine machine src on atEntry)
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

/-- At the JA, the main caller's trace through `gate_phase`'s entry, with both frames. -/
theorem reply_ja_history (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4011ba) :
    ∃ (site : CallSetup.PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction =
        ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
          (List.range 10).map replyGuardPath.pc ∧
      (∀ x ∈ body, ∃ addr, parentAt x.before addr) ∧
      [0x400025,(site.callPC + 5).toNat] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  let pcs := (List.range 10).map replyGuardPath.pc
  have keeps : ∀ addr ∈ pcs, gateKeepsFrames addr.toNat = true :=
    List.all_eq_true.mp (by decide +kernel)
  apply phase_trace_history coverage machine pcs rfl keeps inv
  have away : ∀ j : Fin 10, replyGuardPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  exact NoExceptionalIncoming.visible_history (p := replyGuardPath) (reply_guard_incoming coverage) inv
    (fun n lt => away ⟨n,lt⟩) (k := 10) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩

/-- Under the REP caller's chain the JA at `0x4011ba` is taken: `eax = 0x82 - 1 > 5`. -/
theorem reply_ja_taken {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4011ba) (chain : [0x400020, 0x400eca] <+: callSites h) :
    condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by
  have coverage : GateTransferCoverage := Coverage.gateTransferCoverage_local
  have machine : Receive.ReachedMachineInv := fun inv => (parts_of_inv inv).machine
  obtain ⟨site, pre, body, split, recorded, _, frames⟩ := reply_ja_history coverage machine inv sel pc
  have eq := reply_site chain frames
  subst eq
  exact (reply_context ((List.range 10).map replyGuardPath.pc) 19 (by omega) rfl
    (by decide +kernel) inv sel split recorded).2

/-- Under the REP caller's chain the JE at `0x4012b3` is taken: `edx = 0x82`. -/
theorem reply_je_taken {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4012b3) (chain : [0x400020, 0x400eca] <+: callSites h) :
    condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by
  have coverage : GateTransferCoverage := Coverage.gateTransferCoverage_local
  have machine : Receive.ReachedMachineInv := fun inv => (parts_of_inv inv).machine
  obtain ⟨site, pre, body, split, recorded, _, frames⟩ :=
    reply_guard_caller_history coverage machine inv sel pc
  have eq := reply_site chain frames
  subst eq
  exact reply_context ((List.range 12).map readySealPath.pc) 21 (by omega) rfl
    (by decide +kernel) inv sel split recorded

/-! ## PID 1 is never on the other arms -/

/-- PID 1 is never on row `otherArms`: its last anchor step was the JA or the JE, both taken
under the chain, to `0x4012ad` or `0x402bdf`, off the row. -/
theorem otherArms_never {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (here : Here s ctx) :
    ¬ ∃ p ∈ otherArms.live, onSpan h ctx p := by
  intro on
  have holds := Row.holds_of_regs otherArms otherArms_closed (by simp [otherArms]) rfl
    (by simp [otherArms]) inv parts past
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, _, _, stay, _⟩ := holds ctx here on
  have anch' : ∃ p ∈ otherArms.anchors, onSpan h0 (Machine.ThreadContext.capture e0.before) p := by
    rcases anch with a | ⟨p, pm, _⟩
    · exact a.2
    · simp [otherArms] at pm
  obtain ⟨p, pm, lo, hi, chain⟩ := anch'
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  have step0 := (anchor_after_edge reach).1
  rw [dec] at step0
  have m0 := inv0.endpoint.refined.machine
  simp only [otherArms, List.mem_cons, List.not_mem_nil, or_false] at pm
  rcases pm with rfl | rfl
  · have ip0 : e0.before.RIP = 0x4011ba := by
      apply BitVec.eq_of_toNat_eq
      change _ ≤ (Machine.ThreadContext.capture e0.before).RIP.toNat at lo
      change (Machine.ThreadContext.capture e0.before).RIP.toNat ≤ _ at hi
      exact Nat.le_antisymm hi lo
    have flag := reply_ja_taken inv0 sel0 ip0 chain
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
    have flag := reply_je_taken inv0 sel0 ip0 chain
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

/-- A position some live span of `otherArms` covers is `Never`. -/
theorem otherArms_covers_never {pc : Nat} {k : List Nat} (cov : covers otherArms.live pc k = true) :
    Never (Span.at pc k) := by
  intro h s w inv parts past ctx here on
  obtain ⟨lo, hi, pre⟩ := on
  change pc ≤ ctx.RIP.toNat at lo
  change ctx.RIP.toNat ≤ pc at hi
  obtain ⟨p, pm, ok⟩ := List.any_eq_true.mp cov
  simp only [Span.has, Bool.and_eq_true, decide_eq_true_eq] at ok
  apply otherArms_never inv parts past here
  exact ⟨p, pm, by omega, by omega, (List.isPrefixOf_iff_prefix.mp ok.2).trans pre⟩

/-! ## The other arms' jumps into the REP arm's exits -/

/-- The seven jumps of `gate_phase`'s other arms into the REP arm's exits (`0x402bd8`, `0x4057e4`)
are `Never` under the REP caller's chain. -/
theorem replyExits_never :
    ∀ pc ∈ [0x401327, 0x402bd1, 0x403221, 0x4032c2, 0x4030db, 0x4030e6, 0x40310c],
      Never (Span.at pc [0x400020, 0x400eca]) := by
  have all : [0x401327, 0x402bd1, 0x403221, 0x4032c2, 0x4030db, 0x4030e6, 0x40310c].all
      (fun pc => covers otherArms.live pc [0x400020, 0x400eca]) = true := by decide
  intro pc mem
  exact otherArms_covers_never (List.all_eq_true.mp all pc mem)

theorem never_401327 : Never (Span.at 0x401327 [0x400020, 0x400eca]) :=
  replyExits_never _ (by simp)
theorem never_402bd1 : Never (Span.at 0x402bd1 [0x400020, 0x400eca]) :=
  replyExits_never _ (by simp)
theorem never_403221 : Never (Span.at 0x403221 [0x400020, 0x400eca]) :=
  replyExits_never _ (by simp)
theorem never_4032c2 : Never (Span.at 0x4032c2 [0x400020, 0x400eca]) :=
  replyExits_never _ (by simp)
theorem never_4030db : Never (Span.at 0x4030db [0x400020, 0x400eca]) :=
  replyExits_never _ (by simp)
theorem never_4030e6 : Never (Span.at 0x4030e6 [0x400020, 0x400eca]) :=
  replyExits_never _ (by simp)
theorem never_40310c : Never (Span.at 0x40310c [0x400020, 0x400eca]) :=
  replyExits_never _ (by simp)

end Sub.Kept
end ProvableZdr.Gate.Proof
