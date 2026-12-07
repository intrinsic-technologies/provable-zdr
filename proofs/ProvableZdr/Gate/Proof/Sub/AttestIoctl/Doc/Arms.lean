import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.ArmsRow
import ProvableZdr.Gate.Proof.Sub.Kept.OtherArms

/-! # `ArmExitsNever`

Under the ATTEST chain `ch = [0x400020, 0x400d48]` PID 1 never runs the other arms' exits into the
shared epilogue (`0x402bd8`–`0x402bda`, `0x4030e0`–`0x40310c`).

* The only caller at `0x400d48` loads `edx = 1` (`0x400d40`). Along its measured trace into
  `gate_phase` EDX stays `1`, the LEA at `0x4011b4` sets `rax = 0`, the CMP makes the JA at
  `0x4011ba` fall through (`arm_ja_falls`), and at the indexed JMP `0x4011c0` still `rax = 0`
  (`arm_jmp_rax`). The trace is the copy of `Sub.Kept.OtherArms`' REP trace for the ATTEST caller.
* `jaRow` (`ArmsRow.lean`): `0x4012ad` is never reached under `ch` (`ja_never`): the last anchor
  step was the JA, which went to `0x4011c0`, off the row.
* `armsRow`: its last anchor step was the JMP with `rax = 0`, which went to `phaseTarget 0 =
  0x4013fd`, off the row (`arms_never`). Both exit spans lie in its live spans. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Census CallSetup CryptoBridge
open Sub.Kept

/-! ## The ATTEST caller's trace into the dispatcher -/

/-- The instructions of the ATTEST caller's trace: its four loads and CALL, `record_phase`, then
`gate_phase`'s prologue, the dispatcher guard and the indexed JMP. -/
def armPC (j : Nat) : BitVec 64 :=
  if j < 5 then CallSetup.PhaseCaller.attest.path.pc j else
    ([0x400014, 0x400016, 0x400019, 0x400020, 0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7,
      0x4011a9, 0x4011aa, 0x4011b1, 0x4011b4, 0x4011b7, 0x4011ba, 0x4011c0] :
      List (BitVec 64)).getD (j - 5) 0

/-- What the trace keeps before its `j`-th instruction: EDX is `1` from the load at `0x400d40`;
the LEA sets `rax = 0`; the CMP makes the JA fall through. -/
def armTag (j : Nat) (ctx : Machine.ThreadContext) : Prop :=
  if j ≤ 2 then True
  else if j ≤ 17 then (ctx.get .rdx).setWidth 32 = 1
  else if j = 18 then ctx.get .rax = 0
  else if j = 19 then ctx.get .rax = 0 ∧ condHolds 7 (StatusFlags.ofRFLAGS ctx.RFLAGS) = false
  else if j = 20 then ctx.get .rax = 0
  else False

set_option maxRecDepth 8192 in
/-- One step of the ATTEST trace keeps its tag. -/
theorem arm_step (j : Fin 20) {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (pc : s.RIP = armPC j)
    (tag : armTag j (Machine.ThreadContext.capture s))
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ armTag (j.val+1) (Machine.ThreadContext.capture u) := by
  have m := inv.endpoint.refined.machine
  have keep (row : GateEffectSite) (ip : s.RIP = row.pc)
      (free : Component.reg 2 ∉ (row.effect (attemptState s i.bits)).components)
      (old : (s.regValue .rdx).setWidth 32 = 1) :
      Control.selected u ∧ (u.regValue .rdx).setWidth 32 = 1 := by
    have eff := (row.step m on ip step).1
    have same : u.regValue .rdx = s.regValue .rdx := eff.agrees.agree (.reg 2) free rfl
    exact ⟨Receive.selected_of_tables on (kernelTables_of_effect eff), same ▸ old⟩
  have call (length : gateCallLength s.RIP.toNat = some 5)
      (old : (s.regValue .rdx).setWidth 32 = 1) :
      Control.selected u ∧ (u.regValue .rdx).setWidth 32 = 1 := by
    obtain ⟨row,_,ip,_⟩ := gateCallSite_of_length length
    have same : u.regValue .rdx = s.regValue .rdx := row.register m on ip step 2 (by decide)
    exact ⟨Receive.selected_of_tables on (row.enter m on ip step).2.2.2.1, same ▸ old⟩
  obtain ⟨n, limit⟩ := j
  match n with
  | 0 =>
    have ext := (phase_load_rdi .attest m on pc step).1
    exact ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]), trivial⟩
  | 1 =>
    have ext := (phase_keep_rdi .attest (pc := CallSetup.PhaseCaller.attest.path.pc 1)
      List.mem_cons_self m on pc step).1
    exact ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]), trivial⟩
  | 2 =>
    have ext := (phase_keep_rdi .attest (pc := CallSetup.PhaseCaller.attest.path.pc 2) (by simp)
      m on pc step).1
    refine ⟨Receive.selected_of_tables on (by unfold KernelTables; rw [ext]), ?_⟩
    change (u.regValue .rdx).setWidth 32 = 1
    rw [show u.regValue .rdx = 1 from (F400980P1.row400d40.step m on pc step).1.writes]
    decide
  | 3 => exact keep F400980P1.row400d45 pc (by exact of_decide_eq_true rfl) tag
  | 4 =>
    apply call _ tag
    rw [pc]
    change gateCallLength (CallSetup.PhaseCaller.attest.path.pc 4).toNat = some 5
    decide +kernel
  | 5 => exact keep F400014.row400014 pc (by exact of_decide_eq_true rfl) tag
  | 6 => exact keep F400014.row400016 pc (by exact of_decide_eq_true rfl) tag
  | 7 => exact keep F400014.row400019 pc (by exact of_decide_eq_true rfl) tag
  | 8 => exact call (by rw [pc]; exact (by decide +kernel : gateCallLength 0x400020 = some 5)) tag
  | 9 => exact keep F4011a0P00.row4011a0 pc (by exact of_decide_eq_true rfl) tag
  | 10 => exact keep F4011a0P00.row4011a1 pc (by exact of_decide_eq_true rfl) tag
  | 11 => exact keep F4011a0P00.row4011a3 pc (by exact of_decide_eq_true rfl) tag
  | 12 => exact keep F4011a0P00.row4011a5 pc (by exact of_decide_eq_true rfl) tag
  | 13 => exact keep F4011a0P00.row4011a7 pc (by exact of_decide_eq_true rfl) tag
  | 14 => exact keep F4011a0P00.row4011a9 pc (by exact of_decide_eq_true rfl) tag
  | 15 => exact keep F4011a0P00.row4011aa pc (by exact of_decide_eq_true rfl) tag
  | 16 => exact keep F4011a0P00.row4011b1 pc (by exact of_decide_eq_true rfl) tag
  | 17 =>
    have old : (s.regValue .rdx).setWidth 32 = 1 := tag
    obtain ⟨tables, rax, _, _⟩ := dispatcher_lea_effect m on pc step
    refine ⟨Receive.selected_of_tables on tables, ?_⟩
    change u.regValue .rax = 0
    rw [rax, old]
    decide
  | 18 =>
    have old : s.regValue .rax = 0 := tag
    obtain ⟨tables, regs, _⟩ := dispatcher_cmp_effect m on pc step
    have eff := (F4011a0P00.row4011b7.step m on pc step).1
    have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
        (cmpSpec ((s.regValue .rax).setWidth 32) 5).CF := eff.flags.1
    have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
        (cmpSpec ((s.regValue .rax).setWidth 32) 5).ZF := eff.flags.2.2.2.1
    refine ⟨Receive.selected_of_tables on tables, ?_, ?_⟩
    · change u.regValue .rax = 0
      rw [regs]
      exact old
    · change condHolds 7 (StatusFlags.ofRFLAGS u.RFLAGS) = false
      rw [condHolds_7, cf, zf, old]
      decide
  | 19 =>
    have old : s.regValue .rax = 0 ∧ condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false := tag
    obtain ⟨tables, regs, _⟩ := dispatcher_ja_effect m on pc step
    refine ⟨Receive.selected_of_tables on tables, ?_⟩
    change u.regValue .rax = 0
    rw [regs]
    exact old.1
  | n+20 => omega

/-- The ATTEST caller's recorded trace followed by `dispatch`. -/
def armTrace (dispatch : List (BitVec 64)) : List (BitVec 64) :=
  ((List.range 4).map CallSetup.PhaseCaller.attest.path.pc ++
    [CallSetup.PhaseCaller.attest.callPC, 0x400014, 0x400016, 0x400019, 0x400020]) ++ dispatch

/-- The tag at the end of a recorded ATTEST trace (the copy of `Sub.Kept.reply_context`). -/
theorem arm_context (dispatch : List (BitVec 64)) (n : Nat) (bound : n ≤ 20)
    (size : (armTrace dispatch).length = n)
    (check : ∀ j : Fin n, (armTrace dispatch)[j.val]? = some (armPC j.val))
    {h s w pre body} (inv : Invariant installed h s w) (sel : Control.selected s)
    (split : h = pre ++ body)
    (recorded : body.filterMap parentInstruction = armTrace dispatch) :
    armTag n (Machine.ThreadContext.capture s) := by
  have machine : Receive.ReachedMachineInv := fun inv => (parts_of_inv inv).machine
  let pcs := armTrace dispatch
  have first : body.filterMap parentInstruction =
      CallSetup.PhaseCaller.attest.path.pc 0 :: pcs.tail := recorded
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
  obtain ⟨final, seen, result⟩ := context_on_trace (n := n) armPC armTag machine
    Receive.pid1VisibleKept_closed
    (fun j => arm_step ⟨j.val, Nat.lt_of_lt_of_le j.isLt bound⟩)
    all dst 0 (Control.activeContext on.1 on.2) (by simp [armTag]) (by simpa [filtered] using size)
    (fun j lt => by rw [filtered]; simpa using check ⟨j, by omega⟩)
  exact Option.some.inj (seen.symm.trans (Control.activeContext sel.1 sel.2)) ▸ result

/-- The frames of a recorded caller trace name the caller; under the chain `ch` it is ATTEST
(the copy of `Sub.Kept.reply_site`). -/
theorem arm_site {h : List Edge} {site : CallSetup.PhaseCaller}
    (chain : [0x400020, 0x400d48] <+: callSites h)
    (frames : [0x400025, (site.callPC + 5).toNat] <+:
      (callStack h).map (fun f => f.continuation.toNat)) :
    site = .attest := by
  obtain ⟨t, ht⟩ := chain
  obtain ⟨t', ht'⟩ := frames
  unfold callSites at ht
  cases hc : callStack h with
  | nil => rw [hc] at ht; simp at ht
  | cons f1 rest =>
    cases rest with
    | nil => rw [hc] at ht; simp at ht
    | cons f2 rest =>
      rw [hc] at ht ht'
      simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at ht ht'
      have f2mem : f2 ∈ callStack h := by rw [hc]; simp
      obtain ⟨_, _, _, _, _, len⟩ := callStack_origin f2mem
      rw [← ht.2.1] at len
      have l5 : f2.length = 5 :=
        Option.some.inj (len.symm.trans (by decide +kernel : gateCallLength 0x400d48 = some 5))
      have rip : f2.edge.before.RIP = 0x400d48 := BitVec.eq_of_toNat_eq ht.2.1.symm
      have cont : f2.continuation.toNat = 0x400d4d := by
        unfold CallFrame.continuation
        rw [rip, l5]
        rfl
      have key : (site.callPC + 5).toNat = 0x400d4d := ht'.2.1.trans cont
      revert key
      cases site <;> intro key <;> first | rfl | exact absurd key (by decide +kernel)

/-! ## The dispatcher's JA and JMP -/

/-- Copy of `ReadySealHistory.phase_caller_trace_history` (private there and in `OtherArms`): a
visible history from `gate_phase`'s entry extends to the main caller's trace, with both frames. -/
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

/-- `gate_phase`'s entry up to the indexed JMP. -/
def armJmpPath : InstructionPath := ⟨fun j => armPC (9+j), 11⟩

set_option maxRecDepth 8192 in
theorem arm_jmp_incoming (coverage : GateTransferCoverage) : NoExceptionalIncoming armJmpPath :=
  NoExceptionalIncoming.of_transfers (by unfold ProtectedInterior; decide +kernel)
    (by decide +kernel) coverage

/-- At the JMP, the main caller's trace through `gate_phase`'s entry and guard, with both
frames. -/
theorem arm_jmp_history (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4011c0) :
    ∃ (site : CallSetup.PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction =
        ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
          (List.range 11).map armJmpPath.pc ∧
      (∀ x ∈ body, ∃ addr, parentAt x.before addr) ∧
      [0x400025,(site.callPC + 5).toNat] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  let pcs := (List.range 11).map armJmpPath.pc
  have keeps : ∀ addr ∈ pcs, gateKeepsFrames addr.toNat = true :=
    List.all_eq_true.mp (by decide +kernel)
  apply phase_trace_history coverage machine pcs rfl keeps inv
  have away : ∀ j : Fin 11, armJmpPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  exact NoExceptionalIncoming.visible_history (p := armJmpPath) (arm_jmp_incoming coverage) inv
    (fun n lt => away ⟨n,lt⟩) (k := 11) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩

/-- Under the ATTEST chain the JA at `0x4011ba` falls through: `eax = 1 - 1 ≤ 5`. -/
theorem arm_ja_falls {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4011ba) (chain : [0x400020, 0x400d48] <+: callSites h) :
    condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
  have coverage : GateTransferCoverage := Coverage.gateTransferCoverage_local
  have machine : Receive.ReachedMachineInv := fun inv => (parts_of_inv inv).machine
  obtain ⟨site, pre, body, split, recorded, _, frames⟩ := reply_ja_history coverage machine inv sel pc
  have eq := arm_site chain frames
  subst eq
  exact (arm_context ((List.range 10).map replyGuardPath.pc) 19 (by omega) rfl
    (by decide +kernel) inv sel split recorded).2

/-- Under the ATTEST chain `rax = 0` at the JMP `0x4011c0`. -/
theorem arm_jmp_rax {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4011c0) (chain : [0x400020, 0x400d48] <+: callSites h) :
    s.regValue .rax = 0 := by
  have coverage : GateTransferCoverage := Coverage.gateTransferCoverage_local
  have machine : Receive.ReachedMachineInv := fun inv => (parts_of_inv inv).machine
  obtain ⟨site, pre, body, split, recorded, _, frames⟩ := arm_jmp_history coverage machine inv sel pc
  have eq := arm_site chain frames
  subst eq
  exact arm_context ((List.range 11).map armJmpPath.pc) 20 (by omega) rfl
    (by decide +kernel) inv sel split recorded

/-! ## The two rows are never occupied -/

theorem ja_row_never {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (here : Here s ctx) :
    ¬ ∃ p ∈ jaRow.live, onSpan h ctx p := by
  intro on
  have holds := Row.holds_of_regs jaRow ja_closed (by simp [jaRow]) rfl
    (by simp [jaRow]) inv parts past
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, _, _, stay, _⟩ := holds ctx here on
  have anch' : ∃ p ∈ jaRow.anchors, onSpan h0 (Machine.ThreadContext.capture e0.before) p := by
    rcases anch with a | ⟨p, pm, _⟩
    · exact a.2
    · simp [jaRow] at pm
  obtain ⟨p, pm, lo, hi, chain⟩ := anch'
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  have step0 := (anchor_after_edge reach).1
  rw [dec] at step0
  have m0 := inv0.endpoint.refined.machine
  simp only [jaRow, List.mem_cons, List.not_mem_nil, or_false] at pm
  subst pm
  have ip0 : e0.before.RIP = 0x4011ba := by
    apply BitVec.eq_of_toNat_eq
    change _ ≤ (Machine.ThreadContext.capture e0.before).RIP.toNat at lo
    change (Machine.ThreadContext.capture e0.before).RIP.toNat ≤ _ at hi
    exact Nat.le_antisymm hi lo
  have flag := arm_ja_falls inv0 sel0 ip0 chain
  obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact (.jcc32 7 0xed) m0 sel0
    (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) step0
  change e0.after.RIP = (if condHolds 7 (StatusFlags.ofRFLAGS e0.before.RFLAGS) then
    (JumpForm.jcc32 7 0xed).target e0.before.RIP
    else BitVec.add e0.before.RIP (BitVec.ofNat 64 6)) at dest
  rw [flag, ip0] at dest
  have dest' : e0.after.RIP = 0x4011c0 := dest.trans (by decide +kernel)
  have selU : Control.selected e0.after :=
    Receive.selected_of_tables sel0 (by unfold KernelTables; rw [ext])
  obtain ⟨g, p, pm, pon⟩ :=
    after_anchor_on inv here on hEq stay selU (by rw [dest']; decide +kernel)
  exact not_on_of_all (L := jaRow.live ++ jaRow.anchors) (pc := 0x4011c0) (by decide)
    (by show e0.after.RIP.toNat = _; rw [dest']; rfl) ⟨p, pm, pon⟩

/-- `0x4012ad` (the JA's target) is never reached under the ATTEST chain. -/
theorem ja_never : Never (Span.at 0x4012ad [0x400020, 0x400d48]) := by
  intro h s w inv parts past ctx here on
  exact ja_row_never inv parts past here ⟨_, by simp [jaRow], on⟩

theorem arms_row_never {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (here : Here s ctx) :
    ¬ ∃ p ∈ armsRow.live, onSpan h ctx p := by
  intro on
  have holds := Row.holds_of_regs armsRow arms_closed (by simp [armsRow]) rfl
    (fun p mem => by
      simp only [armsRow, List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      exact ja_never) inv parts past
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, _, _, stay, _⟩ := holds ctx here on
  have anch' : ∃ p ∈ armsRow.anchors, onSpan h0 (Machine.ThreadContext.capture e0.before) p := by
    rcases anch with a | ⟨p, pm, _⟩
    · exact a.2
    · simp [armsRow] at pm
  obtain ⟨p, pm, lo, hi, chain⟩ := anch'
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  have step0 := (anchor_after_edge reach).1
  rw [dec] at step0
  have m0 := inv0.endpoint.refined.machine
  simp only [armsRow, List.mem_cons, List.not_mem_nil, or_false] at pm
  subst pm
  have ip0 : e0.before.RIP = 0x4011c0 := by
    apply BitVec.eq_of_toNat_eq
    change _ ≤ (Machine.ThreadContext.capture e0.before).RIP.toNat at lo
    change (Machine.ThreadContext.capture e0.before).RIP.toNat ≤ _ at hi
    exact Nat.le_antisymm hi lo
  have rax0 := arm_jmp_rax inv0 sel0 ip0 chain
  have dest := (dispatcher_jump_row inv0 sel0 ip0 ⟨0, by decide⟩ (by rw [rax0]; rfl) step0).1
  have dest' : e0.after.RIP.toNat = 0x4013fd :=
    dest.trans (by decide +kernel : Successor.phaseTarget ⟨0, by decide⟩ = 0x4013fd)
  have selU : Control.selected e0.after :=
    Receive.selected_of_tables sel0 (dispatcher_jump_frame m0 sel0 ip0 step0).1
  obtain ⟨g, p, pm, pon⟩ :=
    after_anchor_on inv here on hEq stay selU (by rw [dest']; decide +kernel)
  exact not_on_of_all (L := armsRow.live ++ armsRow.anchors) (pc := 0x4013fd) (by decide)
    (by show e0.after.RIP.toNat = _; rw [dest']) ⟨p, pm, pon⟩

/-- A position inside a live span of `armsRow` is `Never`. -/
theorem arms_never {p : Span} (lo hi : Nat) (mem : ⟨lo, hi, p.chain⟩ ∈ armsRow.live)
    (l : lo ≤ p.lo) (r : p.hi ≤ hi) : Never p := by
  intro h s w inv parts past ctx here on
  obtain ⟨plo, phi, pre⟩ := on
  exact arms_row_never inv parts past here ⟨_, mem, by dsimp only; omega, by dsimp only; omega, pre⟩

theorem armExitsNever : ArmExitsNever :=
  ⟨arms_never 0x401dc5 0x402d1b (by simp [armsRow, ch]) (by decide) (by decide),
    arms_never 0x4030e0 0x40398b (by simp [armsRow, ch]) (by decide) (by decide)⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
