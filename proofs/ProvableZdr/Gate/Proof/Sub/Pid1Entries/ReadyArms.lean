import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyArmsRow
import ProvableZdr.Gate.Proof.Sub.Kept.OtherArms

/-! # PID 1 never runs `gate_phase`'s other arms under the READY caller

Under the call chain `[0x400020, 0x400e45]` (`gate_phase` called by `record_phase`, called by
`gate_main`'s READY send at `0x400e45`), PID 1 is never on row `readyArms` (`ReadyArmsRow.lean`).
In particular it never executes the eight jumps into the READY arm's exits `0x402bd8` and
`0x4057e4` other than the READY arm's own `0x401327` (`readyExits_never`).

The READY caller loads `edx = 0x85` (`0x400e3e`). Along its measured trace into `gate_phase` EDX
stays `0x85` (`ReadyTag`, `ready_prep_step`), so at the dispatcher the JA at `0x4011ba` is taken
(`eax = 0x84 > 5`), the JE at `0x4012b3` and the JNE at `0x4012bf` are not. The frames of the trace
name the caller, and the chain's `0x400e45` makes it READY (`ready_site`, the READY copy of
`Sub.Kept.reply_site`). `readyArms_never` is the READY copy of `Sub.Kept.otherArms_never` with the
third anchor: PID 1's last anchor step went to `0x4012ad`, `0x4012b9` or `0x4012c5`, off the row. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Census CallSetup CryptoBridge
open Sub.Kept

/-! ## The READY caller's trace into `gate_phase` -/

/-- `ReadyTag` on a context: it holds of every state with that context. -/
def readyCtxTag (j : Nat) (ctx : Machine.ThreadContext) : Prop :=
  ∀ s : KernelState, Machine.ThreadContext.capture s = ctx → ReadyTag j s

/-- (a copy of `ReadyPreludeHistory`'s private `tag_from_context`.) -/
theorem readyTag_of_context {s u : KernelState} {j : Nat}
    (ctx : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s)
    (tag : ReadyTag j s) : ReadyTag j u := by
  have dx : u.regValue .rdx = s.regValue .rdx :=
    congrArg (fun c : Machine.ThreadContext => c.get .rdx) ctx
  have ax : u.regValue .rax = s.regValue .rax :=
    congrArg (fun c : Machine.ThreadContext => c.get .rax) ctx
  have fl : u.RFLAGS = s.RFLAGS := congrArg Machine.ThreadContext.RFLAGS ctx
  unfold ReadyTag at *
  split at tag <;> simp_all

theorem ready_ctx_step (j : Fin 36) {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (pc : s.RIP = readyPrepPC j)
    (tag : readyCtxTag j (Machine.ThreadContext.capture s))
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ readyCtxTag (j.val+1) (Machine.ThreadContext.capture u) := by
  obtain ⟨sel, -, t⟩ := ready_prep_step j inv on pc (tag s rfl) step
  exact ⟨sel, fun z eq => readyTag_of_context eq t⟩

/-- The READY caller's recorded trace followed by `dispatch`. -/
def readyTrace (dispatch : List (BitVec 64)) : List (BitVec 64) :=
  ((List.range 4).map CallSetup.PhaseCaller.ready.path.pc ++
    [CallSetup.PhaseCaller.ready.callPC, 0x400014, 0x400016, 0x400019, 0x400020]) ++ dispatch

/-- The tag at the end of a recorded READY trace (the READY copy of `Sub.Kept.reply_context`). -/
theorem ready_context (dispatch : List (BitVec 64)) (n : Nat) (bound : n ≤ 36)
    (size : (readyTrace dispatch).length = n)
    (check : ∀ j : Fin n, (readyTrace dispatch)[j.val]? = some (readyPrepPC j.val))
    {h s w pre body} (inv : Invariant installed h s w) (sel : Control.selected s)
    (split : h = pre ++ body)
    (recorded : body.filterMap parentInstruction = readyTrace dispatch) :
    ReadyTag n s := by
  have machine : Receive.ReachedMachineInv := fun inv => (parts_of_inv inv).machine
  let pcs := readyTrace dispatch
  have first : body.filterMap parentInstruction = CallSetup.PhaseCaller.ready.path.pc 0 :: pcs.tail :=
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
  obtain ⟨final, seen, result⟩ := context_on_trace (n := n) (fun j => readyPrepPC j) readyCtxTag
    machine Receive.pid1VisibleKept_closed
    (fun j => ready_ctx_step ⟨j.val, Nat.lt_of_lt_of_le j.isLt bound⟩)
    all dst 0 (Control.activeContext on.1 on.2) (fun _ _ => trivial) (by simpa [filtered] using size)
    (fun j lt => by rw [filtered]; simpa using check ⟨j, by omega⟩)
  exact result s (Option.some.inj (seen.symm.trans (Control.activeContext sel.1 sel.2))).symm

/-- The frames of a recorded caller trace name the caller; under the chain `[0x400020, 0x400e45]`
it is READY (the READY copy of `Sub.Kept.reply_site`). -/
theorem ready_site {h : List Edge} {site : CallSetup.PhaseCaller}
    (chain : [0x400020, 0x400e45] <+: callSites h)
    (frames : [0x400025, (site.callPC + 5).toNat] <+:
      (callStack h).map (fun f => f.continuation.toNat)) :
    site = .ready := by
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
        Option.some.inj (len.symm.trans (by decide +kernel : gateCallLength 0x400e45 = some 5))
      have rip : f2.edge.before.RIP = 0x400e45 := BitVec.eq_of_toNat_eq ht.2.1.symm
      have cont : f2.continuation.toNat = 0x400e4a := by
        unfold CallFrame.continuation
        rw [rip, l5]
        rfl
      have key : (site.callPC + 5).toNat = 0x400e4a := ht'.2.1.trans cont
      revert key
      cases site <;> intro key <;> first | rfl | exact absurd key (by decide +kernel)

/-! ## The dispatcher's three branches -/

/-- At the JNE `0x4012bf`, the main caller's trace through `gate_phase`'s entry, with both frames
(`reply_guard_caller_history`, two instructions longer). -/
theorem ready_jne_history (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4012bf) :
    ∃ (site : CallSetup.PhaseCaller) (pre body : List Edge), h = pre ++ body ∧
      body.filterMap parentInstruction =
        ((List.range 4).map site.path.pc ++ [site.callPC,0x400014,0x400016,0x400019,0x400020]) ++
          (List.range 14).map readySealPath.pc ∧
      (∀ x ∈ body, ∃ addr, parentAt x.before addr) ∧
      [0x400025,(site.callPC + 5).toNat] <+: (callStack h).map (fun f => f.continuation.toNat) := by
  let pcs := (List.range 14).map readySealPath.pc
  have keeps : ∀ addr ∈ pcs, gateKeepsFrames addr.toNat = true :=
    List.all_eq_true.mp (by decide +kernel)
  apply (privconst% ProvableZdr.Gate.Proof.ReadySealHistory ProvableZdr.Gate.Proof.phase_caller_trace_history)
    coverage machine pcs rfl keeps inv
  have away : ∀ j : Fin 27, readySealPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  exact NoExceptionalIncoming.visible_history (p := readySealPath)
    ((privconst% ProvableZdr.Gate.Proof.ReadySealHistory ProvableZdr.Gate.Proof.ready_seal_incoming)
      coverage machine) inv
    (fun n lt => away ⟨n,lt⟩) (k := 14) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩

/-- Under the READY caller's chain the JA at `0x4011ba` is taken: `eax = 0x85 - 1 > 5`. -/
theorem ready_ja_taken {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4011ba) (chain : [0x400020, 0x400e45] <+: callSites h) :
    condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by
  have coverage : GateTransferCoverage := Coverage.gateTransferCoverage_local
  have machine : Receive.ReachedMachineInv := fun inv => (parts_of_inv inv).machine
  obtain ⟨site, pre, body, split, recorded, _, frames⟩ := reply_ja_history coverage machine inv sel pc
  have eq := ready_site chain frames
  subst eq
  exact (ready_context ((List.range 10).map replyGuardPath.pc) 19 (by omega) rfl
    (by decide +kernel) inv sel split recorded).2

/-- Under the READY caller's chain the JE at `0x4012b3` is not taken: `edx = 0x85`. -/
theorem ready_je_not_taken {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4012b3) (chain : [0x400020, 0x400e45] <+: callSites h) :
    condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
  have coverage : GateTransferCoverage := Coverage.gateTransferCoverage_local
  have machine : Receive.ReachedMachineInv := fun inv => (parts_of_inv inv).machine
  obtain ⟨site, pre, body, split, recorded, _, frames⟩ :=
    reply_guard_caller_history coverage machine inv sel pc
  have eq := ready_site chain frames
  subst eq
  exact (ready_context ((List.range 12).map readySealPath.pc) 21 (by omega) rfl
    (by decide +kernel) inv sel split recorded).2

/-- Under the READY caller's chain the JNE at `0x4012bf` is not taken: `edx = 0x85`. -/
theorem ready_jne_not_taken {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4012bf) (chain : [0x400020, 0x400e45] <+: callSites h) :
    condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
  have coverage : GateTransferCoverage := Coverage.gateTransferCoverage_local
  have machine : Receive.ReachedMachineInv := fun inv => (parts_of_inv inv).machine
  obtain ⟨site, pre, body, split, recorded, _, frames⟩ := ready_jne_history coverage machine inv sel pc
  have eq := ready_site chain frames
  subst eq
  exact ready_context ((List.range 14).map readySealPath.pc) 23 (by omega) rfl
    (by decide +kernel) inv sel split recorded

/-! ## PID 1 is never on the other arms -/

/-- The PC of an anchor edge at a single-PC anchor span. -/
private theorem anchor_rip {e : Edge} {a : Nat}
    (lo : a ≤ (Machine.ThreadContext.capture e.before).RIP.toNat)
    (hi : (Machine.ThreadContext.capture e.before).RIP.toNat ≤ a) : e.before.RIP.toNat = a :=
  Nat.le_antisymm hi lo

/-- PID 1 is never on row `readyArms`: its last anchor step was one of the dispatcher's three
branches, which under the chain go to `0x4012ad`, `0x4012b9` and `0x4012c5`, off the row. -/
theorem readyArms_never {h s w ctx} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (here : Here s ctx) :
    ¬ ∃ p ∈ readyArms.live, onSpan h ctx p := by
  intro on
  have holds := Row.holds_of_regs readyArms readyArms_closed (by simp [readyArms]) rfl
    (by simp [readyArms]) inv parts past
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, _, _, stay, _⟩ := holds ctx here on
  have anch' : ∃ p ∈ readyArms.anchors, onSpan h0 (Machine.ThreadContext.capture e0.before) p := by
    rcases anch with a | ⟨p, pm, _⟩
    · exact a.2
    · simp [readyArms] at pm
  obtain ⟨p, pm, lo, hi, chain⟩ := anch'
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  have step0 := (anchor_after_edge reach).1
  rw [dec] at step0
  have m0 := inv0.endpoint.refined.machine
  -- the branch's destination is off the row
  have off {d : BitVec 64} (dest : e0.after.RIP = d) (sel : Control.selected e0.after)
      (offRow : (readyArms.live ++ readyArms.anchors).all
        (fun p => !(decide (p.lo ≤ d.toNat) && decide (d.toNat ≤ p.hi))) = true)
      (reached : ReleasePC.reached d.toNat = true) : False := by
    obtain ⟨g, p, pm, pon⟩ := after_anchor_on inv here on hEq stay sel (by rw [dest]; exact reached)
    exact not_on_of_all offRow (congrArg BitVec.toNat dest) ⟨p, pm, pon⟩
  simp only [readyArms, List.mem_cons, List.not_mem_nil, or_false] at pm
  rcases pm with rfl | rfl | rfl
  · have ip0 : e0.before.RIP = 0x4011ba := BitVec.eq_of_toNat_eq (anchor_rip lo hi)
    have flag := ready_ja_taken inv0 sel0 ip0 chain
    obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact (.jcc32 7 0xed) m0 sel0
      (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) step0
    change e0.after.RIP = (if condHolds 7 (StatusFlags.ofRFLAGS e0.before.RFLAGS) then
      (JumpForm.jcc32 7 0xed).target e0.before.RIP
      else BitVec.add e0.before.RIP (BitVec.ofNat 64 6)) at dest
    rw [flag, ip0] at dest
    exact off (d := 0x4012ad) (dest.trans (by decide +kernel))
      (Receive.selected_of_tables sel0 (by unfold KernelTables; rw [ext])) (by decide)
      (by decide +kernel)
  · have ip0 : e0.before.RIP = 0x4012b3 := BitVec.eq_of_toNat_eq (anchor_rip lo hi)
    have flag := ready_je_not_taken inv0 sel0 ip0 chain
    obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact (.jcc32 4 0x1926) m0 sel0
      (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) step0
    change e0.after.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS e0.before.RFLAGS) then
      (JumpForm.jcc32 4 0x1926).target e0.before.RIP
      else BitVec.add e0.before.RIP (BitVec.ofNat 64 6)) at dest
    rw [flag, ip0] at dest
    exact off (d := 0x4012b9) (dest.trans (by decide +kernel))
      (Receive.selected_of_tables sel0 (by unfold KernelTables; rw [ext])) (by decide)
      (by decide +kernel)
  · have ip0 : e0.before.RIP = 0x4012bf := BitVec.eq_of_toNat_eq (anchor_rip lo hi)
    have flag := ready_jne_not_taken inv0 sel0 ip0 chain
    obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact (.jcc32 5 0x4518) m0 sel0
      (by rw [ip0]; decide) (by rw [ip0]; decide) (by rw [ip0]; decide +kernel) step0
    change e0.after.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS e0.before.RFLAGS) then
      (JumpForm.jcc32 5 0x4518).target e0.before.RIP
      else BitVec.add e0.before.RIP (BitVec.ofNat 64 6)) at dest
    rw [flag, ip0] at dest
    exact off (d := 0x4012c5) (dest.trans (by decide +kernel))
      (Receive.selected_of_tables sel0 (by unfold KernelTables; rw [ext])) (by decide)
      (by decide +kernel)

/-- A position some live span of `readyArms` covers is `Never`. -/
theorem readyArms_covers_never {pc : Nat} {k : List Nat} (cov : covers readyArms.live pc k = true) :
    Never (Span.at pc k) := by
  intro h s w inv parts past ctx here on
  obtain ⟨lo, hi, pre⟩ := on
  change pc ≤ ctx.RIP.toNat at lo
  change ctx.RIP.toNat ≤ pc at hi
  obtain ⟨p, pm, ok⟩ := List.any_eq_true.mp cov
  simp only [Span.has, Bool.and_eq_true, decide_eq_true_eq] at ok
  apply readyArms_never inv parts past here
  exact ⟨p, pm, by omega, by omega, (List.isPrefixOf_iff_prefix.mp ok.2).trans pre⟩

/-! ## The other arms' jumps into the READY arm's exits -/

/-- The eight jumps of `gate_phase`'s other arms into the READY arm's exits (`0x402bd8`,
`0x4057e4`) are `Never` under the READY caller's chain. -/
theorem readyExits_never :
    ∀ pc ∈ [0x402bd1, 0x4030db, 0x4030e6, 0x40310c, 0x403221, 0x4032c2, 0x403af8, 0x4057dd],
      Never (Span.at pc [0x400020, 0x400e45]) := by
  have all : [0x402bd1, 0x4030db, 0x4030e6, 0x40310c, 0x403221, 0x4032c2, 0x403af8, 0x4057dd].all
      (fun pc => covers readyArms.live pc [0x400020, 0x400e45]) = true := by decide
  intro pc mem
  exact readyArms_covers_never (List.all_eq_true.mp all pc mem)

end ProvableZdr.Gate.Proof.Pid1Entries
