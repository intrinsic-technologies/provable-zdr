import ProvableZdr.Gate.Proof.Sub.PhaseWindows.BranchSteps
import ProvableZdr.Gate.Proof.Sub.Kept.ReplyOriginCore
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArmCore
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore

/-! # From a wrapper's RET to the result branch (`SleepWindow` code half)

The reusable step of the code half: PID 1 stands at a wrapper's RET with a visible context `ctx`
(after its call completed: `rax` is the result), under the CALL at `call`. Then its next three
own instructions are the RET, the test at `call + 5` and the branch after it, with `rax` the
result throughout, and the branch goes to its target exactly when the test's condition holds on
`ctx.get .rax` (`result_branch_of`). Or the history ends first, PID 1 still visible.

A `ResultSite` names the wrapper's RET, the CALL, the test and the branch; its fields are the
checks of the measured code (`decide`). The instances are the three closes after the fork and
the sleep's EINTR test (`Sites.lean`).

`next_own_of`: adapted from Proof/Sub/Kept/ReplyOrigin.lean:110-140 (`next_own`), with the
machine invariant a parameter and the skipped edges' idleness in the conclusion. -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Census.Prov Sub.Kept

/-- The machine invariant at the source of every edge of `h`. -/
abbrev MachineAlong (h : List Edge) : Prop :=
  ∀ {pre x tail}, h = pre ++ x :: tail → MachineInv x.before

/-- The engine's parts at the source of every edge of `h`. -/
abbrev PartsAlong (h : List Edge) : Prop :=
  ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before

theorem MachineAlong.of_inv (machine : Receive.ReachedMachineInv) {h s w}
    (inv : Invariant installed h s w) : MachineAlong h := by
  intro pre x tail split
  obtain ⟨_, prior⟩ := inv_split inv split
  exact machine prior

theorem MachineAlong.of_src {h s} (src : SourceFacts h s) : MachineAlong h :=
  fun split => (src_prefix src split).machine

theorem PartsAlong.of_src {h s} (src : SourceFacts h s) : PartsAlong h :=
  past_of_src src

/-- From a visible context of PID 1 at the start of a stretch of the history, PID 1 keeps it to
the end, or its next own instruction in the stretch starts from it. The edges skipped are not
PID 1's instructions. -/
theorem next_own_along {h s w} (machine : MachineAlong h) (inv : Invariant installed h s w) :
    ∀ (L A : List Edge) {ctx : ThreadContext}, h = A ++ L →
      Control.scrubContext (L.head?.elim s Edge.before) = some ctx →
      (Control.scrubContext s = some ctx ∧ ∀ z ∈ L, parentInstruction z = none) ∨
      ∃ B y C, L = B ++ y :: C ∧ Control.scrubContext y.before = some ctx ∧
        parentInstruction y ≠ none ∧ ∀ z ∈ B, parentInstruction z = none
  | [], _, _, _, shown => .inl ⟨shown, fun _ m => nomatch m⟩
  | y :: C, A, ctx, split, shown => by
    change Control.scrubContext y.before = some ctx at shown
    cases who : parentInstruction y with
    | some q =>
      exact .inr ⟨[], y, C, rfl, shown, by rw [who]; exact Option.some_ne_none q,
        fun _ m => nomatch m⟩
    | none =>
      obtain ⟨_, invY⟩ := inv_split inv split
      have reach : Reached installed (A ++ y :: C) s := split ▸ inv.reached
      obtain ⟨step, next⟩ := after_edge reach
      have keep := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed invY (machine split)
        step who shown
      have start : Control.scrubContext (C.head?.elim s Edge.before) = some ctx := by
        rcases next with ⟨rfl, rfl⟩ | ⟨z, post, rfl, zb⟩
        · exact keep
        · change Control.scrubContext z.before = some ctx
          rw [zb]
          exact keep
      rcases next_own_along machine inv C (A ++ [y]) (by simp [split]) start with
        ⟨same, idle⟩ | ⟨B, z, D, eq, sh, own, idle⟩
      · refine .inl ⟨same, fun z m => ?_⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact who
        · exact idle z m
      · refine .inr ⟨y :: B, z, D, by rw [eq]; rfl, sh, own, fun z' m => ?_⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact who
        · exact idle z' m

/-- `next_own_along` with the machine invariant at every reached state. -/
theorem next_own_of (machine : Receive.ReachedMachineInv) {h s w} (inv : Invariant installed h s w) :
    ∀ (L A : List Edge) {ctx : ThreadContext}, h = A ++ L →
      Control.scrubContext (L.head?.elim s Edge.before) = some ctx →
      (Control.scrubContext s = some ctx ∧ ∀ z ∈ L, parentInstruction z = none) ∨
      ∃ B y C, L = B ++ y :: C ∧ Control.scrubContext y.before = some ctx ∧
        parentInstruction y ≠ none ∧ ∀ z ∈ B, parentInstruction z = none :=
  next_own_along (MachineAlong.of_inv machine inv) inv

/-! ## PID 1's own instruction -/

theorem own_selected {y : Edge} (own : parentInstruction y ≠ none) :
    ∃ i, y.decision = .run i ∧ Control.selected y.before := by
  unfold parentInstruction at own
  split at own
  · rename_i i hd
    split at own
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq] at c
      exact ⟨i, hd, c.1, c.2⟩
    · exact absurd rfl own
  · exact absurd rfl own

/-- An idle edge keeps the call stack. -/
theorem idle_keep {z : Edge} (idle : parentInstruction z = none) : stackChange z = .keep := by
  unfold stackChange
  cases hd : z.decision with
  | run i =>
    simp only []
    split
    · rename_i c
      obtain ⟨⟨cur, user⟩, _⟩ := c
      unfold parentInstruction at idle
      rw [hd] at idle
      simp [cur, user] at idle
    · rfl
  | _ => rfl

theorem callStack_idle : ∀ {A B : List Edge}, (∀ z ∈ B, parentInstruction z = none) →
    callStack (A ++ B) = callStack A
  | A, [], _ => by rw [List.append_nil]
  | A, z :: B, idle => by
    have rest := callStack_idle (A := A ++ [z]) (B := B) (fun z' m => idle z' (List.mem_cons_of_mem _ m))
    rw [show A ++ z :: B = (A ++ [z]) ++ B by simp, rest, callStack_snoc,
      idle_keep (idle z List.mem_cons_self)]
    rfl

theorem callSites_idle {A B : List Edge} (idle : ∀ z ∈ B, parentInstruction z = none) :
    callSites (A ++ B) = callSites A := by
  unfold callSites; rw [callStack_idle idle]

/-- The visible context of a selected PID 1 is its captured state. -/
theorem shown_capture {s : KernelState} {ctx : ThreadContext} (sel : Control.selected s)
    (shown : Control.scrubContext s = some ctx) : ctx = ThreadContext.capture s :=
  Option.some.inj (shown.symm.trans (Control.activeContext sel.1 sel.2))

/-! ## The site -/

/-- A wrapper RET back to a CALL whose continuation tests `rax`, and the branch after the test. -/
structure ResultSite where
  ret : BitVec 64
  call : Nat
  test : Test
  cc : BitVec 4
  target : BitVec 64
  fall : BitVec 64
  take : BitVec 64 → Bool
  retReached : ReleasePC.reached ret.toNat = true
  retKind : All.allEntries.all (fun p => p.1 != ret || isRetKind p.2) = true
  retRegs : ∃ assigned, regsAt ret.toNat = some assigned ∧ X86.Syntax.Reg.rax ∉ assigned
  callLen : gateCallLength call = some 5
  cont : test.pc.toNat = call + 5
  run : BranchRun test.next cc target fall
  take_ok : ∀ v f, test.Flags v f → condHolds cc f = take v

private abbrev rax : Operand 64 := .reg 0

theorem rax_read (s : KernelState) : rax.read s = s.regValue .rax := rfl

/-- The RET of the site: the kernel's task kept selected, `rax` kept, and the test next. -/
theorem ret_step_at (site : ResultSite)
    {h s w i u es} (inv : Invariant installed h s w) (pts : Parts h s) (active : Control.selected s)
    (ip : s.RIP = site.ret) (top : [site.call] <+: callSites h)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.regValue .rax = s.regValue .rax ∧ u.RIP = site.test.pc := by
  have reached : ReleasePC.reached s.RIP.toNat = true := by rw [ip]; exact site.retReached
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
  have spec := specFn inv active rfl step
  have isRet := List.all_eq_true.mp site.retKind _ mem
  rw [ip] at isRet
  simp only [bne_self_eq_false, Bool.false_or] at isRet
  obtain rfl := isRetKind_eq isRet
  obtain ⟨row, holds, next⟩ := spec
  have selU : Control.selected u := ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
  obtain ⟨assigned, found, notIn⟩ := site.retRegs
  have keep := regSpec_of_regsAt found inv active (by rw [ip]) step .rax notIn
  obtain ⟨_, f, tail, cs, _, urip⟩ := Kept.ret_target inv pts active mem holds next
  have head : f.edge.before.RIP.toNat = site.call := by
    unfold callSites at top
    rw [cs] at top
    obtain ⟨t, eq⟩ := top
    simp only [List.map_cons, List.singleton_append, List.cons.injEq] at eq
    exact eq.1.symm
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin (h := h) (f := f) (by rw [cs]; exact List.mem_cons_self)
  rw [head, site.callLen] at len
  have l5 : f.length = 5 := (Option.some.inj len).symm
  refine ⟨selU, keep, ?_⟩
  rw [urip]
  apply BitVec.eq_of_toNat_eq
  obtain ⟨_, _, _, contEq⟩ := frame_fn inv (f := f) (by rw [cs]; exact List.mem_cons_self)
  rw [contEq, l5, site.cont]
  change f.edge.before.RIP.toNat + 5 = _
  rw [head]

theorem own_pc {y : Edge} (own : parentInstruction y ≠ none) : parentInstruction y = some y.before.RIP := by
  unfold parentInstruction at own ⊢
  split at own
  · split at own
    · rename_i c; simp only [c, ↓reduceIte]
    · exact absurd rfl own
  · exact absurd rfl own

theorem selected_of_external {s u : KernelState} (ext : u.external = s.external)
    (sel : Control.selected s) : Control.selected u := by
  unfold Control.selected at sel ⊢; rw [ext]; exact sel

/-- The context after `y`, at the head of the rest of the history (or at its end). -/
theorem shown_next {C : List Edge} {y : Edge} {s : KernelState}
    (next : (C = [] ∧ s = y.after) ∨ ∃ x post, C = x :: post ∧ x.before = y.after)
    (sel : Control.selected y.after) :
    Control.scrubContext (C.head?.elim s Edge.before) = some (ThreadContext.capture y.after) := by
  rcases next with ⟨rfl, rfl⟩ | ⟨z, post, rfl, zb⟩
  · exact Control.activeContext sel.1 sel.2
  · change Control.scrubContext z.before = _; rw [zb]; exact Control.activeContext sel.1 sel.2

/-- The reusable step of the code half: from PID 1's visible context `ctx` at the site's RET, at
the start of the stretch `L` after `A`, with the site's CALL on top of the stack. PID 1 still
shows a context at the end of the history, or its next three own instructions are the RET, the
test and the branch (no other own instruction between them), and the branch lands on the target
exactly when `take` holds of `ctx`'s `rax`. After the branch PID 1 is still selected, with the
test's flags (a second branch on the same flags, as the fork's `je`, reads them). -/
theorem result_branch_along (site : ResultSite) {h s w} (machine : MachineAlong h)
    (parts : PartsAlong h) (inv : Invariant installed h s w) {A L : List Edge} {ctx : ThreadContext}
    (split : h = A ++ L) (shown : Control.scrubContext (L.head?.elim s Edge.before) = some ctx)
    (atRet : ctx.RIP = site.ret) (top : [site.call] <+: callSites A) :
    (∃ c, Control.scrubContext s = some c) ∨
      ∃ B y C, L = B ++ y :: C ∧ parentInstruction y = some site.test.next ∧
        Control.selected y.before ∧
        y.after.RIP = (if site.take (ctx.get .rax) then site.target else site.fall) ∧
        Control.selected y.after ∧
        site.test.Flags (ctx.get .rax) (StatusFlags.ofRFLAGS y.after.RFLAGS) := by
  -- the RET
  rcases next_own_along machine inv L A split shown with ⟨same, -⟩ | ⟨B1, y1, C1, eq1, sh1, own1, idle1⟩
  · exact .inl ⟨_, same⟩
  obtain ⟨i1, d1, sel1⟩ := own_selected own1
  have c1 := shown_capture sel1 sh1
  have split1 : h = (A ++ B1) ++ y1 :: C1 := by rw [split, eq1]; simp
  obtain ⟨_, inv1⟩ := inv_split inv split1
  obtain ⟨step1, next1⟩ := after_edge (split1 ▸ inv.reached)
  rw [d1] at step1
  have ip1 : y1.before.RIP = site.ret := by rw [← atRet, c1]; rfl
  have top1 : [site.call] <+: callSites (A ++ B1) := by rw [callSites_idle idle1]; exact top
  obtain ⟨selU1, rax1, rip1⟩ := ret_step_at site inv1 (parts split1) sel1 ip1 top1 step1
  -- the test
  have split1' : h = ((A ++ B1) ++ [y1]) ++ C1 := by rw [split1]; simp
  rcases next_own_along machine inv C1 _ split1' (shown_next next1 selU1) with
    ⟨same, -⟩ | ⟨B2, y2, C2, eq2, sh2, own2, _⟩
  · exact .inl ⟨_, same⟩
  obtain ⟨i2, d2, sel2⟩ := own_selected own2
  have c2 := shown_capture sel2 sh2
  have split2 : h = (((A ++ B1) ++ [y1]) ++ B2) ++ y2 :: C2 := by rw [split1', eq2]; simp
  obtain ⟨_, inv2⟩ := inv_split inv split2
  obtain ⟨step2, next2⟩ := after_edge (split2 ▸ inv.reached)
  rw [d2] at step2
  have ip2 : y2.before.RIP = site.test.pc := by
    rw [← rip1]; exact (congrArg ThreadContext.RIP c2).symm
  have gpr2 : y2.before.GPR = y1.after.GPR := (congrArg ThreadContext.GPR c2).symm
  obtain ⟨-, rip2, ext2, flags2⟩ := test_step inv2 sel2 site.test ip2 step2
  have selU2 : Control.selected y2.after := selected_of_external ext2 sel2
  -- the branch
  have split2' : h = ((((A ++ B1) ++ [y1]) ++ B2) ++ [y2]) ++ C2 := by rw [split2]; simp
  rcases next_own_along machine inv C2 _ split2' (shown_next next2 selU2) with
    ⟨same, -⟩ | ⟨B3, y3, C3, eq3, sh3, own3, _⟩
  · exact .inl ⟨_, same⟩
  obtain ⟨i3, d3, sel3⟩ := own_selected own3
  have c3 := shown_capture sel3 sh3
  have split3 : h = (((((A ++ B1) ++ [y1]) ++ B2) ++ [y2]) ++ B3) ++ y3 :: C3 := by
    rw [split2', eq3]; simp
  obtain ⟨_, inv3⟩ := inv_split inv split3
  obtain ⟨step3, -⟩ := after_edge (split3 ▸ inv.reached)
  rw [d3] at step3
  have ip3 : y3.before.RIP = site.test.next := by
    rw [← rip2]; exact (congrArg ThreadContext.RIP c3).symm
  have fl3 : y3.before.RFLAGS = y2.after.RFLAGS := (congrArg ThreadContext.RFLAGS c3).symm
  obtain ⟨-, ext3, flEq, dest⟩ := site.run inv3 sel3 ip3 step3
  have value : rax.read y2.before = ctx.get .rax := by
    rw [rax_read]
    change y2.before.GPR[0] = _
    rw [gpr2]
    change y1.after.regValue .rax = _
    rw [rax1, c1]
    rfl
  have flags3 : site.test.Flags (ctx.get .rax) (StatusFlags.ofRFLAGS y3.after.RFLAGS) := by
    rw [flEq, fl3, ← value]; exact flags2
  rw [fl3, site.take_ok _ _ flags2, value] at dest
  refine .inr ⟨B1 ++ y1 :: B2 ++ y2 :: B3, y3, C3, ?_, by rw [own_pc own3, ip3], sel3, dest,
    selected_of_external ext3 sel3, flags3⟩
  rw [eq1, eq2, eq3]; simp

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
