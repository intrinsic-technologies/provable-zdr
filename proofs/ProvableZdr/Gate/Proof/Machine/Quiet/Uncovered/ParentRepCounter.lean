import ProvableZdr.Gate.Proof.Sub.Kept.Edge
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Walk
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkFlagsBase
import ProvableZdr.Gate.Contracts.Wire.ReplyCounterLoad
import ProvableZdr.Gate.Contracts.Wire.ReplyCounterChecks
import ProvableZdr.Gate.Contracts.Wire.ReplyCounter
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

/-! # The REP arm's SESSION counter at its store

The REP arm commits the incremented counter with the chain

```
0x400f8e  mov rax,[0x5510d0]
0x400f95  cmp rax,-1
0x400f99  je  0x4009a6        (falls through)
0x400f9f  inc rax
0x400fa2  mov [0x5510d0],rax
```

`rep_counter_rax` states the chain's result at the store's source. Each instruction has a
single predecessor in the census, so PID 1's last own step is the one before it
(`Sub.Pid1FdSources.setter_own`), and PID 1 sat idle, showing the same context, since then.
The four instructions write no memory (`GateCase.reply_counter_*`). Over an idle gap other
tasks and the kernel run, and the kernel's writes for PID 1 need a call PID 1 carries, which a
shown context does not (`idle_bytes`, from `Sub.Kept.peer_step_bytes`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources

/-- The SESSION counter's bytes. -/
private def CounterByte (a : Nat) : Prop := 0x5510d0 ≤ a ∧ a < 0x5510d8

private theorem counter_bss : ∀ a, CounterByte a → 0x408000 ≤ a ∧ a < 0x554728 :=
  fun _ q => ⟨by have := q.1; omega, by have := q.2; omega⟩

/-- PID 1's BSS bytes `Q` are kept over a tail on which PID 1 shows one context and does not
run: a step of another task, or the kernel's for another task, writes PID 1's memory only for a
call PID 1 carries. -/
theorem idle_bytes {Q : Nat → Prop} (bss : ∀ a, Q a → 0x408000 ≤ a ∧ a < 0x554728)
    {ctx : ThreadContext} : ∀ (n : Nat) {h : List Edge} {s : KernelState} {w : Cursor},
    h.length ≤ n → Invariant installed h s w → SourceFacts h s →
    ∀ {pre : List Edge} {x : Edge} {post : List Edge}, h = pre ++ x :: post → Unmoved ctx post →
    ∀ a, Q a → Control.gateByte s a = Control.gateByte x.after a := by
  intro n
  induction n with
  | zero =>
    intro h s w len _ _ pre x post split
    subst split
    simp at len
  | succ n ih =>
    intro h s w len inv src pre x post split idle
    cases hreach : inv.reached with
    | boot _ loaded => simp at split
    | @snoc hist st d _ es _ step =>
      rcases snoc_split split with ⟨post', hsplit, rfl⟩ | ⟨_, rfl, rfl⟩
      · have shown := (idle ⟨st, d, s, es⟩ (by simp)).1
        have notOwn := (idle ⟨st, d, s, es⟩ (by simp)).2
        obtain ⟨v, prior⟩ := inv_at inv (pre := hist) (x := ⟨st, d, s, es⟩) (tail := []) rfl
        have srcP := src_at src (pre := hist) (x := ⟨st, d, s, es⟩) (tail := []) rfl
        have before := ih (by simp at len; omega) prior srcP hsplit
          (fun y m => idle y (by simp [m]))
        intro a q
        rw [← before a q]
        exact peer_step_bytes bss prior (Sub.Pid1FdSources.parts_of_src srcP) step
          (fun i di sel => notOwn ⟨i, di, sel⟩)
          (fun call => (not_carries_of_shown shown (TaskAt.lookup call.toTaskAt)
            (.inl (pending_phase call))).elim)
          (fun _ _ wait found phase => (not_carries_of_shown shown found (.inr (.inl ⟨wait, phase⟩))).elim)
          a q
      · intro a q
        rfl

private theorem gateByte_of_ext {s u : KernelState} (ext : u.external = s.external) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  unfold Control.gateByte
  rw [ext]

/-- PID 1's own step that set the context of `s`, from its single predecessor `q`. The context is
the step's result, and the counter's bytes are those at its end. -/
private theorem back {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {p q : Nat} (pc : s.RIP.toNat = p) (ok : incomingOnly p [q] = true)
    (notSys : Coverage.syscallRows.all (fun r => r.1 + 2 != p) = true) :
    ∃ (pre : List Edge) (x : Edge) (j : StepInputs) (c : Cursor), Invariant installed pre x.before c ∧
      SourceFacts pre x.before ∧ Control.selected x.before ∧ x.before.RIP.toNat = q ∧
      Engine.step P x.before (.run j) = .next x.after x.events ∧
      ThreadContext.capture x.after = ThreadContext.capture s ∧
      ∀ a, CounterByte a → Control.gateByte s a = Control.gateByte x.after a := by
  obtain ⟨pre, x, post, j, split, dj, selX, inQ, set, idle⟩ :=
    setter_own inv src sel (pc ▸ ok) (pc ▸ notSys)
  obtain ⟨c, invX⟩ := inv_at inv split
  have stepX := step_at inv split
  rw [dj] at stepX
  have active := Sub.MTruncate.own_selected invX selX stepX set
  exact ⟨pre, x, j, c, invX, src_at src split, selX, List.mem_singleton.mp inQ, stepX,
    Option.some.inj ((Control.activeContext active.1 active.2).symm.trans set),
    idle_bytes counter_bss h.length (Nat.le_refl _) inv src split idle⟩

/-- At the REP arm's counter store, RAX holds the stored counter plus one, and the stored counter
is not all ones (`je` fell through). -/
theorem rep_counter_rax {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400fa2) :
    s.regValue .rax = memLoad s.external 0x5510d0 64 + 1 ∧ memLoad s.external 0x5510d0 64 ≠ -1 := by
  -- `inc rax`
  obtain ⟨_, x4, j4, _, inv4, src4, sel4, pc4, step4, cap4, keep4⟩ :=
    back inv src sel pc (q := 0x400f9f) (by decide +kernel) (by decide +kernel)
  obtain ⟨_, run4, _, val4, ext4⟩ := GateCase.reply_counter_increment inv4 sel4
    (BitVec.eq_of_toNat_eq pc4) j4
  cases (Step.Result.next.inj (run4.symm.trans step4)).1
  -- `je`
  have at4 : x4.before.RIP.toNat = 0x400f9f := pc4
  obtain ⟨_, x3, j3, _, inv3, src3, sel3, pc3, step3, cap3, keep3⟩ :=
    back inv4 src4 sel4 at4 (q := 0x400f99) (by decide +kernel) (by decide +kernel)
  obtain ⟨_, run3, dest3, val3, ext3⟩ := GateCase.reply_counter_branch inv3 sel3
    (BitVec.eq_of_toNat_eq pc3) j3
  cases (Step.Result.next.inj (run3.symm.trans step3)).1
  have fell : condHolds 4 (StatusFlags.ofRFLAGS x3.before.RFLAGS) = false := by
    have rip : x3.after.RIP = x4.before.RIP := congrArg ThreadContext.RIP cap3
    cases cond : condHolds 4 (StatusFlags.ofRFLAGS x3.before.RFLAGS)
    · rfl
    · simp only [cond, ↓reduceIte] at dest3
      have := congrArg BitVec.toNat (dest3.symm.trans rip)
      rw [at4] at this
      exact absurd this (by decide)
  -- `cmp rax,-1`
  obtain ⟨_, x2, j2, _, inv2, src2, sel2, pc2, step2, cap2, keep2⟩ :=
    back inv3 src3 sel3 pc3 (q := 0x400f95) (by decide +kernel) (by decide +kernel)
  obtain ⟨_, run2, _, val2, ext2, zf⟩ := GateCase.reply_counter_compare_flags inv2 sel2
    (BitVec.eq_of_toNat_eq pc2) j2
  cases (Step.Result.next.inj (run2.symm.trans step2)).1
  have flags : x3.before.RFLAGS = x2.after.RFLAGS := (congrArg ThreadContext.RFLAGS cap2).symm
  -- `mov rax,[0x5510d0]`
  obtain ⟨_, x1, j1, _, inv1, _, sel1, pc1, step1, cap1, keep1⟩ :=
    back inv2 src2 sel2 pc2 (q := 0x400f8e) (by decide +kernel) (by decide +kernel)
  obtain ⟨_, run1, _, val1, ext1⟩ := GateCase.reply_counter_load inv1 sel1
    (BitVec.eq_of_toNat_eq pc1) j1
  cases (Step.Result.next.inj (run1.symm.trans step1)).1
  -- the counter, from the load to the store
  have kept : ∀ i < 64 / 8, Control.gateByte s ((0x5510d0 : BitVec 64).toNat + i) =
      Control.gateByte x1.before ((0x5510d0 : BitVec 64).toNat + i) := by
    intro i lt
    have q : CounterByte ((0x5510d0 : BitVec 64).toNat + i) :=
      ⟨by show 0x5510d0 ≤ 0x5510d0 + i; omega, by show 0x5510d0 + i < 0x5510d8; omega⟩
    rw [keep4 _ q, gateByte_of_ext ext4, keep3 _ q, gateByte_of_ext ext3, keep2 _ q,
      gateByte_of_ext ext2, keep1 _ q, gateByte_of_ext ext1]
  have word : memLoad s.external 0x5510d0 64 = memLoad x1.before.external 0x5510d0 64 :=
    Receive.memLoad_of_gateByte_eq inv1.endpoint.refined.machine sel1 inv.endpoint.refined.machine sel
      (by decide) (by decide) (by decide) kept
  have rax2 : x2.before.regValue .rax = memLoad s.external 0x5510d0 64 := by
    rw [word, ← val1]
    exact congrArg (fun c => c.get .rax) cap1.symm
  have rax3 : x3.before.regValue .rax = x2.before.regValue .rax := by
    rw [← val2]
    exact congrArg (fun c => c.get .rax) cap2.symm
  have rax4 : x4.before.regValue .rax = x3.before.regValue .rax := by
    rw [← val3]
    exact congrArg (fun c => c.get .rax) cap3.symm
  have raxS : s.regValue .rax = x4.before.regValue .rax + 1 := by
    rw [← val4]
    exact congrArg (fun c => c.get .rax) cap4.symm
  refine ⟨by rw [raxS, rax4, rax3, rax2], fun all => ?_⟩
  have zero : (StatusFlags.ofRFLAGS x3.before.RFLAGS).ZF = true := by
    rw [flags, zf, rax2, all]
    rfl
  have cc : condHolds 4 (StatusFlags.ofRFLAGS x3.before.RFLAGS) = true := by
    simp only [condHolds, zero]
    rfl
  rw [fell] at cc
  exact absurd cc (by decide)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
