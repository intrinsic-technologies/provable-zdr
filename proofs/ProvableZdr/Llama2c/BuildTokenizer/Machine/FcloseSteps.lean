import ProvableZdr.Llama2c.BuildTokenizer.Machine.FcloseClosure
import ProvableZdr.Llama2c.Musl.Stdio.FcloseStart
import ProvableZdr.Llama2c.Musl.Stdio.FcloseRelease
import ProvableZdr.Llama2c.Musl.Stdio.FcloseFree
import ProvableZdr.Llama2c.Musl.Stdio.FcloseNull
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Main.Cleanup.FreeLog
import ProvableZdr.Llama2c.Main.Cleanup.Receipts

/-! Straight-line block-by-block walks with `StepsAll` and `NoAlloc` for the
    non-syscall, non-nontrivial-free segments of `build_tokenizer`'s `fclose`:

    - **Stage 1 (`fcloseStartWalk`):** `fclose` b0 → b1 → `fflush` (b0,b1,b2,b5,b7,b8,b9)
      → `fclose` b2 → `__stdio_close` b0 (`0x40ef09`).
    - **Stage 3 (`fcloseUnlinkWalk`):** `fclose` b3 → b4 → b12 → `__unlist_locked_file`
      → b13 → `__ofl_lock`/`__lock` → b14..b19 (list repair) → `__ofl_unlock`/`__unlock`
      → b20 → `free(NULL)` b0 (`0x406127`).
    - **Stage 4a (`freeNullWalk`):** 4-instruction `free(NULL)` (`free` b0 →
      `__libc_free` b0 → b38 → RET `fclose` b21 `0x4084cd`), tracking `FreeLog`,
      sealing `WalkReceipts`, `Released`, and `HeapAt`, while keeping exact
      `TimersExpired` memory.
    - **Stage 4b (`dispatchFileWalk`):** `fclose` b21 → `free(fp)` b0 (`0x406127`).
    - **Stage 6 (`fcloseFinishWalk`):** `fclose` b22 → b5 → RET `build_tokenizer`
      b21 (`0x4044db`). -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open Composition.CallLegs.LocalExpiry
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng Musl.Stdio Img StackWords

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

/-! ### 0. Shared `NoAlloc`, stack-append, and lookup helpers -/

/-- No prefix in the closed interval `start .. finish` enters `malloc` (`0x40639d`)
    or `calloc` (`0x406040`). -/
def NoAlloc (l : Launch) (start finish : List Decision) : Prop :=
  ∀ q, start <+: q → q <+: finish →
    (atPrefix l q).RIP ≠ 0x40639d ∧ (atPrefix l q).RIP ≠ 0x406040

theorem noAlloc_trans {l a b c} (_hab : a <+: b) (hbc : b <+: c)
    (h1 : NoAlloc l a b) (h2 : NoAlloc l b c) : NoAlloc l a c := by
  intro q haq hqc
  by_cases le : q.length ≤ b.length
  · exact h1 q haq (List.prefix_of_prefix_length_le hqc hbc le)
  · exact h2 q (List.prefix_of_prefix_length_le hbc hqc (Nat.le_of_not_ge le)) hqc

theorem noAlloc_of_outside {l start p} (out : OutsidePrefix l start p)
    (endNe : (atPrefix l (start ++ p)).RIP ≠ 0x40639d ∧ (atPrefix l (start ++ p)).RIP ≠ 0x406040) :
    NoAlloc l start (start ++ p) := by
  intro q hsq hqe
  by_cases lt : q.length < (start ++ p).length
  · obtain ⟨front, rfl⟩ := hsq
    obtain ⟨rest, eq⟩ := hqe
    have parts : p = front ++ rest :=
      List.append_cancel_left (by simpa only [List.append_assoc] using eq.symm)
    cases rest with
    | nil => simp [parts] at lt
    | cons d back =>
      have away := out.away front d back parts
      dsimp only at away
      unfold publicRequest at away
      constructor
      · intro h; change (Machine.ThreadContext.capture (atPrefix l (start ++ front))).RIP = 0x40639d at h; rw [h] at away; simp at away
      · intro h; change (Machine.ThreadContext.capture (atPrefix l (start ++ front))).RIP = 0x406040 at h; rw [h] at away; simp at away
  · have eq : q = start ++ p := hqe.eq_of_length_le (Nat.le_of_not_lt lt)
    exact eq ▸ endNe

private theorem straightBlk {F target} {f : Sym} {b : Nat}
    {c} {stk : List (Frame KernelData)} {u : Thread KernelData}
    (fn : image.func f = some F)
    (go : (⟨f, b, 0, c, stk⟩ : Thread KernelData).blockStep image = .next u)
    (pos : 0 < (F.counts b).length) (hnf : FcloseNonFreeBlock f b = true)
    (loc : ExpiryLocal code c.body)
    (ht : target = 0x40ef09 ∨ target = 0x406127 ∨ target = 0x4044db) :
    StepsAll (StraightStep target) (StepsN.of_blockStep fn go) :=
  straightBlockStep fn go rfl pos hnf loc ht

private theorem straightSingleBlk {F n target} {f : Sym} {b : Nat}
    {c} {stk : List (Frame KernelData)} {u : Thread KernelData}
    (fn : image.func f = some F)
    (walk : StepsN image n ⟨f, b, 0, c, stk⟩ u)
    (hle : n ≤ (F.counts b).length) (hnf : FcloseNonFreeBlock f b = true)
    (loc : ExpiryLocal code c.body)
    (ht : target = 0x40ef09 ∨ target = 0x406127 ∨ target = 0x4044db) :
    StepsAll (StraightStep target) walk :=
  straightSingleBlock fn walk rfl hle hnf loc ht

private theorem heapInv_timers {E : HeapEnv} {H : HeapState} {a b : KernelData}
    (inv : HeapInv E a H) (times : TimersExpired a b) : HeapInv E b H := by
  induction times with
  | refl => exact inv
  | expire _ _ _ _ _ ih => exact ih inv.expired

private theorem thread_step_append {u mid : Thread KernelData}
    (step : u.step image = .next mid) (s : List (Frame KernelData)) :
    (u.withStack (u.stack ++ s)).step image = .next (mid.withStack (mid.stack ++ s)) := by
  have h1 := (StepsN.succ step (.zero mid)).append s
  cases h1 with
  | succ s' r' => cases r'; exact s'

private theorem stepsAll_append {P : Thread KernelData → Prop} {n} {a b : Thread KernelData}
    {walk : StepsN image n a b}
    (h : StepsAll P walk) (s : List (Frame KernelData))
    (stable : ∀ t, P t → P (t.withStack (t.stack ++ s))) :
    StepsAll P (walk.append s) := by
  induction walk with
  | zero => exact StepsAll.zero
  | @succ m u mid v step rest ih =>
    have s' := thread_step_append step s
    exact StepsAll.succ (step := s') (rest := rest.append s)
      (stable u (StepsAll.head (step := step) (rest := rest) h))
      (ih (StepsAll.tail (step := step) (rest := rest) h))

private theorem straightStep_withStack {target t stk} (h : StraightStep target t) :
    StraightStep target (t.withStack stk) := h

private theorem lookupUnlist :
    image.func "__unlist_locked_file" = some (Fn.__unlist_locked_file.ir place___unlist_locked_file) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__unlist_locked_file.fn, place___unlist_locked_file⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__unlist_locked_file")) rfl

private theorem lookupOflLock :
    image.func "__ofl_lock" = some (Fn.__ofl_lock.ir place___ofl_lock) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__ofl_lock")) rfl

private theorem lookupOflUnlock :
    image.func "__ofl_unlock" = some (Fn.__ofl_unlock.ir place___ofl_unlock) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__ofl_unlock")) rfl

private theorem lookupLock :
    image.func "__lock" = some (Fn.__lock.ir place___lock) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__lock.fn, place___lock⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__lock")) rfl

private theorem lookupUnlock :
    image.func "__unlock" = some (Fn.__unlock.ir place___unlock) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__unlock.fn, place___unlock⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__unlock")) rfl

private theorem lookupFree :
    image.func "free" = some (Fn.free.ir place_free) :=
  FileHeap.publicLookup true

private theorem lookupLibcFree :
    image.func "__libc_free" = some (Fn.__libc_free.ir place___libc_free) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__libc_free.fn, place___libc_free⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__libc_free")) rfl

private theorem fcloseLoc (b : Nat) (h : FcloseStraightBlock "fclose" b = true) {body}
    (hb : (Fn.fclose.ir place_fclose).blocks b = some body) : ExpiryLocal code body :=
  straightEntryLocal h (e := ⟨Fn.fclose.fn, place_fclose⟩) rfl hb

private theorem fflushLoc (b : Nat) (h : FcloseStraightBlock "fflush" b = true) {body}
    (hb : (Fn.fflush.ir place_fflush).blocks b = some body) : ExpiryLocal code body :=
  straightEntryLocal h (e := ⟨Fn.fflush.fn, place_fflush⟩) rfl hb

private theorem unlistLoc : ExpiryLocal code (Fn.__unlist_locked_file.b0 place___unlist_locked_file) :=
  straightEntryLocal (f := "__unlist_locked_file") (b := 0) (by decide)
    (e := ⟨Fn.__unlist_locked_file.fn, place___unlist_locked_file⟩) rfl rfl

private theorem oflLockLoc (b : Nat) (h : FcloseStraightBlock "__ofl_lock" b = true) {body}
    (hb : (Fn.__ofl_lock.ir place___ofl_lock).blocks b = some body) : ExpiryLocal code body :=
  straightEntryLocal h (e := ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩) rfl hb

private theorem oflUnlockLoc : ExpiryLocal code (Fn.__ofl_unlock.b0 place___ofl_unlock) :=
  straightEntryLocal (f := "__ofl_unlock") (b := 0) (by decide)
    (e := ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩) rfl rfl

private theorem lockLoc (b : Nat) (h : FcloseStraightBlock "__lock" b = true) {body}
    (hb : (Fn.__lock.ir place___lock).blocks b = some body) : ExpiryLocal code body :=
  straightEntryLocal h (e := ⟨Fn.__lock.fn, place___lock⟩) rfl hb

private theorem unlockLoc (b : Nat) (h : FcloseStraightBlock "__unlock" b = true) {body}
    (hb : (Fn.__unlock.ir place___unlock).blocks b = some body) : ExpiryLocal code body :=
  straightEntryLocal h (e := ⟨Fn.__unlock.fn, place___unlock⟩) rfl hb

private theorem freeB0Loc : ExpiryLocal code (Fn.free.b0 place_free) :=
  straightEntryLocal (f := "free") (b := 0) (by decide)
    (e := ⟨Fn.free.fn, place_free⟩) rfl rfl

private theorem libcFreeLoc (b : Nat) (h : FcloseStraightBlock "__libc_free" b = true) {body}
    (hb : (Fn.__libc_free.ir place___libc_free).blocks b = some body) : ExpiryLocal code body :=
  straightEntryLocal h (e := ⟨Fn.__libc_free.fn, place___libc_free⟩) rfl hb

private theorem thread_withStore_self_steps (t : Thread KernelData) :
    t = t.withStore t.cursor.store := by
  cases t with | mk _ _ _ cur _ => cases cur; rfl

/-! ### 1. Stage 1: `fclose` b0 → `__stdio_close` b0 (`0x40ef09`) -/

private theorem fflushEmptyStepsAll {c inner : Call}
    (h : Fflush.EmptyRoom inner) (child : Fclose.Child c inner (Fclose.pushed c) Fclose.flushPC)
    (wr : Writable code (Fclose.pushed c) (Fclose.childSlot c) 8)
    (s : List (Frame KernelData)) :
    ∃ (n : Nat) (o : Fflush.Out), n ≤ 30 ∧
      ∃ walk : StepsN image n
        (Fflush.block 0 Fn.fflush.b0 inner.args inner.mem (Fclose.frame 2 Fclose.flushPC :: s))
        (Fclose.block 2 Fn.fclose.b2 o.values (Fflush.emptyStore inner) s),
      StepsAll (StraightStep 0x40ef09) walk ∧ inner.Returns o ∧ Llama2c.word o.values 0 = 0 := by
  let st := Fclose.frame 2 Fclose.flushPC :: s
  have hEntry := h.entry
  have view := (Fflush.pushFrame inner).space
  have b0Step : ∃ v1, (Fflush.block 0 Fn.fflush.b0 inner.args inner.mem st).blockStep image =
      .next (Fflush.block 1 Fn.fflush.b1 v1 (Fflush.pushed inner) st) ∧
      Fflush.Kept inner v1 ∧ Llama2c.word v1 7 = Fflush.fp inner := by
    rw [Thread.blockStep_enter Fflush.lookup, Fn.fflush.b0_eval]
    dsimp only
    simp only [image_code, writable_memStore_iff]
    erw [ite_eq_left (hEntry.room.write 1 (by decide)),
         ite_eq_left (hEntry.room.write 2 (by decide)),
         ite_eq_left (hEntry.room.write 3 (by decide))]
    have ne : Value.get 64 inner.args[7] ≠ 0 := hEntry.nonnull
    simp only [BitVec.and_self, X86Proofs.Refine.testFlags_ZF, beq_iff_eq, ne, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func Fflush.lookup, Fn.fflush.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨v1, go0, k1, ptr1⟩ := b0Step
  have lockVal := (Fflush.pushedField hEntry 140 32 (by decide) (by decide)).trans hEntry.unlocked
  have lockRd := (Fflush.pushFrame inner).readable (hEntry.file.readAt 140 4 (by decide) (by decide))
  have b1Step : ∃ v2, (Fflush.block 1 Fn.fflush.b1 v1 (Fflush.pushed inner) st).blockStep image =
      .next (Fflush.block 2 Fn.fflush.b2 v2 (Fflush.pushed inner) st) ∧ Fflush.Registers inner v2 := by
    change Value.get 64 v1[7] = Fflush.fp inner at ptr1
    change memLoad (Fflush.pushed inner) (Fflush.fp inner + 140) 32 = -1 at lockVal
    change Readable (Fflush.pushed inner) (Fflush.fp inner + 140) 4 at lockRd
    rw [Thread.blockStep_enter Fflush.lookup, Fn.fflush.b1_eval, ptr1, ite_eq_left lockRd, lockVal]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local, Thread.enter_of_func Fflush.lookup, Fn.fflush.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨⟨k1.sp, k1.r13, k1.r14, k1.r15, k1.ctrl⟩, rfl, rfl⟩⟩
  obtain ⟨v2, go1, r2⟩ := b1Step
  have filePush := WriteRequest.fileAccessOfSpace hEntry.file view
  obtain ⟨v5, go2, r5⟩ := Fflush.writeTest r2 filePush st
  have noWrite : Fflush.drained (Fflush.pushed inner) (Fflush.fp inner) := by
    unfold Fflush.drained
    rw [Fflush.pushedField hEntry 40 64 (by decide) (by decide),
        Fflush.pushedField hEntry 56 64 (by decide) (by decide)]
    exact h.write
  rw [ite_eq_left noWrite] at go2
  obtain ⟨v7, go5, r7, _, _⟩ := Fflush.readTest r5 filePush st
  have noRead : Fflush.consumed (Fflush.pushed inner) (Fflush.fp inner) := by
    unfold Fflush.consumed
    rw [Fflush.pushedField hEntry 8 64 (by decide) (by decide),
        Fflush.pushedField hEntry 16 64 (by decide) (by decide)]
    exact h.read
  rw [ite_eq_left noRead] at go5
  have b7Step : ∃ v8, (Fflush.block 7 Fn.fflush.b7 v7 (Fflush.pushed inner) st).blockStep image =
      .next (Fflush.block 8 Fn.fflush.b8 v8 (Fflush.emptyStore inner) st) ∧ Fflush.Kept inner v8 := by
    have ptr7 : Value.get 64 v7[3] = Fflush.fp inner := r7.pointer
    have bp7 : Value.get 64 v7[5] = 0 := r7.unlocked
    rw [Thread.blockStep_enter Fflush.lookup, Fn.fflush.b7_eval, ptr7]
    dsimp only
    simp only [image_code, writable_memStore_iff]
    erw [ite_eq_left (filePush.writeAt 56 8 (by decide) (by decide)),
         ite_eq_left (filePush.writeAt 32 16 (by decide) (by decide)),
         ite_eq_left (filePush.writeAt 8 16 (by decide) (by decide))]
    simp only [bp7, BitVec.and_self, X86Proofs.Refine.testFlags_ZF]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local, Thread.enter_of_func Fflush.lookup, Fn.fflush.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨r7.sp, r7.r13, r7.r14, r7.r15, r7.ctrl⟩⟩
  obtain ⟨v8, go7, k8⟩ := b7Step
  have b8Step : ∃ v9, (Fflush.block 8 Fn.fflush.b8 v8 (Fflush.emptyStore inner) st).blockStep image =
      .next (Fflush.block 9 Fn.fflush.b9 v9 (Fflush.emptyStore inner) st) ∧
      Fflush.Kept inner v9 ∧ Llama2c.word v9 5 = 0 := by
    rw [Thread.blockStep_enter Fflush.lookup, Fn.fflush.b8_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func Fflush.lookup, Fn.fflush.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨k8.sp, k8.r13, k8.r14, k8.r15, k8.ctrl⟩, rfl⟩
  obtain ⟨v9, go8, k9, bp9⟩ := b8Step
  have ef : Fflush.ExitFrame inner (Fflush.emptyStore inner) :=
    (Fflush.ExitFrame.pushed hEntry h.ret).clear hEntry view
  have a3 : Value.get 64 v9[4] = slot inner (3 : Fflush.Slot) := k9.sp
  have a2 : Value.get 64 v9[4] + 8 = slot inner (2 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have a1 : Value.get 64 v9[4] + 16 = slot inner (1 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have a0 : Value.get 64 v9[4] + 24 = slot inner (0 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have retWord : memLoad (Fflush.emptyStore inner) (slot inner (0 : Fflush.Slot)) 64 = inner.ret := by
    simpa [readSaved, Fflush.spills, slot, Call.ret] using ef.saved 0 (by decide)
  have guardEq : inner.ret = Fclose.flushPC := child.guard wr
  have b9Step : ∃ o : Fflush.Out,
      (Fflush.block 9 Fn.fflush.b9 v9 (Fflush.emptyStore inner) st).blockStep image =
        .next (Fclose.block 2 Fn.fclose.b2 o.values (Fflush.emptyStore inner) s) ∧
      inner.Returns o ∧ Llama2c.word o.values 0 = 0 := by
    rw [Thread.blockStep_enter Fflush.lookup, Fn.fflush.b9_eval, a2, a1, a0]
    simp only [a3, ef.read 3 (by decide), ef.read 2 (by decide), ef.read 1 (by decide), ef.read 0 (by decide),
      retWord, ef.low, and_self, ↓reduceIte, Thread.transfer_returned]
    have acc : Frame.accepts (some ⟨64, Fclose.flushPC⟩) (some ⟨64, inner.ret⟩) = true := by
      rw [guardEq]; decide
    rw [Thread.ret_call_of_accepts acc, Thread.enter_of_func Fclose.lookup]
    refine ⟨_, rfl, ⟨rfl, ?_, ef.saved 3 (by decide), ef.saved 2 (by decide), ef.saved 1 (by decide),
      k9.r13, k9.r14, k9.r15, k9.ctrl⟩, ?_⟩
    · change slot inner (3 : Fflush.Slot) + 32 = inner.rsp + 8; unfold slot; dsimp; bv_omega
    · change BitVec.setWidth 64 (BitVec.setWidth 32 (Value.get 64 v9[5])) = 0
      unfold Llama2c.word at bp9; rw [bp9]; rfl
  obtain ⟨o, go9, retO, axO⟩ := b9Step
  let w0 := StepsN.of_blockStep Fflush.lookup go0
  let w1 := StepsN.of_blockStep Fflush.lookup go1
  let w2 := StepsN.of_blockStep Fflush.lookup go2
  let w5 := StepsN.of_blockStep Fflush.lookup go5
  let w7 := StepsN.of_blockStep Fflush.lookup go7
  let w8 := StepsN.of_blockStep Fflush.lookup go8
  let w9 := StepsN.of_blockStep Fflush.lookup go9
  let walk := (((((w0.trans w1).trans w2).trans w5).trans w7).trans w8).trans w9
  have hT : (0x40ef09 : BitVec 64) = 0x40ef09 ∨ (0x40ef09 : BitVec 64) = 0x406127 ∨ (0x40ef09 : BitVec 64) = 0x4044db :=
    .inl rfl
  have a0_ := straightBlk Fflush.lookup go0 (by decide) (by decide) (fflushLoc 0 (by decide) rfl) hT
  have a1_ := straightBlk Fflush.lookup go1 (by decide) (by decide) (fflushLoc 1 (by decide) rfl) hT
  have a2_ := straightBlk Fflush.lookup go2 (by decide) (by decide) (fflushLoc 2 (by decide) rfl) hT
  have a5_ := straightBlk Fflush.lookup go5 (by decide) (by decide) (fflushLoc 5 (by decide) rfl) hT
  have a7_ := straightBlk Fflush.lookup go7 (by decide) (by decide) (fflushLoc 7 (by decide) rfl) hT
  have a8_ := straightBlk Fflush.lookup go8 (by decide) (by decide) (fflushLoc 8 (by decide) rfl) hT
  have a9_ := straightBlk Fflush.lookup go9 (by decide) (by decide) (fflushLoc 9 (by decide) rfl) hT
  have hLen : ((((((((Fn.fflush.ir place_fflush).counts 0).length - 0 +
      (((Fn.fflush.ir place_fflush).counts 1).length - 0)) +
      (((Fn.fflush.ir place_fflush).counts 2).length - 0)) +
      (((Fn.fflush.ir place_fflush).counts 5).length - 0)) +
      (((Fn.fflush.ir place_fflush).counts 7).length - 0)) +
      (((Fn.fflush.ir place_fflush).counts 8).length - 0)) +
      (((Fn.fflush.ir place_fflush).counts 9).length - 0)) ≤ 30 := by decide
  exact ⟨_, o, hLen, walk, (((((a0_.trans a1_).trans a2_).trans a5_).trans a7_).trans a8_).trans a9_, retO, axO⟩

private theorem fcloseStartStepsAll_nil {c : Call} (h : Fclose.StartRoom c) :
    ∃ (n : Nat) (inner cb : Call) (u : Thread KernelData),
      n ≤ 41 ∧
      Thread.enterFn image "__stdio_close" cb.args cb.mem [Fclose.frame 3 Fclose.closePC] = some u ∧
      ∃ walk : StepsN image n (Fclose.block 0 Fn.fclose.b0 c.args c.mem []) u,
      StepsAll (StraightStep 0x40ef09) walk ∧
      Fclose.Child c inner (Fclose.pushed c) Fclose.flushPC ∧
      Fclose.Child c cb (Fflush.emptyStore inner) Fclose.closePC ∧
      Llama2c.word cb.args 5 = 0 ∧ cb.args[22] = c.args[22] := by
  have hT : (0x40ef09 : BitVec 64) = 0x40ef09 ∨ (0x40ef09 : BitVec 64) = 0x406127 ∨ (0x40ef09 : BitVec 64) = 0x4044db :=
    .inl rfl
  obtain ⟨t0, v1, ent0, ⟨n0, hle0, w0⟩, live1, di1⟩ := Fclose.enter h.entry []
  have t0Eq : t0 = Fclose.block 0 Fn.fclose.b0 c.args c.mem [] := by
    have e : Thread.enterFn image "fclose" c.args c.mem [] = some (Fclose.block 0 Fn.fclose.b0 c.args c.mem []) := by
      rw [Thread.enterFn_of_func Fclose.lookup]; rfl
    exact Option.some.inj (ent0.symm.trans e)
  subst t0Eq
  have all0 : StepsAll (StraightStep 0x40ef09) w0 :=
    straightSingleBlk Fclose.lookup w0 (Nat.le_trans hle0 (by decide))
      (by decide) (fcloseLoc 0 (by decide) rfl) hT
  obtain ⟨inner, tF, entF, ⟨n1, hle1, w1⟩, childF⟩ := Fclose.flush h.entry live1 di1 []
  have tFEq : tF = Fflush.block 0 Fn.fflush.b0 inner.args inner.mem [Fclose.frame 2 Fclose.flushPC] := by
    have e : Thread.enterFn image "fflush" inner.args inner.mem [Fclose.frame 2 Fclose.flushPC] =
        some (Fflush.block 0 Fn.fflush.b0 inner.args inner.mem [Fclose.frame 2 Fclose.flushPC]) := by
      rw [Thread.enterFn_of_func Fflush.lookup]; rfl
    exact Option.some.inj (entF.symm.trans e)
  subst tFEq
  have all1 : StepsAll (StraightStep 0x40ef09) w1 :=
    straightSingleBlk Fclose.lookup w1 (Nat.le_trans hle1 (by decide))
      (by decide) (fcloseLoc 1 (by decide) rfl) hT
  have wrF : Writable code (Fclose.pushed c) (Fclose.childSlot c) 8 :=
    (Fflush.pushFrame c).writable (h.entry.room.write 4 (by decide))
  obtain ⟨nF, oF, hleF, wF, allF, retF, axF⟩ := fflushEmptyStepsAll (h.flush inner childF) childF wrF []
  obtain ⟨access, cbAddr, wrC⟩ := h.callback inner childF
  obtain ⟨cb, u, entC, ⟨n2, hle2, w2⟩, childC, bpC⟩ := Fclose.close (childF.live retF) access cbAddr wrC []
  have all2 : StepsAll (StraightStep 0x40ef09) w2 :=
    straightSingleBlk Fclose.lookup w2 (Nat.le_trans hle2 (by decide))
      (by decide) (fcloseLoc 2 (by decide) rfl) hT
  have bp0 : Llama2c.word cb.args 5 = 0 := by rw [bpC, axF]; rfl
  let walk := ((w0.trans w1).trans wF).trans w2
  have hLen : n0 + n1 + nF + n2 ≤ 41 := by omega
  have dfEq : cb.args[22] = c.args[22] :=
    Musl.Stdio.Direction.enterFnDF entC (Musl.Stdio.Direction.steps ⟨_, hLen, walk⟩ (Musl.Stdio.Direction.startFn (s := []) (by decide) trivial ent0))
  exact ⟨_, inner, cb, u, hLen, entC, walk, ((all0.trans all1).trans allF).trans all2, childF, childC, bp0, dfEq⟩

/-- Stage 1 walk from `fclose` b0 to `__stdio_close` b0 (`0x40ef09`) for any outer stack `s`. -/
theorem fcloseStartStepsAll {c : Call} (h : Fclose.StartRoom c) (s : List (Frame KernelData)) :
    ∃ (n : Nat) (inner cb : Call) (u : Thread KernelData),
      n ≤ 41 ∧
      Thread.enterFn image "__stdio_close" cb.args cb.mem (Fclose.frame 3 Fclose.closePC :: s) = some u ∧
      ∃ walk : StepsN image n (Fclose.block 0 Fn.fclose.b0 c.args c.mem s) u,
      StepsAll (StraightStep 0x40ef09) walk ∧
      Fclose.Child c inner (Fclose.pushed c) Fclose.flushPC ∧
      Fclose.Child c cb (Fflush.emptyStore inner) Fclose.closePC ∧
      Llama2c.word cb.args 5 = 0 ∧ cb.args[22] = c.args[22] := by
  obtain ⟨n, inner, cb, u0, hle, ent0, walk0, all0, childF, childC, bp0, dfEq⟩ := fcloseStartStepsAll_nil h
  have walkS := walk0.append s
  have allS := stepsAll_append all0 s (fun _ hp => straightStep_withStack hp)
  have entS : Thread.enterFn image "__stdio_close" cb.args cb.mem (Fclose.frame 3 Fclose.closePC :: s) =
      some (u0.withStack (u0.stack ++ s)) := by
    rw [Thread.enterFn_stack_eq ent0]
    rw [Thread.enterFn_stack (stack := [Fclose.frame 3 Fclose.closePC]) (Fclose.frame 3 Fclose.closePC :: s), ent0]
    rfl
  exact ⟨n, inner, cb, u0.withStack (u0.stack ++ s), hle, entS, walkS, allS, childF, childC, bp0, dfEq⟩

/-- Run Stage 1 (`fclose` b0 → `__stdio_close` b0 `0x40ef09`) on the physical VM. -/
theorem fcloseStartWalk {l entry start x b c s}
    (h : Fclose.StartRoom c)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted)
    (state : atPrefix l start = x.machine)
    (_memEq : c.mem = x.machine.external)
    (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (Fclose.block 0 Fn.fclose.b0 c.args c.mem s))
    (only : OnlyTask x.machine l.tid)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern : KernelFacts l x.machine)
    (next : ∀ {now y inner cb u p},
      now = start ++ p → OutsidePrefix l start p → atPrefix l now = y.machine →
      (Ladder.trace P l.initial now).ending = .exhausted →
      Agrees instrs.lifting y → Running y l.tid (u.withStore y.machine.external) →
      OnlyTask y.machine l.tid →
      Calls.AllocatorReplies.PhysicalFacts l y.machine → KernelFacts l y.machine →
      WalkReceipts l now start now → NoAlloc l start now →
      TimersExpired cb.mem y.machine.external →
      Thread.enterFn image "__stdio_close" cb.args cb.mem (Fclose.frame 3 Fclose.closePC :: s) = some u →
      Fclose.Child c inner (Fclose.pushed c) Fclose.flushPC →
      Fclose.Child c cb (Fflush.emptyStore inner) Fclose.closePC →
      Llama2c.word cb.args 5 = 0 → cb.args[22] = c.args[22] →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (41 + armedCount x.machine.external)) := by
  obtain ⟨n, inner, cb, u, hle, entC, walk, all, childF, childC, bp0, dfEq⟩ := fcloseStartStepsAll h s
  have pcU : Thread.pc image u = some 0x40ef09 := by
    have e : Thread.enterFn image "__stdio_close" cb.args cb.mem (Fclose.frame 3 Fclose.closePC :: s) =
        some ⟨"__stdio_close", 0, 0, ⟨cb.args, Fn.__stdio_close.b0 place___stdio_close, cb.mem⟩,
          Fclose.frame 3 Fclose.closePC :: s⟩ := by
      rw [Thread.enterFn_of_func Close.lookup]; rfl
    cases Option.some.inj (entC.symm.trans e); rfl
  have storeU : u.cursor.store = cb.mem := by
    have e : Thread.enterFn image "__stdio_close" cb.args cb.mem (Fclose.frame 3 Fclose.closePC :: s) =
        some ⟨"__stdio_close", 0, 0, ⟨cb.args, Fn.__stdio_close.b0 place___stdio_close, cb.mem⟩,
          Fclose.frame 3 Fclose.closePC :: s⟩ := by
      rw [Thread.enterFn_of_func Close.lookup]; rfl
    cases Option.some.inj (entC.symm.trans e); rfl
  have res := straightWalk walk all pcU (by decide) ex state ag run only phys kern
    (fun pos agY runY onlyY pcY => by
      obtain ⟨p, rfl, out, stY, physY, kernY, times, thEq, wr⟩ := pos.atTarget runY pcY
      subst thEq
      have ripY : (atPrefix l (start ++ p)).RIP = 0x40ef09 :=
        stY ▸ ripOfPc agY runY pcY
      have noA := noAlloc_of_outside out ⟨by rw [ripY]; decide, by rw [ripY]; decide⟩
      exact next rfl out stY out.exhausted agY runY onlyY physY kernY wr noA
        (storeU ▸ times) entC childF childC bp0 dfEq)
  exact ⟨res.game.weaken (by omega), res.sites⟩

/-! ### 2. Stage 3: `fclose` b3 (`0x408451`) → `free(NULL)` b0 (`0x406127`) -/

private theorem nonpermStepsAll {c v m kind} (r : Fclose.Live c v) (rep : FileRep m (Fclose.fp c) kind)
    (file : kind = .checkpoint ∨ kind = .tokenizer) (ax : Llama2c.word v 0 = 0)
    (s : List (Frame KernelData)) :
    ∃ (n : Nat) (w : Regs), n ≤ 3 ∧
      ∃ walk : StepsN image n (Fclose.block 3 Fn.fclose.b3 v m s) (Fclose.block 12 Fn.fclose.b12 w m s),
      StepsAll (StraightStep 0x406127) walk ∧
      Fclose.Live c w ∧ Llama2c.word w 5 = ((Llama2c.word v 5).setWidth 32).setWidth 64 := by
  have hT : (0x406127 : BitVec 64) = 0x40ef09 ∨ (0x406127 : BitVec 64) = 0x406127 ∨ (0x406127 : BitVec 64) = 0x4044db :=
    .inr (.inl rfl)
  have comb : ∃ u, (Fclose.block 3 Fn.fclose.b3 v m s).blockStep image =
      .next (Fclose.block 4 Fn.fclose.b4 u m s) ∧
      Fclose.Live c u ∧ Llama2c.word u 5 = ((Llama2c.word v 5).setWidth 32).setWidth 64 := by
    rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b3_eval]; unfold Llama2c.word at ax; rw [ax]
    refine ⟨_, rfl, ⟨⟨r.sp, r.r13, r.r14, r.r15, r.ctrl⟩, r.bx⟩, ?_⟩
    simp [Llama2c.word]
  obtain ⟨u, go3, r', bp⟩ := comb
  have rd : Readable m (Fclose.fp c) 1 := rep.readable.sub (Nat.le_refl _) (by unfold Musl.Stdio.fileBytes; omega)
  have flag : ((memLoad m (Fclose.fp c) 8) &&& 1) = 0 := by
    have flags : memLoad m (Fclose.fp c) 32 &&& ~~~48 = 8 := by
      rcases file with rfl | rfl <;> simpa [field, FileKind.baseFlags] using rep.flags
    have bit := congrArg (fun f : BitVec 32 => f.getLsbD 0) flags
    rw [BitVec.getLsbD_and] at bit
    change (BitVec.getLsbD (memLoad m (Fclose.fp c) 32) 0 && true) = false at bit
    simp only [Bool.and_true] at bit
    have low : (memLoad m (Fclose.fp c) 32).extractLsb' 0 8 = memLoad m (Fclose.fp c) 8 := by
      simpa using LinuxUserProofs.VM.extractLsb'_memLoad m (Fclose.fp c) (n := 32) 0 8 (by decide) (by decide) (by decide)
    change memLoad m (Fclose.fp c) 8 &&& BitVec.twoPow 8 0 = 0
    rw [← low, BitVec.and_twoPow]
    rw [BitVec.getLsbD_eq_getElem (h := by decide)] at bit
    simp [bit]
  have go4Step : ∃ w, (Fclose.block 4 Fn.fclose.b4 u m s).blockStep image =
      .next (Fclose.block 12 Fn.fclose.b12 w m s) ∧ Fclose.Live c w ∧ Llama2c.word w 5 = Llama2c.word u 5 := by
    have bx : Value.get 64 u[3] = Fclose.fp c := r'.bx
    rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b4_eval, bx, ite_eq_left rd, flag]
    exact ⟨_, rfl, ⟨⟨r'.sp, r'.r13, r'.r14, r'.r15, r'.ctrl⟩, r'.bx⟩, rfl⟩
  obtain ⟨w, go4, rw_, bp4⟩ := go4Step
  have w3 := StepsN.of_blockStep Fclose.lookup go3
  have w4 := StepsN.of_blockStep Fclose.lookup go4
  have a3 := straightBlk Fclose.lookup go3 (by decide) (by decide) (fcloseLoc 3 (by decide) rfl) hT
  have a4 := straightBlk Fclose.lookup go4 (by decide) (by decide) (fcloseLoc 4 (by decide) rfl) hT
  have hLen : (((Fn.fclose.ir place_fclose).counts 3).length - 0 +
      (((Fn.fclose.ir place_fclose).counts 4).length - 0)) ≤ 3 := by decide
  exact ⟨_, w, hLen, w3.trans w4, a3.trans a4, rw_, bp4.trans bp⟩

private theorem unlistStepsAll {c v m} (r : Fclose.Live c v) (h : Fclose.FastRoom .unlist c m)
    (s : List (Frame KernelData)) :
    ∃ (n : Nat) (w : Regs), n ≤ 4 ∧
      ∃ walk : StepsN image n (Fclose.block 12 Fn.fclose.b12 v m s)
        (Fclose.block 13 Fn.fclose.b13 w (Fclose.unlistStore c m) s),
      StepsAll (StraightStep 0x406127) walk ∧ Fclose.Live c w ∧ Llama2c.word w 5 = Llama2c.word v 5 := by
  have hT : (0x406127 : BitVec 64) = 0x40ef09 ∨ (0x406127 : BitVec 64) = 0x406127 ∨ (0x406127 : BitVec 64) = 0x4044db :=
    .inr (.inl rfl)
  obtain ⟨inner, call, args⟩ := Fclose.dispatch .unlist r h.write (fun e => nomatch e) s
  let st := Fclose.frame 13 Fclose.Hook.unlist.pc :: s
  let u0 : Thread KernelData := ⟨"__unlist_locked_file", 0, 0,
    ⟨inner.args, Fn.__unlist_locked_file.b0 place___unlist_locked_file, inner.mem⟩, st⟩
  have entU : Thread.enterFn image "__unlist_locked_file" inner.args inner.mem st = some u0 := by
    rw [Thread.enterFn_of_func lookupUnlist]; rfl
  change (Fclose.block 12 Fn.fclose.b12 v m s).blockStep image =
    .ofOption (Thread.enterFn image "__unlist_locked_file" inner.args inner.mem st) at call
  rw [entU] at call
  have retIn := args.returnable h.read h.write
  have guardEq := args.guard h.write
  have uStep : ∃ o : Fflush.Out, u0.blockStep image =
      .next (Fclose.block 13 Fn.fclose.b13 o.values inner.mem s) ∧ inner.Returns o := by
    rw [Thread.blockStep_enter lookupUnlist, Fn.__unlist_locked_file.b0_eval]
    simp only [show Readable inner.mem (inner.args[4].get 64) 8 from retIn.1,
      show (memLoad inner.mem (inner.args[4].get 64) 64).toNat < Memory.userLimit from retIn.2,
      and_self, ↓reduceIte, Thread.transfer_returned]
    have acc : Frame.accepts (some ⟨64, Fclose.Hook.unlist.pc⟩) (some ⟨64, inner.ret⟩) = true := by
      rw [guardEq]; decide
    rw [Thread.ret_call_of_accepts acc, Thread.enter_of_func Fclose.lookup]
    exact ⟨_, rfl, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  obtain ⟨o, goU, retO⟩ := uStep
  have w12 := StepsN.of_blockStep Fclose.lookup call
  have wU := StepsN.of_blockStep lookupUnlist goU
  have a12 := straightBlk Fclose.lookup call (by decide) (by decide) (fcloseLoc 12 (by decide) rfl) hT
  have aU := straightBlk lookupUnlist goU (by decide) (by decide) unlistLoc hT
  obtain ⟨live', bp'⟩ := args.back r retO
  have hLen : (((Fn.fclose.ir place_fclose).counts 12).length - 0 +
      (((Fn.__unlist_locked_file.ir place___unlist_locked_file).counts 0).length - 0)) ≤ 4 := by decide
  have hwalk : ∃ walk : StepsN image _ (Fclose.block 12 Fn.fclose.b12 v m s)
      (Fclose.block 13 Fn.fclose.b13 o.values inner.mem s),
      StepsAll (StraightStep 0x406127) walk := ⟨w12.trans wU, a12.trans aU⟩
  rw [args.store] at hwalk
  obtain ⟨walk, all⟩ := hwalk
  exact ⟨_, o.values, hLen, walk, all, live', bp'⟩

private theorem oflLockStepsAll {c v m} (r : Fclose.Live c v) (h : Fclose.LockRoom c m)
    (s : List (Frame KernelData)) :
    ∃ (n : Nat) (w : Regs), n ≤ 13 ∧
      ∃ walk : StepsN image n (Fclose.block 13 Fn.fclose.b13 v m s)
        (Fclose.block 14 Fn.fclose.b14 w (Fclose.lockStore c m) s),
      StepsAll (StraightStep 0x406127) walk ∧ Fclose.Live c w ∧
      Llama2c.word w 0 = ListAdd.head ∧ Llama2c.word w 5 = Llama2c.word v 5 := by
  have hT : (0x406127 : BitVec 64) = 0x40ef09 ∨ (0x406127 : BitVec 64) = 0x406127 ∨ (0x406127 : BitVec 64) = 0x4044db :=
    .inr (.inl rfl)
  obtain ⟨inner, call13, args⟩ := Fclose.dispatch .lock r h.wr (fun e => nomatch e) s
  let st1 := Fclose.frame 14 Fclose.Hook.lock.pc :: s
  let l0 : Thread KernelData := ⟨"__ofl_lock", 0, 0, ⟨inner.args, Fn.__ofl_lock.b0 place___ofl_lock, inner.mem⟩, st1⟩
  have entOfl : Thread.enterFn image "__ofl_lock" inner.args inner.mem st1 = some l0 := by
    rw [Thread.enterFn_of_func lookupOflLock]; rfl
  change (Fclose.block 13 Fn.fclose.b13 v m s).blockStep image =
    .ofOption (Thread.enterFn image "__ofl_lock" inner.args inner.mem st1) at call13
  rw [entOfl] at call13
  have held := KeptBytes.store m (Fclose.childSlot c) Fclose.Hook.lock.pc
  have retIn := args.returnable h.rd h.wr
  have innerWr : Writable code inner.mem (inner.rsp - 16) 8 := by
    rw [args.sp, args.store]; exact held.writable h.innerWr
  have innerRd : Readable inner.mem (inner.rsp - 16) 8 := by
    rw [args.sp, args.store]; exact held.readable h.innerRd
  have sep : Apart inner.mem inner.rsp 8 (inner.rsp - 16) 8 := by
    rw [args.sp, args.store]; exact Apart.of_space' held.space h.separate
  have flagR : Readable inner.mem 0x417363 1 := by
    rw [args.store]; exact held.readable h.flag.1
  have flagZ : memLoad inner.mem 0x417363 8 = 0 := by
    rw [args.store]; exact (memLoad_memStore_apart_kernel m _ (by decide) h.apart.1).trans h.flag.2
  have apartF : Apart inner.mem 0x417363 1 (inner.rsp - 16) 8 := by
    rw [args.sp, args.store]; exact Apart.of_space' held.space h.apart.2
  let pcLock : BitVec 64 := 0x408d79
  let st2 := Frame.call "__ofl_lock" 1 (some ⟨64, pcLock⟩) :: st1
  have kSaved : KeptBytes inner.mem (OpenList.saved inner) [(inner.rsp - 16, 8)] := KeptBytes.store _ _ _
  -- __ofl_lock b0 → __lock b0
  have oflB0 : ∃ u, l0.blockStep image =
      .next ⟨"__lock", 0, 0, ⟨u, Fn.__lock.b0 place___lock, OpenList.saved inner⟩, st2⟩ ∧
      Llama2c.word u 4 = inner.rsp - 16 ∧ CalleeSavedKept inner.args u := by
    rw [Thread.blockStep_enter lookupOflLock, Fn.__ofl_lock.b0_eval]
    erw [ite_eq_left innerWr]
    change ∃ u, Thread.Outcome.ofOption (Thread.enterFn image "__lock" _ (OpenList.saved inner) st2) = _ ∧ _
    rw [Thread.enterFn_of_func lookupLock]
    exact ⟨_, rfl, rfl, CalleeSavedKept.refl _⟩
  obtain ⟨uLock, goOfl0, spLock, csLock⟩ := oflB0
  let lockCall : Call := ⟨uLock, OpenList.saved inner⟩
  have pcIn : lockCall.ret = pcLock := by
    change memLoad (OpenList.saved inner) (Llama2c.word uLock 4) 64 = pcLock
    rw [spLock]; exact memLoad_memStore_kernel code inner.mem _ (by decide) (by decide) _ innerWr
  -- __lock b0 → b3
  have lockB0 : ∃ u3, (⟨"__lock", 0, 0, ⟨uLock, Fn.__lock.b0 place___lock, OpenList.saved inner⟩, st2⟩ : Thread KernelData).blockStep image =
      .next ⟨"__lock", 3, 0, ⟨u3, Fn.__lock.b3 place___lock, OpenList.saved inner⟩, st2⟩ ∧ Keep uLock u3 := by
    rw [Thread.blockStep_enter lookupLock, Fn.__lock.b0_eval]
    have addr : place___lock.pc Fn.__lock.code 0 + 7 + (place___lock.rel32 Fn.__lock.code 0).signExtend 64 = 0x417363 := rfl
    rw [addr]
    have rF : Readable (OpenList.saved inner) 0x417363 1 := kSaved.readable flagR
    have zF : memLoad (OpenList.saved inner) 0x417363 8 = 0 := by
      rw [kSaved.load (n := 8) flagR.1 (by simpa using apartF), flagZ]
    simp only [rF, zF, ↓reduceIte]
    change ∃ u3, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookupLock, Fn.__lock.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, Keep.refl _⟩
  obtain ⟨u3, goLk0, keepLk⟩ := lockB0
  -- __lock b3 → RET __ofl_lock b1
  have lockB3 : ∃ oLk : Fflush.Out,
      (⟨"__lock", 3, 0, ⟨u3, Fn.__lock.b3 place___lock, OpenList.saved inner⟩, st2⟩ : Thread KernelData).blockStep image =
        .next ⟨"__ofl_lock", 1, 0, ⟨oLk.values, Fn.__ofl_lock.b1 place___ofl_lock, OpenList.saved inner⟩, st1⟩ ∧
      lockCall.Returns oLk := by
    have rr : Readable (OpenList.saved inner) (Value.get 64 u3[4]) 8 := by
      rw [keepLk.2.1]; change Readable (OpenList.saved inner) (Llama2c.word uLock 4) 8
      rw [spLock]; exact kSaved.readable innerRd
    have low : (memLoad (OpenList.saved inner) (Value.get 64 u3[4]) 64).toNat < Memory.userLimit := by
      rw [keepLk.2.1]; change lockCall.ret.toNat < Memory.userLimit; rw [pcIn]; decide
    rw [Thread.blockStep_enter lookupLock, Fn.__lock.b3_eval]
    simp only [rr, low, and_self, ↓reduceIte, Thread.transfer_returned]
    have acc : Frame.accepts (some ⟨64, pcLock⟩) (some ⟨64, memLoad (OpenList.saved inner) (Value.get 64 u3[4]) 64⟩) = true := by
      rw [keepLk.2.1]; change Frame.accepts (some ⟨64, pcLock⟩) (some ⟨64, lockCall.ret⟩) = true
      rw [pcIn]; decide
    rw [Thread.ret_call_of_accepts acc, Thread.enter_of_func lookupOflLock]
    refine ⟨_, rfl, (leaf_returns (c := lockCall) (v := u3) keepLk rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1⟩
  obtain ⟨oLk, goLk3, retLk⟩ := lockB3
  -- __ofl_lock b1 → RET fclose b14
  have origin : Llama2c.word oLk.values 4 + 8 = inner.rsp := by
    rw [retLk.2.1]; change Llama2c.word uLock 4 + 8 + 8 = inner.rsp; rw [spLock]; bv_omega
  have oldRet : memLoad (OpenList.saved inner) inner.rsp 64 = inner.ret :=
    kSaved.load retIn.1.1 (by simpa using sep)
  have guardEq := args.guard h.wr
  have oflB1 : ∃ oOfl : Fflush.Out,
      (⟨"__ofl_lock", 1, 0, ⟨oLk.values, Fn.__ofl_lock.b1 place___ofl_lock, OpenList.saved inner⟩, st1⟩ : Thread KernelData).blockStep image =
        .next (Fclose.block 14 Fn.fclose.b14 oOfl.values (OpenList.saved inner) s) ∧
      inner.Returns oOfl ∧ Llama2c.word oOfl.values 0 = ListAdd.head := by
    rw [Thread.blockStep_enter lookupOflLock, Fn.__ofl_lock.b1_eval]
    have rd' : Readable (OpenList.saved inner) inner.rsp 8 := kSaved.readable retIn.1
    have low := retIn.2
    unfold Llama2c.word at origin
    erw [origin]
    simp only [rd', oldRet, low, and_self, ↓reduceIte, Thread.transfer_returned]
    have acc : Frame.accepts (some ⟨64, Fclose.Hook.lock.pc⟩) (some ⟨64, inner.ret⟩) = true := by
      rw [guardEq]; decide
    rw [Thread.ret_call_of_accepts acc, Thread.enter_of_func Fclose.lookup]
    refine ⟨_, rfl, ⟨rfl, ?_, csLock.trans retLk.2.2⟩, rfl⟩
    change Value.get 64 oLk.values[4] + 16 = inner.rsp + 8; bv_omega
  obtain ⟨oOfl, goOfl1, retOfl, headAx⟩ := oflB1
  have memEq : OpenList.saved inner = Fclose.lockStore c m := by
    rw [OpenList.saved, args.sp, args.store]; rfl
  let w13 := StepsN.of_blockStep Fclose.lookup call13
  let wO0 := StepsN.of_blockStep lookupOflLock goOfl0
  let wL0 := StepsN.of_blockStep lookupLock goLk0
  let wL3 := StepsN.of_blockStep lookupLock goLk3
  let wO1 := StepsN.of_blockStep lookupOflLock goOfl1
  have a13 := straightBlk Fclose.lookup call13 (by decide) (by decide) (fcloseLoc 13 (by decide) rfl) hT
  have aO0 := straightBlk lookupOflLock goOfl0 (by decide) (by decide) (oflLockLoc 0 (by decide) rfl) hT
  have aL0 := straightBlk lookupLock goLk0 (by decide) (by decide) (lockLoc 0 (by decide) rfl) hT
  have aL3 := straightBlk lookupLock goLk3 (by decide) (by decide) (lockLoc 3 (by decide) rfl) hT
  have aO1 := straightBlk lookupOflLock goOfl1 (by decide) (by decide) (oflLockLoc 1 (by decide) rfl) hT
  obtain ⟨live', bp'⟩ := args.back r retOfl
  have hLen : ((((((Fn.fclose.ir place_fclose).counts 13).length - 0 +
      (((Fn.__ofl_lock.ir place___ofl_lock).counts 0).length - 0)) +
      (((Fn.__lock.ir place___lock).counts 0).length - 0)) +
      (((Fn.__lock.ir place___lock).counts 3).length - 0)) +
      (((Fn.__ofl_lock.ir place___ofl_lock).counts 1).length - 0)) ≤ 13 := by decide
  have hwalk : ∃ walk : StepsN image _ (Fclose.block 13 Fn.fclose.b13 v m s)
      (Fclose.block 14 Fn.fclose.b14 oOfl.values (OpenList.saved inner) s),
      StepsAll (StraightStep 0x406127) walk :=
    ⟨(((w13.trans wO0).trans wL0).trans wL3).trans wO1,
     (((a13.trans aO0).trans aL0).trans aL3).trans aO1⟩
  rw [memEq] at hwalk
  obtain ⟨walk, all⟩ := hwalk
  exact ⟨_, oOfl.values, hLen, walk, all, live', headAx, bp'⟩

private theorem unlinkStepsAll {c m p n head v} (h : Fclose.LinkRoom c m p n head)
    (r : Fclose.Live c v) (ax : Llama2c.word v 0 = ListAdd.head) (s : List (Frame KernelData)) :
    ∃ (k : Nat) (w : Regs), k ≤ 15 ∧
      ∃ walk : StepsN image k (Fclose.block 14 Fn.fclose.b14 v m s)
        (Fclose.block 19 Fn.fclose.b19 w (Fclose.unlinked c m p n head) s),
      StepsAll (StraightStep 0x406127) walk ∧ Fclose.Live c w ∧ Llama2c.word w 5 = Llama2c.word v 5 := by
  have hT : (0x406127 : BitVec 64) = 0x40ef09 ∨ (0x406127 : BitVec 64) = 0x406127 ∨ (0x406127 : BitVec 64) = 0x4044db :=
    .inr (.inl rfl)
  let m1 := Fclose.neighbor m p 112 n
  let m2 := Fclose.neighbor m1 n 104 p
  have f1 := Fclose.neighborFrame m p 112 n
  have f12 := f1.trans (Fclose.neighborFrame m1 n 104 p)
  have rdP : Readable m (Fclose.fp c + 104) 8 := h.access.readAt 104 8 (by decide) (by decide)
  have rdN : Readable m (Fclose.fp c + 112) 8 := h.access.readAt 112 8 (by decide) (by decide)
  have keep (off : Nat) (ho : off + 8 ≤ 232) (w : Range)
      (hw : w ∈ Fclose.neighborRange p 112 ++ Fclose.neighborRange n 104) :
      Apart m (Fclose.fp c + BitVec.ofNat 64 off) 8 w.1 w.2 :=
    (h.access.apartFrame (h.apart w hw).2.symm off 8 ho (by decide)).symm
  have atFirst (off : Nat) (ho : off + 8 ≤ 232) :
      field m1 (Fclose.fp c) off 64 = field m (Fclose.fp c) off 64 :=
    f1.load (h.access.readAt off 8 ho (by decide)).1 (fun w hw => keep off ho w (List.mem_append_left _ hw))
  have atBoth (off : Nat) (ho : off + 8 ≤ 232) :
      field m2 (Fclose.fp c) off 64 = field m (Fclose.fp c) off 64 :=
    f12.load (h.access.readAt off 8 ho (by decide)).1 (keep off ho)
  -- Step A: b14 → (b15) → b16
  have prevEq : memLoad m (Fclose.fp c + 104) 64 = p := h.previous
  have nextEq : memLoad m (Fclose.fp c + 112) 64 = n := h.next
  have stepA : ∃ (k1 : Nat) (w1 : Regs), k1 ≤ 5 ∧
      ∃ wk1 : StepsN image k1 (Fclose.block 14 Fn.fclose.b14 v m s) (Fclose.block 16 Fn.fclose.b16 w1 m1 s),
      StepsAll (StraightStep 0x406127) wk1 ∧ Fclose.Live c w1 ∧ Llama2c.word w1 0 = Llama2c.word v 0 ∧ Llama2c.word w1 5 = Llama2c.word v 5 := by
    have bx : Value.get 64 v[3] = Fclose.fp c := r.bx
    by_cases hp0 : p = 0
    · have hm1 : m1 = m := by simp [m1, Fclose.neighbor, hp0]
      have go : ∃ w, (Fclose.block 14 Fn.fclose.b14 v m s).blockStep image =
          .next (Fclose.block 16 Fn.fclose.b16 w m s) ∧
          Fclose.Live c w ∧ Llama2c.word w 0 = Llama2c.word v 0 ∧ Llama2c.word w 5 = Llama2c.word v 5 := by
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b14_eval, bx, ite_eq_left rdP, prevEq, hp0]
        exact ⟨_, rfl, ⟨⟨r.sp, r.r13, r.r14, r.r15, r.ctrl⟩, r.bx⟩, rfl, rfl⟩
      obtain ⟨w, go14, rest⟩ := go
      rw [hm1]
      exact ⟨_, w, by change max 1 (((Fn.fclose.ir place_fclose).counts 14).length - 0) ≤ 5; decide,
        StepsN.of_blockStep Fclose.lookup go14,
        straightBlk Fclose.lookup go14 (by decide) (by decide) (fcloseLoc 14 (by decide) rfl) hT, rest⟩
    · have hm1 : m1 = memStore m (p + 112) n := by unfold m1 Fclose.neighbor; exact ite_eq_right hp0
      have go1 : ∃ w, (Fclose.block 14 Fn.fclose.b14 v m s).blockStep image =
          .next (Fclose.block 15 Fn.fclose.b15 w m s) ∧
          Fclose.Live c w ∧ Llama2c.word w 0 = Llama2c.word v 0 ∧ Llama2c.word w 5 = Llama2c.word v 5 ∧ Llama2c.word w 2 = p := by
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b14_eval, bx, ite_eq_left rdP, prevEq]
        simp only [BitVec.and_self, X86Proofs.Refine.testFlags_ZF, beq_iff_eq, hp0, ↓reduceIte,
          Thread.transfer_jump_local, Thread.enter_of_func Fclose.lookup, Fn.fclose.ir,
          Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_, rfl, ⟨⟨r.sp, r.r13, r.r14, r.r15, r.ctrl⟩, r.bx⟩, rfl, rfl, rfl⟩
      obtain ⟨w, go14, reg, ax1, bp1, dx1⟩ := go1
      have go2 : ∃ u, (Fclose.block 15 Fn.fclose.b15 w m s).blockStep image =
          .next (Fclose.block 16 Fn.fclose.b16 u (memStore m (p + 112) n) s) ∧
          Fclose.Live c u ∧ Llama2c.word u 0 = Llama2c.word v 0 ∧ Llama2c.word u 5 = Llama2c.word v 5 := by
        have bx' : Value.get 64 w[3] = Fclose.fp c := reg.bx
        unfold Llama2c.word at dx1
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b15_eval, bx', dx1, ite_eq_left rdN, nextEq,
          image_code, ite_eq_left (h.pWrite hp0)]
        exact ⟨_, rfl, ⟨⟨reg.sp, reg.r13, reg.r14, reg.r15, reg.ctrl⟩, reg.bx⟩, ax1, bp1⟩
      obtain ⟨u, go15, rest⟩ := go2
      rw [hm1]
      exact ⟨_, u,
        by change max 1 (((Fn.fclose.ir place_fclose).counts 14).length - 0) +
             max 1 (((Fn.fclose.ir place_fclose).counts 15).length - 0) ≤ 5; decide,
        (StepsN.of_blockStep Fclose.lookup go14).trans (StepsN.of_blockStep Fclose.lookup go15),
        (straightBlk Fclose.lookup go14 (by decide) (by decide) (fcloseLoc 14 (by decide) rfl) hT).trans
        (straightBlk Fclose.lookup go15 (by decide) (by decide) (fcloseLoc 15 (by decide) rfl) hT), rest⟩
  obtain ⟨k1, w1, hk1, wk1, all1, r1, ax1, bp1⟩ := stepA
  -- Step B: b16 → (b17) → b18
  have rdN1 : Readable m1 (Fclose.fp c + 112) 8 := f1.readable rdN
  have valN1 : memLoad m1 (Fclose.fp c + 112) 64 = n := (atFirst 112 (by decide)).trans h.next
  have stepB : ∃ (k2 : Nat) (w2 : Regs), k2 ≤ 5 ∧
      ∃ wk2 : StepsN image k2 (Fclose.block 16 Fn.fclose.b16 w1 m1 s) (Fclose.block 18 Fn.fclose.b18 w2 m2 s),
      StepsAll (StraightStep 0x406127) wk2 ∧ Fclose.Live c w2 ∧ Llama2c.word w2 0 = Llama2c.word w1 0 ∧ Llama2c.word w2 5 = Llama2c.word w1 5 := by
    have bx : Value.get 64 w1[3] = Fclose.fp c := r1.bx
    by_cases hn0 : n = 0
    · have hm2 : m2 = m1 := by simp [m2, Fclose.neighbor, hn0]
      have go : ∃ w, (Fclose.block 16 Fn.fclose.b16 w1 m1 s).blockStep image =
          .next (Fclose.block 18 Fn.fclose.b18 w m1 s) ∧
          Fclose.Live c w ∧ Llama2c.word w 0 = Llama2c.word w1 0 ∧ Llama2c.word w 5 = Llama2c.word w1 5 := by
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b16_eval, bx, ite_eq_left rdN1, valN1, hn0]
        exact ⟨_, rfl, ⟨⟨r1.sp, r1.r13, r1.r14, r1.r15, r1.ctrl⟩, r1.bx⟩, rfl, rfl⟩
      obtain ⟨w, go16, rest⟩ := go
      rw [hm2]
      exact ⟨_, w, by change max 1 (((Fn.fclose.ir place_fclose).counts 16).length - 0) ≤ 5; decide,
        StepsN.of_blockStep Fclose.lookup go16,
        straightBlk Fclose.lookup go16 (by decide) (by decide) (fcloseLoc 16 (by decide) rfl) hT, rest⟩
    · have hm2 : m2 = memStore m1 (n + 104) p := by unfold m2 Fclose.neighbor; exact ite_eq_right hn0
      have go1 : ∃ w, (Fclose.block 16 Fn.fclose.b16 w1 m1 s).blockStep image =
          .next (Fclose.block 17 Fn.fclose.b17 w m1 s) ∧
          Fclose.Live c w ∧ Llama2c.word w 0 = Llama2c.word w1 0 ∧ Llama2c.word w 5 = Llama2c.word w1 5 ∧ Llama2c.word w 2 = n := by
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b16_eval, bx, ite_eq_left rdN1, valN1]
        simp only [BitVec.and_self, X86Proofs.Refine.testFlags_ZF, beq_iff_eq, hn0, ↓reduceIte,
          Thread.transfer_jump_local, Thread.enter_of_func Fclose.lookup, Fn.fclose.ir,
          Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_, rfl, ⟨⟨r1.sp, r1.r13, r1.r14, r1.r15, r1.ctrl⟩, r1.bx⟩, rfl, rfl, rfl⟩
      obtain ⟨w, go16, reg, ax2, bp2, dx2⟩ := go1
      have rdP1 : Readable m1 (Fclose.fp c + 104) 8 := f1.readable rdP
      have valP1 : memLoad m1 (Fclose.fp c + 104) 64 = p := (atFirst 104 (by decide)).trans h.previous
      have wrN1 : Writable code m1 (n + 104) 8 := f1.writable (h.nWrite hn0)
      have go2 : ∃ u, (Fclose.block 17 Fn.fclose.b17 w m1 s).blockStep image =
          .next (Fclose.block 18 Fn.fclose.b18 u (memStore m1 (n + 104) p) s) ∧
          Fclose.Live c u ∧ Llama2c.word u 0 = Llama2c.word w1 0 ∧ Llama2c.word u 5 = Llama2c.word w1 5 := by
        have bx' : Value.get 64 w[3] = Fclose.fp c := reg.bx
        unfold Llama2c.word at dx2
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b17_eval, bx', dx2, ite_eq_left rdP1, valP1,
          image_code, ite_eq_left wrN1]
        exact ⟨_, rfl, ⟨⟨reg.sp, reg.r13, reg.r14, reg.r15, reg.ctrl⟩, reg.bx⟩, ax2, bp2⟩
      obtain ⟨u, go17, rest⟩ := go2
      rw [hm2]
      exact ⟨_, u,
        by change max 1 (((Fn.fclose.ir place_fclose).counts 16).length - 0) +
             max 1 (((Fn.fclose.ir place_fclose).counts 17).length - 0) ≤ 5; decide,
        (StepsN.of_blockStep Fclose.lookup go16).trans (StepsN.of_blockStep Fclose.lookup go17),
        (straightBlk Fclose.lookup go16 (by decide) (by decide) (fcloseLoc 16 (by decide) rfl) hT).trans
        (straightBlk Fclose.lookup go17 (by decide) (by decide) (fcloseLoc 17 (by decide) rfl) hT), rest⟩
  obtain ⟨k2, w2, hk2, wk2, all2, r2, ax2, bp2⟩ := stepB
  -- Step C: b18 → (b23) → b19
  have valHd : memLoad m2 ListAdd.head 64 = head :=
    (f12.load h.list.1.1 (fun w hw => (h.apart w hw).1)).trans h.list.2.2
  have rdHd : Readable m2 ListAdd.head 8 := f12.readable h.list.1
  have ax2' : Value.get 64 w2[0] = ListAdd.head := ax2.trans (ax1.trans ax)
  have bx2 : Value.get 64 w2[3] = Fclose.fp c := r2.bx
  have stepC : ∃ (k3 : Nat) (w3 : Regs), k3 ≤ 5 ∧
      ∃ wk3 : StepsN image k3 (Fclose.block 18 Fn.fclose.b18 w2 m2 s)
        (Fclose.block 19 Fn.fclose.b19 w3 (Fclose.unlinked c m p n head) s),
      StepsAll (StraightStep 0x406127) wk3 ∧ Fclose.Live c w3 ∧ Llama2c.word w3 5 = Llama2c.word w2 5 := by
    by_cases eqH : head = Fclose.fp c
    · have hun : Fclose.unlinked c m p n head = memStore m2 ListAdd.head n := by
        simp [Fclose.unlinked, m1, m2, eqH]
      have go1 : ∃ w, (Fclose.block 18 Fn.fclose.b18 w2 m2 s).blockStep image =
          .next (Fclose.block 23 Fn.fclose.b23 w m2 s) ∧
          Fclose.Live c w ∧ Llama2c.word w 0 = ListAdd.head ∧ Llama2c.word w 5 = Llama2c.word w2 5 := by
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b18_eval, ax2', bx2, ite_eq_left rdHd, valHd, eqH]
        simp only [cmpSpec_ZF, beq_self_eq_true, ↓reduceIte, Thread.transfer_jump_local,
          Thread.enter_of_func Fclose.lookup, Fn.fclose.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_, rfl, ⟨⟨r2.sp, r2.r13, r2.r14, r2.r15, r2.ctrl⟩, r2.bx⟩, ax2', rfl⟩
      obtain ⟨w, go18, reg, ax3, bp3⟩ := go1
      have rdN2 : Readable m2 (Fclose.fp c + 112) 8 := f12.readable rdN
      have valN2 : memLoad m2 (Fclose.fp c + 112) 64 = n := (atBoth 112 (by decide)).trans h.next
      have wrHd : Writable code m2 ListAdd.head 8 := f12.writable h.list.2.1
      have go2 : ∃ u, (Fclose.block 23 Fn.fclose.b23 w m2 s).blockStep image =
          .next (Fclose.block 19 Fn.fclose.b19 u (memStore m2 ListAdd.head n) s) ∧
          Fclose.Live c u ∧ Llama2c.word u 5 = Llama2c.word w2 5 := by
        have bx' : Value.get 64 w[3] = Fclose.fp c := reg.bx
        unfold Llama2c.word at ax3
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b23_eval, ax3, bx', ite_eq_left rdN2, valN2,
          image_code, ite_eq_left wrHd]
        exact ⟨_, rfl, ⟨⟨reg.sp, reg.r13, reg.r14, reg.r15, reg.ctrl⟩, reg.bx⟩, bp3⟩
      obtain ⟨u, go23, rest⟩ := go2
      rw [hun]
      exact ⟨_, u,
        by change max 1 (((Fn.fclose.ir place_fclose).counts 18).length - 0) +
             max 1 (((Fn.fclose.ir place_fclose).counts 23).length - 0) ≤ 5; decide,
        (StepsN.of_blockStep Fclose.lookup go18).trans (StepsN.of_blockStep Fclose.lookup go23),
        (straightBlk Fclose.lookup go18 (by decide) (by decide) (fcloseLoc 18 (by decide) rfl) hT).trans
        (straightBlk Fclose.lookup go23 (by decide) (by decide) (fcloseLoc 23 (by decide) rfl) hT), rest⟩
    · have hun : Fclose.unlinked c m p n head = m2 := by simp [Fclose.unlinked, m1, m2, eqH]
      have go : ∃ u, (Fclose.block 18 Fn.fclose.b18 w2 m2 s).blockStep image =
          .next (Fclose.block 19 Fn.fclose.b19 u m2 s) ∧
          Fclose.Live c u ∧ Llama2c.word u 5 = Llama2c.word w2 5 := by
        rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b18_eval, ax2', bx2, ite_eq_left rdHd, valHd]
        simp only [cmpSpec_ZF, beq_iff_eq, eqH, ↓reduceIte, Thread.transfer_jump_local,
          Thread.enter_of_func Fclose.lookup, Fn.fclose.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_, rfl, ⟨⟨r2.sp, r2.r13, r2.r14, r2.r15, r2.ctrl⟩, r2.bx⟩, rfl⟩
      obtain ⟨u, go18, rest⟩ := go
      rw [hun]
      exact ⟨_, u, by change max 1 (((Fn.fclose.ir place_fclose).counts 18).length - 0) ≤ 5; decide,
        StepsN.of_blockStep Fclose.lookup go18,
        straightBlk Fclose.lookup go18 (by decide) (by decide) (fcloseLoc 18 (by decide) rfl) hT, rest⟩
  obtain ⟨k3, w3, hk3, wk3, all3, r3, bp3⟩ := stepC
  exact ⟨_, w3, by omega, (wk1.trans wk2).trans wk3, (all1.trans all2).trans all3, r3, bp3.trans (bp2.trans bp1)⟩

private theorem oflUnlockStepsAll {c v m} (r : Fclose.Live c v) (h : Fclose.FastRoom .unlock c m)
    (s : List (Frame KernelData)) :
    ∃ (n : Nat) (w : Regs), n ≤ 8 ∧
      ∃ walk : StepsN image n (Fclose.block 19 Fn.fclose.b19 v m s)
        (Fclose.block 20 Fn.fclose.b20 w (Fclose.called c m Fclose.Hook.unlock.pc) s),
      StepsAll (StraightStep 0x406127) walk ∧ Fclose.Live c w ∧ Llama2c.word w 5 = Llama2c.word v 5 := by
  have hT : (0x406127 : BitVec 64) = 0x40ef09 ∨ (0x406127 : BitVec 64) = 0x406127 ∨ (0x406127 : BitVec 64) = 0x4044db :=
    .inr (.inl rfl)
  obtain ⟨inner, call19, args⟩ := Fclose.dispatch .unlock r h.write (fun e => nomatch e) s
  let st := Fclose.frame 20 Fclose.Hook.unlock.pc :: s
  let u0 : Thread KernelData := ⟨"__ofl_unlock", 0, 0,
    ⟨inner.args, Fn.__ofl_unlock.b0 place___ofl_unlock, inner.mem⟩, st⟩
  have entO : Thread.enterFn image "__ofl_unlock" inner.args inner.mem st = some u0 := by
    rw [Thread.enterFn_of_func lookupOflUnlock]; rfl
  change (Fclose.block 19 Fn.fclose.b19 v m s).blockStep image =
    .ofOption (Thread.enterFn image "__ofl_unlock" inner.args inner.mem st) at call19
  rw [entO] at call19
  obtain ⟨rdL, valL, apartL⟩ := h.lock rfl
  have rdL' : Readable inner.mem 0x4177b8 4 := by
    rw [args.store]; exact (KeptBytes.store m _ Fclose.Hook.unlock.pc).readable rdL
  have valL' : memLoad inner.mem 0x4177b8 32 = 0 := by
    rw [args.store]; exact (memLoad_memStore_apart_kernel m _ (by decide) apartL).trans valL
  have retIn := args.returnable h.read h.write
  -- __ofl_unlock b0 → __unlock b0
  have oflU0 : ∃ vu, u0.blockStep image =
      .next ⟨"__unlock", 0, 0, ⟨vu, Fn.__unlock.b0 place___unlock, inner.mem⟩, st⟩ ∧
      Keep inner.args vu ∧ Llama2c.word vu 7 = 0x4177b8 := by
    rw [Thread.blockStep_enter lookupOflUnlock, Fn.__ofl_unlock.b0_eval, Thread.transfer_jump_fn,
      Thread.enterFn_of_func lookupUnlock]
    exact ⟨_, rfl, Keep.refl _, rfl⟩
  obtain ⟨vu, goO0, keepO, arg7⟩ := oflU0
  -- __unlock b0 → b1
  have unlB0 : ∃ v1, (⟨"__unlock", 0, 0, ⟨vu, Fn.__unlock.b0 place___unlock, inner.mem⟩, st⟩ : Thread KernelData).blockStep image =
      .next ⟨"__unlock", 1, 0, ⟨v1, Fn.__unlock.b1 place___unlock, inner.mem⟩, st⟩ ∧ Keep vu v1 := by
    rw [Thread.blockStep_enter lookupUnlock, Fn.__unlock.b0_eval]
    have r7 : Readable inner.mem (Value.get 64 vu[7]) 4 := by change Readable inner.mem (Llama2c.word vu 7) 4; rw [arg7]; exact rdL'
    have z7 : memLoad inner.mem (Value.get 64 vu[7]) 32 = 0 := by change memLoad inner.mem (Llama2c.word vu 7) 32 = 0; rw [arg7]; exact valL'
    simp only [r7, z7, ↓reduceIte]
    change ∃ v1, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookupUnlock, Fn.__unlock.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, Keep.refl _⟩
  obtain ⟨v1, goU0, keepU⟩ := unlB0
  -- __unlock b1 → RET fclose b20
  have keepAll : Keep inner.args v1 := keepO.trans keepU
  have rr : Readable inner.mem (Value.get 64 v1[4]) 8 := by rw [keepAll.2.1]; exact retIn.1
  have low : (memLoad inner.mem (Value.get 64 v1[4]) 64).toNat < Memory.userLimit := by rw [keepAll.2.1]; exact retIn.2
  have guardEq := args.guard h.write
  have unlB1 : ∃ o : Fflush.Out,
      (⟨"__unlock", 1, 0, ⟨v1, Fn.__unlock.b1 place___unlock, inner.mem⟩, st⟩ : Thread KernelData).blockStep image =
        .next (Fclose.block 20 Fn.fclose.b20 o.values inner.mem s) ∧ inner.Returns o := by
    rw [Thread.blockStep_enter lookupUnlock, Fn.__unlock.b1_eval]
    simp only [rr, low, and_self, ↓reduceIte, Thread.transfer_returned]
    have acc : Frame.accepts (some ⟨64, Fclose.Hook.unlock.pc⟩) (some ⟨64, memLoad inner.mem (Value.get 64 v1[4]) 64⟩) = true := by
      rw [keepAll.2.1]; change Frame.accepts (some ⟨64, Fclose.Hook.unlock.pc⟩) (some ⟨64, inner.ret⟩) = true
      rw [guardEq]; decide
    rw [Thread.ret_call_of_accepts acc, Thread.enter_of_func Fclose.lookup]
    exact ⟨_, rfl, (leaf_returns keepAll rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1⟩
  obtain ⟨o, goU1, retO⟩ := unlB1
  let w19 := StepsN.of_blockStep Fclose.lookup call19
  let wO := StepsN.of_blockStep lookupOflUnlock goO0
  let wU0 := StepsN.of_blockStep lookupUnlock goU0
  let wU1 := StepsN.of_blockStep lookupUnlock goU1
  have a19 := straightBlk Fclose.lookup call19 (by decide) (by decide) (fcloseLoc 19 (by decide) rfl) hT
  have aO := straightBlk lookupOflUnlock goO0 (by decide) (by decide) oflUnlockLoc hT
  have aU0 := straightBlk lookupUnlock goU0 (by decide) (by decide) (unlockLoc 0 (by decide) rfl) hT
  have aU1 := straightBlk lookupUnlock goU1 (by decide) (by decide) (unlockLoc 1 (by decide) rfl) hT
  obtain ⟨live', bp'⟩ := args.back r retO
  have hLen : (((((Fn.fclose.ir place_fclose).counts 19).length - 0 +
      (((Fn.__ofl_unlock.ir place___ofl_unlock).counts 0).length - 0)) +
      (((Fn.__unlock.ir place___unlock).counts 0).length - 0)) +
      (((Fn.__unlock.ir place___unlock).counts 1).length - 0)) ≤ 8 := by decide
  have hwalk : ∃ walk : StepsN image _ (Fclose.block 19 Fn.fclose.b19 v m s)
      (Fclose.block 20 Fn.fclose.b20 o.values inner.mem s),
      StepsAll (StraightStep 0x406127) walk :=
    ⟨((w19.trans wO).trans wU0).trans wU1, ((a19.trans aO).trans aU0).trans aU1⟩
  rw [args.store] at hwalk
  obtain ⟨walk, all⟩ := hwalk
  exact ⟨_, o.values, hLen, walk, all, live', bp'⟩

private theorem fcloseUnlinkStepsAll_nil {c m v kind p n head}
    (r : Fclose.Live c v) (rep : FileRep m (Fclose.fp c) kind)
    (file : kind = .checkpoint ∨ kind = .tokenizer) (ax : Llama2c.word v 0 = 0)
    (h : Fclose.ReleaseRoom c m p n head) :
    ∃ (k : Nat) (w20 : Regs) (inner : Call) (u : Thread KernelData),
      k ≤ 46 ∧
      Thread.enterFn image "free" inner.args inner.mem [Fclose.frame 21 Fclose.Hook.getln.pc] = some u ∧
      ∃ walk : StepsN image k (Fclose.block 3 Fn.fclose.b3 v m []) u,
      StepsAll (StraightStep 0x406127) walk ∧
      Fclose.HookArgs .getln c (Fclose.unlocked c m p n head) w20 inner ∧
      Fclose.Live c w20 ∧ Llama2c.word w20 5 = ((Llama2c.word v 5).setWidth 32).setWidth 64 ∧
      inner.args[22] = v[22] := by
  have hT : (0x406127 : BitVec 64) = 0x40ef09 ∨ (0x406127 : BitVec 64) = 0x406127 ∨ (0x406127 : BitVec 64) = 0x4044db :=
    .inr (.inl rfl)
  obtain ⟨k1, w12, hk1, wk1, all1, r12, bp12⟩ := nonpermStepsAll r rep file ax []
  obtain ⟨k2, w13, hk2, wk2, all2, r13, bp13⟩ := unlistStepsAll r12 h.unlist []
  obtain ⟨k3, w14, hk3, wk3, all3, r14, ax14, bp14⟩ := oflLockStepsAll r13 h.lock []
  obtain ⟨k4, w19, hk4, wk4, all4, r19, bp19⟩ := unlinkStepsAll h.links r14 ax14 []
  obtain ⟨k5, w20, hk5, wk5, all5, r20, bp20⟩ := oflUnlockStepsAll r19 h.unlock []
  obtain ⟨rdG, _⟩ := h.buffer.getln rfl
  obtain ⟨inner, call20, args⟩ := Fclose.dispatch .getln r20 h.buffer.write (fun _ => rdG) []
  let st := [Fclose.frame 21 Fclose.Hook.getln.pc]
  let u : Thread KernelData := ⟨"free", 0, 0, ⟨inner.args, Fn.free.b0 place_free, inner.mem⟩, st⟩
  have entF : Thread.enterFn image "free" inner.args inner.mem st = some u := by
    rw [Thread.enterFn_of_func lookupFree]; rfl
  change (Fclose.block 20 Fn.fclose.b20 w20 (Fclose.unlocked c m p n head) []).blockStep image =
    .ofOption (Thread.enterFn image "free" inner.args inner.mem st) at call20
  rw [entF] at call20
  have wk6 := StepsN.of_blockStep Fclose.lookup call20
  have all6 := straightBlk Fclose.lookup call20 (by decide) (by decide) (fcloseLoc 20 (by decide) rfl) hT
  let walk := ((((wk1.trans wk2).trans wk3).trans wk4).trans wk5).trans wk6
  have hk6 : ((Fn.fclose.ir place_fclose).counts 20).length - 0 ≤ 2 := by decide
  have hLen : (((((k1 + k2) + k3) + k4) + k5) + (((Fn.fclose.ir place_fclose).counts 20).length - 0)) ≤ 46 := by omega
  have src : Thread.enter image "fclose" 3 v m [] = some (Fclose.block 3 Fn.fclose.b3 v m []) := by
    rw [Thread.enter_of_func Fclose.lookup]; rfl
  have startDir : Musl.Stdio.Direction.Start v[22] (Fclose.block 3 Fn.fclose.b3 v m []) :=
    ⟨"fclose", 3, v, m, [], by decide, trivial, rfl, src⟩
  have dfEq : inner.args[22] = v[22] :=
    Musl.Stdio.Direction.enterFnDF entF (Musl.Stdio.Direction.steps ⟨_, hLen, walk⟩ startDir.running)
  exact ⟨_, w20, inner, u, hLen, entF, walk,
    ((((all1.trans all2).trans all3).trans all4).trans all5).trans all6,
    args, r20, bp20.trans (bp19.trans (bp14.trans (bp13.trans bp12))), dfEq⟩

/-- Stage 3 walk from `fclose` b3 (`0x408451`) to `free(NULL)` b0 (`0x406127`). -/
theorem fcloseUnlinkWalk {l entry start x b c m v kind p n head s}
    (r : Fclose.Live c v) (rep : FileRep m (Fclose.fp c) kind)
    (file : kind = .checkpoint ∨ kind = .tokenizer) (ax : Llama2c.word v 0 = 0)
    (h : Fclose.ReleaseRoom c m p n head)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted)
    (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (Fclose.block 3 Fn.fclose.b3 v m s))
    (only : OnlyTask x.machine l.tid)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern : KernelFacts l x.machine)
    (next : ∀ {now y w20 inner u q},
      now = start ++ q → OutsidePrefix l start q → atPrefix l now = y.machine →
      (Ladder.trace P l.initial now).ending = .exhausted →
      Agrees instrs.lifting y → Running y l.tid (u.withStore y.machine.external) →
      OnlyTask y.machine l.tid →
      Calls.AllocatorReplies.PhysicalFacts l y.machine → KernelFacts l y.machine →
      WalkReceipts l now start now → NoAlloc l start now →
      TimersExpired inner.mem y.machine.external →
      Thread.enterFn image "free" inner.args inner.mem (Fclose.frame 21 Fclose.Hook.getln.pc :: s) = some u →
      Fclose.HookArgs .getln c (Fclose.unlocked c m p n head) w20 inner →
      Fclose.Live c w20 → Llama2c.word w20 5 = ((Llama2c.word v 5).setWidth 32).setWidth 64 →
      inner.args[22] = v[22] →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (46 + armedCount x.machine.external)) := by
  obtain ⟨k, w20, inner, u0, hle, ent0, walk0, all0, args, r20, bp20, dfEq⟩ :=
    fcloseUnlinkStepsAll_nil r rep file ax h
  have walk := walk0.append s
  have all := stepsAll_append all0 s (fun _ hp => straightStep_withStack hp)
  have entS : Thread.enterFn image "free" inner.args inner.mem (Fclose.frame 21 Fclose.Hook.getln.pc :: s) =
      some (u0.withStack (u0.stack ++ s)) := by
    rw [Thread.enterFn_stack_eq ent0]
    rw [Thread.enterFn_stack (stack := [Fclose.frame 21 Fclose.Hook.getln.pc])
      (Fclose.frame 21 Fclose.Hook.getln.pc :: s), ent0]
    rfl
  have hUeq : u0.withStack (u0.stack ++ s) =
      ⟨"free", 0, 0, ⟨inner.args, Fn.free.b0 place_free, inner.mem⟩, Fclose.frame 21 Fclose.Hook.getln.pc :: s⟩ := by
    have e : Thread.enterFn image "free" inner.args inner.mem (Fclose.frame 21 Fclose.Hook.getln.pc :: s) =
        some ⟨"free", 0, 0, ⟨inner.args, Fn.free.b0 place_free, inner.mem⟩, Fclose.frame 21 Fclose.Hook.getln.pc :: s⟩ := by
      rw [Thread.enterFn_of_func lookupFree]; rfl
    exact Option.some.inj (entS.symm.trans e)
  have pcU : Thread.pc image (u0.withStack (u0.stack ++ s)) = some 0x406127 := by rw [hUeq]; rfl
  have storeU : (u0.withStack (u0.stack ++ s)).cursor.store = inner.mem := by rw [hUeq]
  have res := straightWalk walk all pcU (by decide) ex state ag run only phys kern
    (fun pos agY runY onlyY pcY => by
      obtain ⟨q, rfl, out, stY, physY, kernY, times, thEq, wr⟩ := pos.atTarget runY pcY
      subst thEq
      have ripY : (atPrefix l (start ++ q)).RIP = 0x406127 := stY ▸ ripOfPc agY runY pcY
      have noA := noAlloc_of_outside out ⟨by rw [ripY]; decide, by rw [ripY]; decide⟩
      exact next rfl out stY out.exhausted agY runY onlyY physY kernY wr noA
        (storeU ▸ times) entS args r20 bp20 dfEq)
  exact ⟨res.game.weaken (by omega), res.sites⟩

/-! ### 3. Stage 4a: 4-instruction `free(NULL)` (`0x406127` → `fclose` b21 `0x4084cd`) -/

private def FreeNullStep (t : Thread KernelData) : Prop :=
  ((t.fn = "free" ∧ t.label = 0) ∨ (t.fn = "__libc_free" ∧ (t.label = 0 ∨ t.label = 38))) ∧
  ExpiryLocal code t.cursor.body

private theorem FreeNullStep.straight {t} (h : FreeNullStep t) :
    FcloseStraightBlock t.fn t.label = true := by
  rcases h.1 with ⟨hfn, hlb⟩ | ⟨hfn, hlb | hlb⟩ <;> simp [FcloseStraightBlock, hfn, hlb]

private theorem FreeNullStep.withStore {t m} (h : FreeNullStep t) :
    FreeNullStep (t.withStore m) := h

private theorem freeNullPCNe {t : Thread KernelData} (h : FreeNullStep t) :
    Thread.pc image t ≠ some 0x4084cd ∧ Thread.pc image t ≠ some 0x40639d ∧ Thread.pc image t ≠ some 0x406040 := by
  rcases h.1 with ⟨hfn, hlb⟩ | ⟨hfn, hlb | hlb⟩
  · have lk : image.entry t.fn = some ⟨Fn.free.fn, place_free⟩ := by rw [hfn]; rfl
    have sat : ∀ pc : BitVec 64, (fun pc : BitVec 64 => pc != 0x4084cd && pc != 0x40639d && pc != 0x406040) pc = true →
        pc ≠ 0x4084cd ∧ pc ≠ 0x40639d ∧ pc ≠ 0x406040 := by
      intro pc hp; simp only [Bool.and_eq_true, bne_iff_ne] at hp; exact ⟨hp.1.1, hp.1.2, hp.2⟩
    have ok : (0 :: Linux.Decode.tableVals Fn.free.fn.code.offsets).all
        (fun off => let pc := place_free.base + BitVec.ofNat 64 off
          pc != 0x4084cd && pc != 0x40639d && pc != 0x406040) = true := by decide +kernel
    let k := Fn.free.fn.code.firsts.get t.label + t.index
    have mem := List.all_eq_true.mp ok _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals Fn.free.fn.code.offsets k))
    have hpc := sat _ mem
    change (image.entry t.fn).map _ ≠ _ ∧ (image.entry t.fn).map _ ≠ _ ∧ (image.entry t.fn).map _ ≠ _
    rw [lk, Option.map_some]
    exact ⟨fun e => hpc.1 (Option.some.inj e), fun e => hpc.2.1 (Option.some.inj e), fun e => hpc.2.2 (Option.some.inj e)⟩
  all_goals
    have lk : image.entry t.fn = some ⟨Fn.__libc_free.fn, place___libc_free⟩ := by rw [hfn]; rfl
    have ok : (0 :: Linux.Decode.tableVals Fn.__libc_free.fn.code.offsets).all
        (fun off => let pc := place___libc_free.base + BitVec.ofNat 64 off
          pc != 0x4084cd && pc != 0x40639d && pc != 0x406040) = true := by decide +kernel
    let k := Fn.__libc_free.fn.code.firsts.get t.label + t.index
    have mem := List.all_eq_true.mp ok _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals Fn.__libc_free.fn.code.offsets k))
    simp only [Bool.and_eq_true, bne_iff_ne] at mem
    change (image.entry t.fn).map _ ≠ _ ∧ (image.entry t.fn).map _ ≠ _ ∧ (image.entry t.fn).map _ ≠ _
    rw [lk, Option.map_some]
    exact ⟨fun e => mem.1.1 (Option.some.inj e), fun e => mem.1.2 (Option.some.inj e), fun e => mem.2 (Option.some.inj e)⟩

private def LibcFreeNullStep (t : Thread KernelData) : Prop :=
  t.fn = "__libc_free" ∧ (t.label = 0 ∨ t.label = 38) ∧ ExpiryLocal code t.cursor.body

private theorem LibcFreeNullStep.nonFree {t} (h : LibcFreeNullStep t) :
    FcloseNonFreeBlock t.fn t.label = true := by
  rcases h with ⟨hfn, hlb | hlb, _⟩ <;> simp [FcloseNonFreeBlock, FcloseStraightBlock, hfn, hlb]

private theorem LibcFreeNullStep.toFreeNull {t} (h : LibcFreeNullStep t) : FreeNullStep t :=
  ⟨.inr ⟨h.1, h.2.1⟩, h.2.2⟩

private theorem LibcFreeNullStep.withStore {t m} (h : LibcFreeNullStep t) :
    LibcFreeNullStep (t.withStore m) := h

private theorem freeNullStepsAll {inner : Call} (ret : inner.Returnable)
    (guard : inner.ret = Fclose.Hook.getln.pc) (null : Llama2c.word inner.args 7 = 0)
    (s : List (Frame KernelData)) :
    ∃ (o : Fflush.Out) (t1 : Thread KernelData),
      (⟨"free", 0, 0, ⟨inner.args, Fn.free.b0 place_free, inner.mem⟩, Fclose.frame 21 Fclose.Hook.getln.pc :: s⟩ : Thread KernelData).step image =
        .next t1 ∧
      ∃ walk : StepsN image 3 t1 (Fclose.block 21 Fn.fclose.b21 o.values inner.mem s),
      StepsAll LibcFreeNullStep walk ∧ inner.Returns o ∧ o.values[22] = inner.args[22] := by
  let st := Fclose.frame 21 Fclose.Hook.getln.pc :: s
  have goFree : ∃ w0, (⟨"free", 0, 0, ⟨inner.args, Fn.free.b0 place_free, inner.mem⟩, st⟩ : Thread KernelData).blockStep image =
      .next ⟨"__libc_free", 0, 0, ⟨w0, Fn.__libc_free.b0 place___libc_free, inner.mem⟩, st⟩ ∧
      Llama2c.word w0 4 = inner.rsp ∧ Llama2c.word w0 7 = 0 ∧ CalleeSavedKept inner.args w0 ∧ w0[22] = inner.args[22] := by
    rw [Thread.blockStep_enter lookupFree, Fn.free.b0_eval, Thread.transfer_jump_fn,
      Thread.enterFn_of_func lookupLibcFree]
    exact ⟨_, rfl, rfl, null, CalleeSavedKept.refl _, rfl⟩
  obtain ⟨w0, go0, sp0, null0, cs0, df0⟩ := goFree
  have step0 : (⟨"free", 0, 0, ⟨inner.args, Fn.free.b0 place_free, inner.mem⟩, st⟩ : Thread KernelData).step image =
      .next ⟨"__libc_free", 0, 0, ⟨w0, Fn.__libc_free.b0 place___libc_free, inner.mem⟩, st⟩ := by
    have w1 : StepsN image 1 _ _ := StepsN.of_blockStep (F := Fn.free.ir place_free) lookupFree go0
    cases w1 with | succ s' r' => cases r'; exact s'
  have goB0 : ∃ w1, (⟨"__libc_free", 0, 0, ⟨w0, Fn.__libc_free.b0 place___libc_free, inner.mem⟩, st⟩ : Thread KernelData).blockStep image =
      .next ⟨"__libc_free", 38, 0, ⟨w1, Fn.__libc_free.b38 place___libc_free, inner.mem⟩, st⟩ ∧
      Llama2c.word w1 4 = inner.rsp ∧ CalleeSavedKept inner.args w1 ∧ w1[22] = inner.args[22] := by
    unfold Llama2c.word at null0
    rw [Thread.blockStep_enter lookupLibcFree, Fn.__libc_free.b0_eval, null0]
    exact ⟨_, rfl, sp0, cs0, df0⟩
  obtain ⟨w1, go1, sp1, cs1, df1⟩ := goB0
  have goB38 : ∃ o : Fflush.Out,
      (⟨"__libc_free", 38, 0, ⟨w1, Fn.__libc_free.b38 place___libc_free, inner.mem⟩, st⟩ : Thread KernelData).blockStep image =
        .next (Fclose.block 21 Fn.fclose.b21 o.values inner.mem s) ∧
      inner.Returns o ∧ o.values[22] = inner.args[22] := by
    unfold Llama2c.word at sp1
    rw [Thread.blockStep_enter lookupLibcFree, Fn.__libc_free.b38_eval, sp1]
    have tag : memLoad inner.mem inner.rsp 64 = inner.ret := rfl
    simp only [ret.1, tag, ret.2, and_self, ↓reduceIte, Thread.transfer_returned]
    have acc : Frame.accepts (some ⟨64, Fclose.Hook.getln.pc⟩) (some ⟨64, inner.ret⟩) = true := by
      rw [guard]; decide
    rw [Thread.ret_call_of_accepts acc, Thread.enter_of_func Fclose.lookup]
    exact ⟨_, rfl, ⟨rfl, rfl, cs1⟩, df1⟩
  obtain ⟨o, go2, retO, dfO⟩ := goB38
  have w1_ : StepsN image 2 _ _ := StepsN.of_blockStep (F := Fn.__libc_free.ir place___libc_free) lookupLibcFree go1
  have w2_ : StepsN image 1 _ _ := StepsN.of_blockStep (F := Fn.__libc_free.ir place___libc_free) lookupLibcFree go2
  have a1_ : StepsAll LibcFreeNullStep w1_ :=
    StepsAll.of_blockStep (F := Fn.__libc_free.ir place___libc_free) lookupLibcFree go1 rfl
      (by change 0 < ((Fn.__libc_free.ir place___libc_free).counts 0).length; decide)
      (libcFreeLoc 0 (by decide) rfl)
      (fun t hfn hlb _ hloc => ⟨hfn, .inl hlb, hloc⟩)
  have a2_ : StepsAll LibcFreeNullStep w2_ :=
    StepsAll.of_blockStep (F := Fn.__libc_free.ir place___libc_free) lookupLibcFree go2 rfl
      (by change 0 < ((Fn.__libc_free.ir place___libc_free).counts 38).length; decide)
      (libcFreeLoc 38 (by decide) rfl)
      (fun t hfn hlb _ hloc => ⟨hfn, .inr hlb, hloc⟩)
  exact ⟨o, _, step0, w1_.trans w2_, a1_.trans a2_, retO, dfO⟩

/-- Position along the 4-instruction `free(NULL)` walk, carrying `FreeLog`,
    `NoAlloc`, `PhysicalFacts`, `KernelFacts`, and `TimersExpired`. -/
private def FreeNullPos (l : Launch) (start : List Decision) (endTh : Thread KernelData)
    (now : List Decision) (y : State image) : Prop :=
  start <+: now ∧
  (Ladder.trace P l.initial now).ending = .exhausted ∧
  atPrefix l now = y.machine ∧
  Calls.AllocatorReplies.PhysicalFacts l y.machine ∧
  KernelFacts l y.machine ∧
  FreeLog l Fclose.Hook.getln.pc start now ∧
  NoAlloc l start now ∧
  ∃ u rem v, ∃ walk : StepsN image rem u v,
    rem ≤ 4 ∧
    StepsAll FreeNullStep walk ∧
    (∀ j < rem, ∀ t, StepsN image j u t → ¬ (rem = 4 ∧ j = 0) → LibcFreeNullStep t) ∧
    (rem = 4 → FreeEntryAt l Fclose.Hook.getln.pc start now) ∧
    TimersExpired endTh.cursor.store v.cursor.store ∧
    v = endTh.withStore v.cursor.store ∧
    AtThread l.tid y u ∧ OnlyTask y.machine l.tid

private theorem freeNullPos_step {u rem v} {walk : StepsN image rem u v}
    (all : StepsAll FreeNullStep walk)
    (sub : ∀ j < rem, ∀ t, StepsN image j u t → ¬ (rem = 4 ∧ j = 0) → LibcFreeNullStep t)
    (pcEnd : Thread.pc image v = some Fclose.Hook.getln.pc)
    (away : Thread.pc image u ≠ some Fclose.Hook.getln.pc) :
    ∃ rem' mid, u.step image = .next mid ∧ ∃ rest : StepsN image rem' mid v,
      rem = rem' + 1 ∧ FreeNullStep u ∧ StepsAll FreeNullStep rest ∧
      (rem < 4 → LibcFreeNullStep u) ∧
      (∀ j < rem', ∀ t, StepsN image j mid t → ¬ (rem' = 4 ∧ j = 0) → LibcFreeNullStep t) := by
  cases walk with
  | zero => exact (away pcEnd).elim
  | @succ rem' _ mid _ step rest =>
    refine ⟨rem', mid, step, rest, rfl,
      StepsAll.head (step := step) (rest := rest) all,
      StepsAll.tail (step := step) (rest := rest) all,
      fun hlt => sub 0 (Nat.zero_lt_succ _) u (.zero u) (by omega),
      fun j hj t hjt _ => sub (j + 1) (Nat.succ_lt_succ hj) t (.succ step hjt) (by simp)⟩

private theorem freeNull_notPopped {l start now y u}
    (state : atPrefix l now = y.machine) (active : AtThread l.tid y u)
    (step : FreeNullStep u) (orig : FreeEntryAt l Fclose.Hook.getln.pc start start) :
    ¬ Llama2c.Main.BuildTokenizerSampler.poppedAt l start now := by
  intro pop
  have saved : memLoad (atPrefix l start).external (reg (atPrefix l start) .rsp) 64 = Fclose.Hook.getln.pc :=
    Llama2c.Main.Cleanup.Epilogue.loadSaved orig.word_
  have ripEq : (atPrefix l now).RIP = Fclose.Hook.getln.pc := pop.2.trans saved
  rw [state] at ripEq
  have pcSome : Thread.pc image u = some Fclose.Hook.getln.pc := by
    obtain ⟨e, found, rip⟩ := active.relation.boundary.rip
    change y.machine.RIP = _ at rip
    change (image.entry u.fn).map _ = some Fclose.Hook.getln.pc
    rw [found, Option.map_some, ← rip, ripEq]
  exact (freeNullPCNe step).1 pcSome

private theorem freeNull_public {l start now y u rem}
    (hle : rem ≤ 4) (state : atPrefix l now = y.machine) (active : AtThread l.tid y u)
    (at4 : rem = 4 → FreeEntryAt l Fclose.Hook.getln.pc start now)
    (lt4 : rem < 4 → LibcFreeNullStep u) :
    Llama2c.Main.BuildTokenizerSampler.publicAt l now → FreeEntryAt l Fclose.Hook.getln.pc start now := by
  intro pub
  by_cases h4 : rem = 4
  · exact at4 h4
  · exact (straightNonFreeNotPublic active.agrees active.running state (lt4 (by omega)).nonFree pub).elim

private theorem freeNull_noAlloc_step {l start now d} {y : State image}
    (old : NoAlloc l start now)
    (state' : atPrefix l (now ++ [d]) = y.machine)
    (ne1 : y.machine.RIP ≠ 0x40639d) (ne2 : y.machine.RIP ≠ 0x406040) :
    NoAlloc l start (now ++ [d]) := by
  intro q hsq hqe
  by_cases le : q.length ≤ now.length
  · exact old q hsq (List.prefix_of_prefix_length_le hqe ⟨[d], rfl⟩ le)
  · have eq : q = now ++ [d] := hqe.eq_of_length_le (by simp; omega)
    rw [eq, state']
    exact ⟨ne1, ne2⟩

private theorem freeNull_ripNe {l : Launch} {y u endTh rem v} {walk : StepsN image rem u v}
    (all : StepsAll FreeNullStep walk) (hv : v = endTh.withStore v.cursor.store)
    (pcEnd : Thread.pc image endTh = some Fclose.Hook.getln.pc)
    (active : AtThread l.tid y u) :
    y.machine.RIP ≠ 0x40639d ∧ y.machine.RIP ≠ 0x406040 := by
  cases walk with
  | zero =>
    have hpc : Thread.pc image u = some Fclose.Hook.getln.pc := by rw [hv]; exact pcEnd
    have hrip : y.machine.RIP = Fclose.Hook.getln.pc := ripOfPc active.agrees active.running hpc
    exact ⟨by rw [hrip]; decide, by rw [hrip]; decide⟩
  | @succ _ _ _ _ step rest =>
    have hs := StepsAll.head (step := step) (rest := rest) all
    have hne := freeNullPCNe hs
    obtain ⟨e, found, rip⟩ := active.relation.boundary.rip
    have pcU : Thread.pc image u = some y.machine.RIP := by
      change (image.entry u.fn).map _ = some y.machine.RIP
      rw [found, Option.map_some, ← rip]
    exact ⟨fun h => hne.2.1 (pcU.trans (congrArg some h)),
           fun h => hne.2.2 (pcU.trans (congrArg some h))⟩

private theorem freeNull_stepsN_openFiles {n} {u v : Thread KernelData} (walk : StepsN image n u v) :
    v.cursor.store.openFiles = u.cursor.store.openFiles := by
  induction walk with
  | zero => rfl
  | succ step _ ih =>
    have h := congrArg KernelData.openFiles (thread_step_store step)
    exact ih.trans h

private theorem freeNullSub_expired {rem} {u v : Thread KernelData} {walk : StepsN image rem u v}
    (sub : ∀ j < rem, ∀ t, StepsN image j u t → ¬ (rem = 4 ∧ j = 0) → LibcFreeNullStep t)
    (loc : ∀ {j w}, StepsN image j u w → j < rem → ExpiryLocal code w.cursor.body)
    (fl : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    ∀ j < rem, ∀ t, StepsN image j (u.withStore (expiredKernel u.cursor.store fl st dl tm)) t →
      ¬ (rem = 4 ∧ j = 0) → LibcFreeNullStep t := by
  intro j hj t hjt hne
  have hwalk := expiredPath walk loc fl st dl tm
  -- Induct on `j` along `walk` to show `t = w.withStore _` for the matching prefix `w`.
  have matchStep : ∀ {m a b} (p : StepsN image m a b)
      (locP : ∀ {k w}, StepsN image k a w → k < m → ExpiryLocal code w.cursor.body)
      {k} (hk : k < m) {t'} (hkt : StepsN image k (a.withStore (expiredKernel a.cursor.store fl st dl tm)) t'),
      ∃ w, StepsN image k a w ∧ t' = w.withStore (expiredKernel w.cursor.store fl st dl tm) := by
    intro m a b p
    induction p with
    | zero => intro _ _ hk; exact (Nat.not_lt_zero _ hk).elim
    | @succ m' a mid b s1 r1 ih =>
      intro locP k hk t' hkt
      cases k with
      | zero => cases hkt; exact ⟨a, .zero a, rfl⟩
      | succ k' =>
        cases hkt with
        | succ s' r' =>
          have sExp := stepExpiredOfLocal (locP (.zero a) (Nat.zero_lt_succ _)) s1 fl st dl tm
          rw [sExp] at s'; cases s'
          obtain ⟨w, hw, rfl⟩ := ih (fun hlt hkl => locP (.succ s1 hlt) (Nat.succ_lt_succ hkl))
            (Nat.lt_of_succ_lt_succ hk) r'
          exact ⟨w, .succ s1 hw, rfl⟩
  obtain ⟨w, hw, rfl⟩ := matchStep walk loc hj hjt
  exact (sub j hj w hw hne).withStore

private theorem freeEntryAt_sameState {l caller start now next}
    (h : FreeEntryAt l caller start now)
    (ex' : (Ladder.trace P l.initial next).ending = .exhausted)
    (eq : atPrefix l next = atPrefix l now) :
    FreeEntryAt l caller start next := by
  refine ⟨⟨⟨next, ex', rfl⟩, eq ▸ h.pc.current, eq ▸ h.pc.user, eq ▸ h.pc.rip⟩,
    eq ▸ h.sp, eq ▸ h.word_⟩

private theorem freeEntryAt_expired {l caller start now next fl st dl tm} {y : State image}
    (h : FreeEntryAt l caller start now)
    (stateNow : atPrefix l now = y.machine)
    (ex' : (Ladder.trace P l.initial next).ending = .exhausted)
    (stateNext : atPrefix l next = (expiredState y fl st dl tm).machine)
    (times : TimersExpired y.machine.external (expiredKernel y.machine.external fl st dl tm)) :
    FreeEntryAt l caller start next := by
  have eqCur : (expiredState y fl st dl tm).machine.external.current = y.machine.external.current :=
    times.memory.2.2.1
  have eqTasks : (expiredState y fl st dl tm).machine.external.tasks = y.machine.external.tasks :=
    times.memory.2.2.2
  have eqRip : (atPrefix l next).RIP = Cut.freeSampler.pc := by
    rw [stateNext]; change y.machine.RIP = _; rw [← stateNow]; exact h.pc.rip
  have eqSp : reg (atPrefix l next) .rsp = reg (atPrefix l start) .rsp := by
    rw [stateNext]; change reg y.machine .rsp = _; rw [← stateNow]; exact h.sp
  have hcur : (atPrefix l next).external.current = some l.tid := by
    rw [stateNext, eqCur, ← stateNow]; exact h.pc.current
  have huser : ∃ t, (atPrefix l next).external.task? l.tid = some t ∧ t.phase = .user := by
    rw [stateNext]; unfold KernelData.task?; rw [eqTasks, ← stateNow]; exact h.pc.user
  have hword : Composition.Word (atPrefix l next) (reg (atPrefix l next) .rsp) 8 caller.toNat := by
    rw [eqSp, stateNext]
    have hw : Composition.Word y.machine (reg (atPrefix l start) .rsp) 8 caller.toNat := by
      have h1 := h.word_; rw [h.sp, stateNow] at h1; exact h1
    obtain ⟨sp, hsp, hbytes⟩ := hw
    refine ⟨sp, times.memory.1.trans hsp, ?_⟩
    have hbk : (expiredState y fl st dl tm).machine.external.backing = y.machine.external.backing := times.memory.2.1
    rw [hbk]; exact hbytes
  exact ⟨⟨⟨next, ex', rfl⟩, hcur, huser, eqRip⟩, eqSp, hword⟩

private noncomputable def freeNullSpan {l entry endTh} (start : List Decision)
    (orig : FreeEntryAt l Fclose.Hook.getln.pc start start)
    (pcEnd : Thread.pc image endTh = some Fclose.Hook.getln.pc) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) Fclose.Hook.getln.pc where
  holds := FreeNullPos l start endTh
  physical h := h.2.2.1
  safe h _ _ := h.2.2.2.1.safe
  network h _ _ id ev := engine_network_absent id ev (h.2.2.2.2.1.socketAbsent id)
  zombies h _ _ := by obtain ⟨_, _, one, _, _⟩ := h.2.2.2.2.1.staged; exact one.zombies
  sites h _ run away := by
    obtain ⟨_, _, state, _, _, _, _, u, rem, v, walk, _, all, sub, _, _, hv, active, _⟩ := h
    have same := runningUnique run active.running; subst same
    have hpcV : Thread.pc image v = some Fclose.Hook.getln.pc := by rw [hv]; exact pcEnd
    obtain ⟨_, _, _, _, _, hs, _, _, _⟩ := freeNullPos_step all sub hpcV away
    exact straightSiteFacts active.agrees active.running state hs.straight
  boundary := by
    intro now y h done_
    obtain ⟨_, _, _, _, _, _, _, u, rem, v, walk, _, all, _, _, _, hv, active, _⟩ := h
    have hpcV : Thread.pc image v = some Fclose.Hook.getln.pc := by rw [hv]; exact pcEnd
    cases walk with
    | zero =>
      have r1 : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
      have r2 : (Machine.ThreadContext.capture y.machine).RIP = Fclose.Hook.getln.pc :=
        ripOfPc active.agrees active.running hpcV
      exact absurd (r2.symm.trans r1) (by decide)
    | @succ _ _ _ _ step rest =>
      exact (straightNotBack active.agrees active.running
        (StepsAll.head (step := step) (rest := rest) all).straight done_).elim
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨hpre, ex, state, phys, kern, flog, noA, u', rem, v, walk, hle, all, sub, at4, timesEnd, hv, active, only⟩ := h
    have same := runningUnique run active.running; subst same
    have hpcV : Thread.pc image v = some Fclose.Hook.getln.pc := by rw [hv]; exact pcEnd
    obtain ⟨rem', mid, step, rest, rfl, hs, allRest, lt4, subRest⟩ := freeNullPos_step all sub hpcV away
    obtain ⟨after_, alone⟩ := active.afterRun only step go
    obtain ⟨ex', state'⟩ := appendDecision ex (by change Engine.step P (atPrefix l now) _ = _; rw [state]; exact (step_next go).1)
    have forms := straightCursor active.relation.boundary hs.straight
    have phys' := phys.instruction forms active.agrees active.running after_.agrees after_.running step
    have storeEq := thread_step_store step
    have pagesEq := threadNextPage step
    rw [active.relation.store, after_.relation.store] at storeEq pagesEq
    have kern' := Llama2c.Main.BuildTokenizerSampler.kernelOnMain kern storeEq pagesEq
    have flog' := flog.step (.run i) orig (freeNull_notPopped state active hs orig)
      (freeNull_public hle state active at4 lt4)
    have ripNe := freeNull_ripNe (l := l) allRest hv pcEnd after_
    have noA' := freeNull_noAlloc_step noA state' ripNe.1 ripNe.2
    exact ⟨hpre.trans ⟨[.run i], rfl⟩, ex', state', phys', kern', flog', noA',
      mid, rem', v, rest, by omega, allRest, subRest, fun h4 => by omega,
      timesEnd, hv, after_, alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨hpre, ex, state, phys, kern, flog, noA, u', rem, v, walk, hle, all, sub, at4, timesEnd, hv, active, only⟩ := h
    have same := runningUnique run active.running; subst same
    have hpcV : Thread.pc image v = some Fclose.Hook.getln.pc := by rw [hv]; exact pcEnd
    obtain ⟨_, _, _, _, _, hs, _, lt4, _⟩ := freeNullPos_step all sub hpcV away
    obtain ⟨ex', state'⟩ := appendDecision ex (by change Engine.step P (atPrefix l now) _ = _; rw [state]; exact (step_next go).1)
    have flog' := flog.step (.schedule d) orig (freeNull_notPopped state active hs orig)
      (freeNull_public hle state active at4 lt4)
    have ripNe := freeNull_ripNe (l := l) all hv pcEnd active
    have noA' := freeNull_noAlloc_step noA state' ripNe.1 ripNe.2
    exact ⟨hpre.trans ⟨[.schedule d], rfl⟩, ex', state', phys, kern, flog', noA',
      u, rem, v, walk, hle, all, sub, fun h4 => freeEntryAt_sameState (at4 h4) ex' (state'.trans state.symm),
      timesEnd, hv, active, only⟩
  keepTrigger := by
    intro now y z fl a u h _ run away go
    obtain ⟨hpre, ex, state, phys, kern, flog, noA, u', rem, v, walk, hle, all, sub, at4, timesEnd, hv, active, only⟩ := h
    have same := runningUnique run active.running; subst same
    have hpcV : Thread.pc image v = some Fclose.Hook.getln.pc := by rw [hv]; exact pcEnd
    obtain ⟨_, _, _, _, _, hs, _, lt4, _⟩ := freeNullPos_step all sub hpcV away
    obtain ⟨ex', state'⟩ := appendDecision ex (by change Engine.step P (atPrefix l now) _ = _; rw [state]; exact (step_next go).1)
    have flog' := flog.step (.trigger fl a) orig (freeNull_notPopped state active hs orig)
      (freeNull_public hle state active at4 lt4)
    rcases active.agrees.trigger_every fl a with no | ⟨opened, st, dl, tm, found, kind, armed, go', _⟩
    · rw [go] at no; cases no
    rw [go'] at go; cases go
    have locAll : ∀ {j w}, StepsN image j u w → j < rem → ExpiryLocal code w.cursor.body :=
      fun hjw hlt => (all _ hlt _ hjw).2
    have walk' := expiredPath walk locAll fl st dl tm
    have all' := StepsAll.expired all locAll (fun _ _ hp => hp.withStore) fl st dl tm
    have sub' := freeNullSub_expired (walk := walk) sub locAll fl st dl tm
    have runs : Running (expiredState y fl st dl tm) l.tid
        (u.withStore (expiredKernel u.cursor.store fl st dl tm)) := by
      rw [active.relation.store]; exact active.running.expired ..
    have active' : AtThread l.tid (expiredState y fl st dl tm)
        (u.withStore (expiredKernel u.cursor.store fl st dl tm)) :=
      ⟨active.agrees.expired fl st dl tm, runs⟩
    have vOpen : v.cursor.store.openFiles = y.machine.external.openFiles :=
      (freeNull_stepsN_openFiles walk).trans (congrArg KernelData.openFiles active.relation.store)
    have timesEnd' : TimersExpired endTh.cursor.store (expiredKernel v.cursor.store fl st dl tm) :=
      timesEnd.appendExpiry tm (vOpen ▸ found) kind armed
    have hv' : v.withStore (expiredKernel v.cursor.store fl st dl tm) =
        endTh.withStore (expiredKernel v.cursor.store fl st dl tm) := by
      rw [hv]; rfl
    let e : Expiration := ⟨fl, st, dl, tm⟩
    have arm : e.armed y.machine.external := ⟨opened, found, kind, armed⟩
    have phys' : Calls.AllocatorReplies.PhysicalFacts l (expiredState y fl st dl tm).machine :=
      ⟨e.safe phys.safe arm, pipeFrameAfterExpiry dl tm phys.pipe found kind,
       ⟨phys.space.regions, phys.space.ordered,
        ⟨phys.space.allocated.files, phys.space.allocated.mapped⟩⟩, phys.apart⟩
    have kern' : KernelFacts l (expiredState y fl st dl tm).machine :=
      e.kernel kern phys.safe arm
    have ripNe := freeNull_ripNe (l := l) all' hv' pcEnd active'
    have noA' := freeNull_noAlloc_step noA state' ripNe.1 ripNe.2
    exact ⟨hpre.trans ⟨[.trigger fl a], rfl⟩, ex', state', phys', kern', flog', noA',
      _, rem, _, walk', hle, all', sub',
      fun h4 => freeEntryAt_expired (at4 h4) state ex' state' ((TimersExpired.refl _).appendExpiry tm found kind armed),
      timesEnd', hv', active', onlyTask_expiredKernel only fl st dl tm⟩
  decode := by
    intro now y z i u h _ run away go
    obtain ⟨_, _, _, _, _, _, _, u', rem, v, walk, _, all, sub, _, _, hv, active, _⟩ := h
    have same := runningUnique run active.running; subst same
    have hpcV : Thread.pc image v = some Fclose.Hook.getln.pc := by rw [hv]; exact pcEnd
    obtain ⟨_, _, _, _, _, hs, _, _, _⟩ := freeNullPos_step all sub hpcV away
    exact straightObserved active.agrees active.running hs.straight

/-- Run Stage 4a (`free(NULL)` b0 `0x406127` → `fclose` b21 `0x4084cd`),
    sealing `WalkReceipts`, `Released l start now J J`, `HeapAt l now J`,
    and `NoAlloc l start now`, while keeping exact `TimersExpired` memory. -/
theorem freeNullWalk {l entry start x b J} {inner : Call} {s}
    (ret : inner.Returnable) (guard : inner.ret = Fclose.Hook.getln.pc)
    (null : Llama2c.word inner.args 7 = 0)
    (memEq : inner.mem = x.machine.external)
    (top : inner.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted)
    (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x)
    (run : Running x l.tid ⟨"free", 0, 0, ⟨inner.args, Fn.free.b0 place_free, inner.mem⟩,
      Fclose.frame 21 Fclose.Hook.getln.pc :: s⟩)
    (only : OnlyTask x.machine l.tid)
    (heap : HeapAt l start J)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern : KernelFacts l x.machine)
    (next : ∀ {now y o},
      start <+: now → (Ladder.trace P l.initial now).ending = .exhausted →
      atPrefix l now = y.machine →
      Agrees instrs.lifting y →
      Running y l.tid (Fclose.block 21 Fn.fclose.b21 o.values y.machine.external s) →
      OnlyTask y.machine l.tid →
      Calls.AllocatorReplies.PhysicalFacts l y.machine → KernelFacts l y.machine →
      WalkReceipts l now start now → Released l start now J J → HeapAt l now J →
      NoAlloc l start now → TimersExpired inner.mem y.machine.external →
      inner.Returns o → o.values[22] = inner.args[22] →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (4 + armedCount x.machine.external)) := by
  obtain ⟨o, t1, step0, walk3, all3, retO, dfO⟩ := freeNullStepsAll ret guard null s
  let startTh : Thread KernelData := ⟨"free", 0, 0, ⟨inner.args, Fn.free.b0 place_free, inner.mem⟩,
    Fclose.frame 21 Fclose.Hook.getln.pc :: s⟩
  let endTh : Thread KernelData := Fclose.block 21 Fn.fclose.b21 o.values inner.mem s
  have walk4 : StepsN image 4 startTh endTh := StepsN.succ step0 walk3
  have all4 : StepsAll FreeNullStep walk4 :=
    StepsAll.succ (step := step0) (rest := walk3) ⟨.inl ⟨rfl, rfl⟩, freeB0Loc⟩
      (all3.mono (fun _ h => h.toFreeNull))
  have sub4 : ∀ j < 4, ∀ t, StepsN image j startTh t → ¬ (4 = 4 ∧ j = 0) → LibcFreeNullStep t := by
    intro j hj t hjt hne
    cases j with
    | zero => exact (hne ⟨rfl, rfl⟩).elim
    | succ j' =>
      cases hjt with
      | succ s' r' =>
        rw [step0] at s'; cases s'
        exact all3 j' (Nat.lt_of_succ_lt_succ hj) t r'
  have pcStart : Thread.pc image startTh = some 0x406127 := rfl
  have ripStart : x.machine.RIP = 0x406127 := ripOfPc ag run pcStart
  have liveSp4 : (4, 4) ∈ entryMap (Fn.free.live 0) := by decide +kernel
  have spEqStart : reg x.machine .rsp = inner.rsp := by
    have val := ((Composition.CallLegs.runningAt ag run).2.at_knows 4 4 liveSp4).2
    exact (congrArg (Value.get 64) val).symm
  have wordStart : Composition.Word (atPrefix l start) (reg (atPrefix l start) .rsp) 8 Fclose.Hook.getln.pc.toNat := by
    rw [state, spEqStart]
    have rd : Readable x.machine.external inner.rsp 8 := memEq ▸ ret.1
    have val : memLoad x.machine.external inner.rsp 64 = Fclose.Hook.getln.pc := by
      rw [← memEq]; exact guard
    exact Llama2c.Main.BuildTokenizerSampler.wordOfLoad rd (by decide) top val
  have orig : FreeEntryAt l Fclose.Hook.getln.pc start start :=
    ⟨⟨⟨start, ex, rfl⟩, state ▸ run.current, state ▸ run.user, state ▸ ripStart⟩, rfl, wordStart⟩
  have noA0 : NoAlloc l start start := by
    intro q h1 h2
    have eq : q = start := h2.eq_of_length_le h1.length_le
    rw [eq, state, ripStart]
    exact ⟨by decide, by decide⟩
  have pcEnd : Thread.pc image endTh = some Fclose.Hook.getln.pc := rfl
  have held : FreeNullPos l start endTh start x :=
    ⟨List.prefix_refl _, ex, state, phys, kern, FreeLog.start orig, noA0,
      startTh, 4, endTh, walk4, Nat.le_refl _, all4, sub4, fun _ => orig,
      .refl _, thread_withStore_self_steps endTh, ⟨ag, run⟩, only⟩
  have w := Walk.ofSteps walk4 (fun pre short => (all4 _ short _ pre).2)
  refine (freeNullSpan start orig pcEnd).indexedThen ?_ _ ⟨_, _, held, ag, run, only, w, pcEnd⟩ (Nat.le_refl _)
  intro now y th pos agY runY onlyY pcY
  obtain ⟨hpre, exY, stateY, physY, kernY, flogY, noAY, u, rem, v, walk, _, all, _, _, timesEnd, hv, active, _⟩ := pos
  have same := runningUnique runY active.running; subst same
  cases walk with
  | @succ _ _ _ _ step rest =>
    exact ((freeNullPCNe (StepsAll.head (step := step) (rest := rest) all)).1 pcY).elim
  | zero =>
    have extY : y.machine.external = th.cursor.store := active.relation.store.symm
    have hth : th = Fclose.block 21 Fn.fclose.b21 o.values y.machine.external s := by
      rw [hv, ← extY]; rfl
    rw [hth] at runY
    have timesY : TimersExpired inner.mem y.machine.external := extY ▸ timesEnd
    have ripY : y.machine.RIP = Fclose.Hook.getln.pc := ripOfPc agY runY pcEnd
    have atPcY : AtPC l (atPrefix l now) Fclose.Hook.getln.pc :=
      ⟨⟨now, exY, rfl⟩, stateY ▸ runY.current, stateY ▸ runY.user, stateY ▸ ripY⟩
    have liveB21 : (4, 4) ∈ entryMap (Fn.fclose.live 21) := by decide +kernel
    have spY : reg y.machine .rsp = Llama2c.word o.values 4 := by
      have val := ((Composition.CallLegs.runningAt agY runY).2.at_knows 4 4 liveB21).2
      exact (congrArg (Value.get 64) val).symm
    have popSp : reg (atPrefix l now) .rsp = reg (atPrefix l start) .rsp + 8 := by
      rw [stateY, spY, retO.2.1, state, spEqStart]
    have savedEq : memLoad (atPrefix l start).external (reg (atPrefix l start) .rsp) 64 = Fclose.Hook.getln.pc :=
      Llama2c.Main.Cleanup.Epilogue.loadSaved orig.word_
    have popY : Llama2c.Main.BuildTokenizerSampler.poppedAt l start now := ⟨popSp, (stateY ▸ ripY).trans savedEq.symm⟩
    have wrY : WalkReceipts l now start now := flogY.seal orig atPcY popY exY
    have ltLen : start.length < now.length := by
      have le := hpre.length_le
      apply Classical.byContradiction
      intro hge
      have eq : now = start := hpre.eq_of_length_le (Nat.le_of_not_lt hge) |>.symm
      rw [eq, state] at stateY
      have bad : (0x406127 : BitVec 64) = Fclose.Hook.getln.pc := by
        have := congrArg (fun k : KernelState => k.RIP) stateY
        rw [ripStart, ripY] at this
        exact this
      exact absurd bad (by decide)
    have retCall : ReturnedCall l start now none := flogY.first_.close ltLen exY atPcY popY
    have invStart : HeapInv (heapEnv l) inner.mem J := by rw [memEq, ← state]; exact heap.inv
    have invY : HeapInv (heapEnv l) (atPrefix l now).external J := by
      rw [stateY]
      exact heapInv_timers invStart timesY
    have relY : Released l start now J J := ⟨retCall, popY.2, invY, rfl, rfl⟩
    have heapY : HeapAt l now J := relY.heap heap
    exact next hpre exY stateY agY runY onlyY physY kernY wrY relY heapY noAY timesY retO dfO

/-! ### 4. Stage 4b: `fclose` b21 (`0x4084cd`) → `free(fp)` b0 (`0x406127`) -/

/-- Run Stage 4b (`fclose` b21 → `free(fp)` b0 `0x406127`). -/
theorem dispatchFileWalk {l entry start x b c m w s}
    (r : Fclose.Live c w) (wr : Writable code m (Fclose.childSlot c) 8)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted)
    (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (Fclose.block 21 Fn.fclose.b21 w m s))
    (only : OnlyTask x.machine l.tid)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern : KernelFacts l x.machine)
    (next : ∀ {now y inner u q},
      now = start ++ q → OutsidePrefix l start q → atPrefix l now = y.machine →
      (Ladder.trace P l.initial now).ending = .exhausted →
      Agrees instrs.lifting y → Running y l.tid (u.withStore y.machine.external) →
      OnlyTask y.machine l.tid →
      Calls.AllocatorReplies.PhysicalFacts l y.machine → KernelFacts l y.machine →
      WalkReceipts l now start now → NoAlloc l start now →
      TimersExpired inner.mem y.machine.external →
      Thread.enterFn image "free" inner.args inner.mem (Fclose.frame 22 Fclose.Hook.file.pc :: s) = some u →
      Fclose.HookArgs .file c m w inner → inner.args[22] = w[22] →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (2 + armedCount x.machine.external)) := by
  have hT : (0x406127 : BitVec 64) = 0x40ef09 ∨ (0x406127 : BitVec 64) = 0x406127 ∨ (0x406127 : BitVec 64) = 0x4044db :=
    .inr (.inl rfl)
  obtain ⟨inner, callNil, args⟩ := Fclose.dispatch .file r wr (fun e => nomatch e) []
  let u0 : Thread KernelData := ⟨"free", 0, 0, ⟨inner.args, Fn.free.b0 place_free, inner.mem⟩,
    [Fclose.frame 22 Fclose.Hook.file.pc]⟩
  have ent0 : Thread.enterFn image "free" inner.args inner.mem [Fclose.frame 22 Fclose.Hook.file.pc] = some u0 := by
    rw [Thread.enterFn_of_func lookupFree]; rfl
  change (Fclose.block 21 Fn.fclose.b21 w m []).blockStep image =
    .ofOption (Thread.enterFn image "free" inner.args inner.mem [Fclose.frame 22 Fclose.Hook.file.pc]) at callNil
  rw [ent0] at callNil
  have wk0 : StepsN image 2 (Fclose.block 21 Fn.fclose.b21 w m []) u0 :=
    StepsN.of_blockStep (F := Fn.fclose.ir place_fclose) Fclose.lookup callNil
  have all0 := straightBlk (f := "fclose") (b := 21) (F := Fn.fclose.ir place_fclose) Fclose.lookup callNil
    (by decide) (by decide) (fcloseLoc 21 (by decide) rfl) hT
  have src : Thread.enter image "fclose" 21 w m [] = some (Fclose.block 21 Fn.fclose.b21 w m []) := by
    rw [Thread.enter_of_func Fclose.lookup]; rfl
  have dfEq : inner.args[22] = w[22] :=
    Musl.Stdio.Direction.enterFnDF ent0 (Musl.Stdio.Direction.steps ⟨2, Nat.le_refl _, wk0⟩
      (show Musl.Stdio.Direction.Start w[22] (Fclose.block 21 Fn.fclose.b21 w m []) from
        ⟨"fclose", 21, w, m, [], by decide, trivial, rfl, src⟩).running)
  have walk := wk0.append s
  have all := stepsAll_append all0 s (fun _ hp => straightStep_withStack hp)
  have entS : Thread.enterFn image "free" inner.args inner.mem (Fclose.frame 22 Fclose.Hook.file.pc :: s) =
      some (u0.withStack (u0.stack ++ s)) := by
    rw [Thread.enterFn_stack_eq ent0]
    rw [Thread.enterFn_stack (stack := [Fclose.frame 22 Fclose.Hook.file.pc])
      (Fclose.frame 22 Fclose.Hook.file.pc :: s), ent0]
    rfl
  have pcU : Thread.pc image (u0.withStack (u0.stack ++ s)) = some 0x406127 := rfl
  have res := straightWalk walk all pcU (by decide) ex state ag run only phys kern
    (fun pos agY runY onlyY pcY => by
      obtain ⟨q, rfl, out, stY, physY, kernY, times, thEq, wr_⟩ := pos.atTarget runY pcY
      subst thEq
      have ripY : (atPrefix l (start ++ q)).RIP = 0x406127 := stY ▸ ripOfPc agY runY pcY
      have noA := noAlloc_of_outside out ⟨by rw [ripY]; decide, by rw [ripY]; decide⟩
      exact next rfl out stY out.exhausted agY runY onlyY physY kernY wr_ noA times entS args dfEq)
  exact res

/-! ### 5. Stage 6: `fclose` b22 (`0x4084d5`) → b5 → `build_tokenizer` b21 (`0x4044db`) -/

/-- Run Stage 6 (`fclose` b22 → b5 → RET `build_tokenizer` b21 `0x4044db`). -/
theorem fcloseFinishWalk {l entry start x b c} {mid : Fclose.Out} {v outer}
    (_r : Fclose.Live c v) (retMid : Fflush.Kept c mid.values) (bpMid : Llama2c.word mid.values 5 = Llama2c.word v 5)
    (ef : Fflush.ExitFrame c mid.store) (guardC : c.ret = 0x4044db)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted)
    (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (Fclose.block 22 Fn.fclose.b22 mid.values mid.store (Build.frames 21 0x4044db outer)))
    (only : OnlyTask x.machine l.tid)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern : KernelFacts l x.machine)
    (next : ∀ {now y o q},
      now = start ++ q → OutsidePrefix l start q → atPrefix l now = y.machine →
      (Ladder.trace P l.initial now).ending = .exhausted →
      Agrees instrs.lifting y →
      Running y l.tid (Build.block 21 Fn.build_tokenizer.b21 o.values y.machine.external outer) →
      OnlyTask y.machine l.tid →
      Calls.AllocatorReplies.PhysicalFacts l y.machine → KernelFacts l y.machine →
      WalkReceipts l now start now → NoAlloc l start now →
      TimersExpired mid.store y.machine.external →
      c.Returns o → Llama2c.word o.values 0 = ((Llama2c.word v 5).setWidth 32).setWidth 64 →
      o.values[22] = mid.values[22] → o.values[3].width = 64 →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (6 + armedCount x.machine.external)) := by
  have hT : (0x4044db : BitVec 64) = 0x40ef09 ∨ (0x4044db : BitVec 64) = 0x406127 ∨ (0x4044db : BitVec 64) = 0x4044db :=
    .inr (.inr rfl)
  let st := Build.frames 21 0x4044db outer
  have go22 : ∃ w, (Fclose.block 22 Fn.fclose.b22 mid.values mid.store st).blockStep image =
      .next (Fclose.block 5 Fn.fclose.b5 w mid.store st) ∧
      Fflush.Kept c w ∧ Llama2c.word w 5 = Llama2c.word v 5 ∧ w[22] = mid.values[22] := by
    rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b22_eval]
    exact ⟨_, rfl, ⟨retMid.sp, retMid.r13, retMid.r14, retMid.r15, retMid.ctrl⟩, bpMid, rfl⟩
  obtain ⟨w, step22, k5, bp5, df5⟩ := go22
  have a3 : Value.get 64 w[4] = slot c (3 : Fflush.Slot) := k5.sp
  have a2 : Value.get 64 w[4] + 8 = slot c (2 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have a1 : Value.get 64 w[4] + 16 = slot c (1 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have a0 : Value.get 64 w[4] + 24 = slot c (0 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have retWord : memLoad mid.store (slot c (0 : Fflush.Slot)) 64 = c.ret := by
    simpa [readSaved, Fflush.spills, slot, Call.ret] using ef.saved 0 (by decide)
  have go5 : ∃ o : Fflush.Out,
      (Fclose.block 5 Fn.fclose.b5 w mid.store st).blockStep image =
        .next (Build.block 21 Fn.build_tokenizer.b21 o.values mid.store outer) ∧
      c.Returns o ∧ Llama2c.word o.values 0 = ((Llama2c.word v 5).setWidth 32).setWidth 64 ∧
      o.values[22] = mid.values[22] ∧ o.values[3].width = 64 := by
    rw [Thread.blockStep_enter Fclose.lookup, Fn.fclose.b5_eval, a2, a1, a0]
    simp only [a3, ef.read 3 (by decide), ef.read 2 (by decide), ef.read 1 (by decide), ef.read 0 (by decide),
      retWord, ef.low, and_self, ↓reduceIte, Thread.transfer_returned]
    have acc : Frame.accepts (some ⟨64, 0x4044db⟩) (some ⟨64, c.ret⟩) = true := by
      rw [guardC]; decide
    have btLookup : image.func "build_tokenizer" = some (Fn.build_tokenizer.ir place_build_tokenizer) :=
      Image.ofList_func (code := code) namesNodup (e := ⟨Fn.build_tokenizer.fn, place_build_tokenizer⟩)
        (i := entries.findIdx (fun e => e.fn.name == "build_tokenizer")) rfl
    rw [Thread.ret_call_of_accepts acc, Thread.enter_of_func btLookup]
    refine ⟨_, rfl, ⟨rfl, ?_, ef.saved 3 (by decide), ef.saved 2 (by decide), ef.saved 1 (by decide),
      k5.r13, k5.r14, k5.r15, k5.ctrl⟩, by unfold Llama2c.word at bp5 ⊢; dsimp only; rw [bp5]; rfl, df5, rfl⟩
    change slot c (3 : Fflush.Slot) + 32 = c.rsp + 8; unfold slot; dsimp; bv_omega
  obtain ⟨o, step5, retO, axO, dfO, w3⟩ := go5
  have wk22 : StepsN image 1 _ _ := StepsN.of_blockStep (F := Fn.fclose.ir place_fclose) Fclose.lookup step22
  have wk5 : StepsN image 5 _ _ := StepsN.of_blockStep (F := Fn.fclose.ir place_fclose) Fclose.lookup step5
  have a22 := straightBlk (f := "fclose") (b := 22) (F := Fn.fclose.ir place_fclose) Fclose.lookup step22
    (by decide) (by decide) (fcloseLoc 22 (by decide) rfl) hT
  have a5 := straightBlk (f := "fclose") (b := 5) (F := Fn.fclose.ir place_fclose) Fclose.lookup step5
    (by decide) (by decide) (fcloseLoc 5 (by decide) rfl) hT
  have pcEnd : Thread.pc image (Build.block 21 Fn.build_tokenizer.b21 o.values mid.store outer) = some 0x4044db := rfl
  exact straightWalk (wk22.trans wk5) (a22.trans a5) pcEnd (by decide) ex state ag run only phys kern
    (fun pos agY runY onlyY pcY => by
      obtain ⟨q, rfl, out, stY, physY, kernY, times, thEq, wr_⟩ := pos.atTarget runY pcY
      subst thEq
      have ripY : (atPrefix l (start ++ q)).RIP = 0x4044db := stY ▸ ripOfPc agY runY pcY
      have noA := noAlloc_of_outside out ⟨by rw [ripY]; decide, by rw [ripY]; decide⟩
      exact next rfl out stY out.exhausted agY runY onlyY physY kernY wr_ noA times retO axO dfO w3)

end ProvableZdr.Llama2c.BuildTokenizer.Machine


