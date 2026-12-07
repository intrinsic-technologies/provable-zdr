import ProvableZdr.Llama2c.Musl.Mman.Direction
import ProvableZdr.Llama2c.Basic.Space.Success
import ProvableZdr.Llama2c.Basic.Space.Reply
import ProvableZdr.Llama2c.Musl.Stdio.RegistryBounds
import ProvableZdr.Llama2c.Img.Evals224
import ProvableZdr.Llama2c.Musl.Mman.Wrapper

/-!
# musl's `__mprotect`, through the kernel

musl 1.2.6's `__mprotect(addr, len, prot)` (`src/mman/mprotect.c`) rounds the range out to whole
pages, `mprotect(start, end - start, prot)` with `start = addr & -PAGE_SIZE` and
`end = (addr + len + PAGE_SIZE - 1) & -PAGE_SIZE`, makes the call with its own `syscall`, and
passes the result to `__syscall_ret`. Its lift in `runq` (`0x4083cd`, 13 instructions) is four
blocks: the arguments (block 0), the `syscall` (block 1), the call of `__syscall_ret` (block 2) and
the return (block 3).

**Contract (`mprotectSpec`, `SatisfiesCalls`).** From the musl wrapper entry (`WrapperEntry` with
48 bytes of frame: its own 8, `__syscall_ret`'s return address and frame), an address space whose
pages the call supports, no execute permission asked, and the changed pages apart from the code, the
stack window, FS's word and the `errno` slot: for every reply, the one call made is
`mprotect(start, end - start, prot)` from the entry's kernel data after timer expiries
(`CallReplied`); its result and kernel data are an `mprotect` effect of lean-x86's
(`MprotectOutcome`, R3's `mprotect_every`); `__mprotect` returns the result or -1 with `errno` set,
the kernel data the call's, every 8 bytes apart from the frame and the `errno` slot as there
(`CallsKeptApart`).
-/

namespace ProvableZdr.Llama2c.Musl.Mman

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Basic.Space (SpaceReturn reply_space_ok replyEvery_space mprotect_effect_keep mprotect_every
  mprotect_some)

/-! ## The call -/

/-- The page mask, `-PAGE_SIZE`. -/
abbrev pageMask : BitVec 64 := 0xfffffffffffff000

/-- `mprotect`'s arguments from `__mprotect(addr, len, prot)`'s registers: the range rounded out
to whole pages, the protection RDX's low 32 bits sign-extended. -/
def mprotectArgs (args : Regs) : Mprotect.Arguments where
  address := word args 7 &&& pageMask
  length := ((word args 7 + word args 6 + 0xfff) &&& pageMask) - (word args 7 &&& pageMask)
  protection := ((word args 2).setWidth 32).signExtend 64

/-- The raw arguments of the call `__mprotect(addr, len, prot)` makes (the last three are not read). -/
def MprotectRaw (args : Regs) (raw : RawArguments) : Prop :=
  Mprotect.Arguments.decode raw = mprotectArgs args

/-- **What a returned `mprotect` leaves**, from the kernel data `k` it is made at, with raw
arguments `raw`: the result and kernel data of an `mprotect` effect of lean-x86's, for the
current task's address space and some reply. -/
def MprotectOutcome (k : KernelData) (raw : RawArguments) (value : BitVec 64) (k' : KernelData) :
    Prop :=
  ∃ task sp choice eff, k.currentTask? = some task ∧ k.currentSpace? = some sp ∧
    Mprotect.effect k task.space sp (.decode raw) choice = eff ∧ value = eff.value ∧
    k' = eff.kernel

private theorem MprotectOutcome.noRestart {k raw value k'} (h : MprotectOutcome k raw value k') :
    Errno.restartCode? value = none := by
  obtain ⟨task, sp, choice, _, _, _, rfl, rfl, rfl⟩ := h
  let a := Mprotect.Arguments.decode raw
  change Errno.restartCode? (Mprotect.effect k task.space sp a choice).value = none
  cases hv : Mprotect.validate a with
  | some err =>
    simp only [Mprotect.effect, hv, Effect.returning]
    unfold Mprotect.validate at hv
    split at hv
    · cases hv; decide
    split at hv
    · contradiction
    split at hv
    · cases hv; decide
    split at hv
    · cases hv; decide
    contradiction
  | none =>
    simp only [Mprotect.effect, hv]
    split
    · exact (by decide : Errno.restartCode? 0 = none)
    next hn =>
      cases choice with
      | complete =>
        dsimp only [Effect.returning]
        split <;> first | decide | split <;> decide
      | failed err processed allowed =>
        change Errno.restartCode? err.result = none
        change Mprotect.mayFailWith a err = true at allowed
        have listed : Mprotect.failureErrnos.contains err = true := by
          simpa only [Mprotect.mayFailWith, hv, Option.isSome_none, hn, Bool.false_or] using allowed
        exact not_restart_of (P := fun e => Mprotect.failureErrnos.contains e = true) listed (by decide)

/-- The bytes `__mprotect` and its callee write below RSP: its frame (8), `__syscall_ret`'s return
address (8) and frame (32). -/
def mprotectDepth : Nat := 48

/-- The bytes the changed pages must miss: the Img.code, the stack window from the frame to the return
slot, FS's base word and the `errno` slot. -/
def MprotectKept (args : Regs) (m : KernelData) (x : Nat) : Prop :=
  (∃ b ∈ image.code, b.1.toNat = x) ∨
    ((word args 4 - BitVec.ofNat 64 mprotectDepth).toNat ≤ x ∧ x < (word args 4).toNat + 8) ∨
    ((word args 53).toNat ≤ x ∧ x < (word args 53).toNat + 8) ∨
    ((Musl.errnoSlotOf args m).toNat ≤ x ∧ x < (Musl.errnoSlotOf args m).toNat + 4)

/-- **`__mprotect`'s precondition.** -/
structure MprotectPre (c : Call) (args : Regs) (m : KernelData) : Prop where
  holds : c.Holds args m
  entry : Musl.WrapperEntry image.code args m mprotectDepth
  space : ∃ sp, m.currentSpace? = some sp
  valid : ∀ sp, m.currentSpace? = some sp → Basic.Space.RegionsOk sp
  noExec : (mprotectArgs args).permissions.execute = false
  supported : ∀ sp, m.currentSpace? = some sp → Mprotect.supported sp (mprotectArgs args) = true
  /-- The changed pages miss the Img.code, the stack window, FS's word and the `errno` slot. -/
  outside : ∀ x, MprotectKept args m x →
    Basic.Space.Outside ((mprotectArgs args).address.toNat / BackingStore.pageSize)
      (Range.pageCount (mprotectArgs args).length) x

/-- **`__mprotect`'s contract through the kernel** (module docstring). -/
def mprotectSpec : CallsSpec where
  Ctx := Call
  pre := MprotectPre
  post c o rs := ∃ t s d value k', c.mem.current = some t ∧ rs = [(s, d)] ∧
    (∃ k₀, TimersExpired c.mem k₀ ∧ PhaseChanged k₀ s.external t) ∧
    Musl.CallReplied s d Mprotect.number (MprotectRaw c.args) value k' ∧
    (∃ raw, MprotectRaw c.args raw ∧ MprotectOutcome s.external raw value k') ∧
    c.Returns o ∧ word o.values 0 = (if Musl.ErrorResult value then -1 else value) ∧
    (Musl.ErrorResult value →
      memLoad o.store (Musl.errnoSlotOf c.args c.mem) 32 = (-value).setWidth 32) ∧
    Musl.CallsKeptApart k' o.store t id
      (Musl.wrapperFrame c.args mprotectDepth :: Musl.errnoWrites value (Musl.errnoSlotOf c.args c.mem)) ∧
    (∃ task ph W, k'.task? t = some task ∧
      InRanges W [Musl.wrapperFrame c.args mprotectDepth, (Musl.errnoSlotOf c.args c.mem, 4)] ∧
      StoredThen (k'.setTask t { task with phase := ph }) o.store W)

/-- The mprotect wrapper preserves DF on every return. -/
def mprotectDFSpec : CallsSpec := withDirection mprotectSpec (fun c => c.args[22])

/-! ## The lift -/

set_option maxRecDepth 8192 in
theorem entry___mprotect :
    image.entry "__mprotect" = some ⟨Fn.__mprotect.fn, place___mprotect⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__mprotect.fn, place___mprotect⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__mprotect")) rfl

theorem func___mprotect : image.func "__mprotect" = some (Fn.__mprotect.ir place___mprotect) :=
  Image.func_of_entry entry___mprotect

noncomputable abbrev atBlock (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__mprotect", b, 0, ⟨v, body place___mprotect, m⟩, s⟩

/-- Block 0: the page-rounded range, the protection and the call number. -/
theorem b0_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (atBlock 0 Fn.__mprotect.b0 v m s).blockStep image =
        .next (atBlock 1 Fn.__mprotect.b1 v' m s) ∧
      word v' 0 = 10 ∧ word v' 7 = (mprotectArgs v).address ∧
      word v' 6 = (mprotectArgs v).length ∧ word v' 2 = (mprotectArgs v).protection ∧
      word v' 4 = word v 4 - 8 ∧ CalleeSavedKept v v' ∧
      v'[3] = v[3] ∧ v'[5] = v[5] ∧ v'[12] = v[12] ∧ v'[13] = v[13] ∧ v'[14] = v[14] ∧
      v'[15] = v[15] ∧ v'[39] = v[39] ∧ v'[53] = v[53] := by
  rw [Thread.blockStep_enter func___mprotect, Fn.__mprotect.b0_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mprotect,
      Fn.__mprotect.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, CalleeSavedKept.refl _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Block 1: the `syscall`, with block 0's registers. -/
theorem b1_kernel (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ raw, (atBlock 1 Fn.__mprotect.b1 v m s).step image =
        .kernel raw m (.block "__mprotect" 1 2 s) ∧
      ∀ i (hi : i < Reg.count), Live (Fn.__mprotect.live 1) i → raw[i] = v[i] := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.step_last (t := atBlock 1 Fn.__mprotect.b1 v m s) func___mprotect
      (by change ¬ 0 + 1 < 1; decide)]
    change Thread.transfer image _ _ _ ((Fn.__mprotect.b1 place___mprotect).eval _ v m) = _
    rw [Fn.__mprotect.b1_eval]
    rfl
  intro i hi _
  change i < 55 at hi
  iterate 55 (cases ‹Nat› <;> first | rfl | skip)
  omega

set_option maxRecDepth 8192 in
theorem site : SysCall image "__mprotect" (Fn.__mprotect.ir place___mprotect) 1 2 :=
  ⟨func___mprotect, ⟨rfl, _, rfl, rfl⟩, 0x4083f5, Image.blockAddr_of_entry entry___mprotect 1,
    Image.blockAddr_of_entry entry___mprotect 2⟩

/-! ## After the call: `__syscall_ret` and the return -/

/-- The return address of the call of `__syscall_ret`: block 3's. -/
abbrev retPc : BitVec 64 := 0x4083ff

/-- The store as `__syscall_ret` enters: the return address pushed at RSP - 16. -/
def replyStore (c : Call) (m : KernelData) : KernelData := memStore m (c.rsp - 16) retPc

/-- What the continuation writes: the return address, `__syscall_ret`'s two words and, for an
error, the `errno` slot. -/
noncomputable def replyRanges (c : Call) (v : Regs) (m : KernelData) : List Range :=
  [(c.rsp - 16, 8), (c.rsp - 16 - 16, 8), (c.rsp - 16 - 32, 8),
    (Musl.errnoSlot (replyStore c m) (word v 53), 4)]

/-- **The machine state at the continuation** (block 2), with registers `v` and kernel data `m`,
as `__syscall_ret` and the return need it. -/
structure ReplyReady (c : Call) (v : Regs) (m : KernelData) : Prop where
  stack : word v 4 = c.rsp - 8
  kept : CalleeSavedKept c.args v
  spillRead : Readable m (c.rsp - 16) 8
  spillWrite : Writable code m (c.rsp - 16) 8
  returnRead : Readable m c.rsp 8
  tag : memLoad m c.rsp 64 = c.ret
  low : c.ret.toNat < Memory.userLimit
  spillApart : Apart m c.rsp 8 (c.rsp - 16) 8
  errorApart : Musl.ErrorResult (word v 0) → ∀ r ∈ (replyRanges c v m).tail, Apart m c.rsp 8 r.1 r.2
  errno : Musl.ErrorResult (word v 0) → ∀ u : Regs, word u 4 = c.rsp - 16 → word u 53 = word v 53 →
    Musl.SyscallRetErrorOk image.code (u, replyStore c m)

private theorem stackOffsets (p : BitVec 64) : p - 8 - 8 = p - 16 ∧ p - 16 + 8 + 8 = p ∧
    p - 16 + 8 + 8 + 8 = p + 8 :=
  ⟨by bv_omega, by bv_omega, by bv_omega⟩

/-- **The continuation** returns through `__syscall_ret`: the result or -1 with `errno` set. -/
theorem reply (c : Call) (v : Regs) (m : KernelData) (h : ReplyReady c v m) :
    ∃ o, ExecWithin image 19 (atBlock 2 Fn.__mprotect.b2 v m []) o ∧ c.Returns o ∧
      word o.values 0 = (if Musl.ErrorResult (word v 0) then -1 else word v 0) ∧
      KeptBytes m o.store (replyRanges c v m) ∧
      (Musl.ErrorResult (word v 0) → memLoad o.store (Musl.errnoSlot (replyStore c m) (word v 53)) 32 =
        (-(word v 0)).setWidth 32) ∧ (¬Musl.ErrorResult (word v 0) → o.store = replyStore c m) := by
  have call_ : ∃ u, (atBlock 2 Fn.__mprotect.b2 v m []).blockStep image = .ofOption
      (Thread.enterFn image "__syscall_ret" u (replyStore c m)
        [.call "__mprotect" 3 (some ⟨64, retPc⟩)]) ∧
      word u 7 = word v 0 ∧ word u 4 = c.rsp - 16 ∧ word u 53 = word v 53 ∧ CalleeSavedKept v u := by
    have sp : Value.get 64 v[4] - 8 = c.rsp - 16 := by
      change word v 4 - 8 = _; rw [h.stack, (stackOffsets _).1]
    rw [Thread.blockStep_enter func___mprotect, Fn.__mprotect.b2_eval]
    dsimp only
    rw [sp, image_code]
    erw [ite_eq_left h.spillWrite]
    exact ⟨_, rfl, rfl, rfl, rfl, CalleeSavedKept.refl _⟩
  obtain ⟨u, call_, arg, sp, fs, keep⟩ := call_
  let inner : Call := ⟨u, replyStore c m⟩
  have written : KeptBytes m (replyStore c m) [(c.rsp - 16, 8)] := KeptBytes.store m _ retPc
  have pcIn : inner.ret = retPc := by
    change memLoad (replyStore c m) (word u 4) 64 = retPc
    rw [sp]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ h.spillWrite
  have pre : (Musl.syscallRetSpec image.code).pre (u, replyStore c m) u (replyStore c m) := by
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · change Readable (replyStore c m) (word u 4) 8; rw [sp]; exact written.readable h.spillRead
    · change inner.ret.toNat < _; rw [pcIn]; decide
    · intro err
      apply h.errno _ u sp fs
      rwa [← arg]
  obtain ⟨o, post, resume⟩ := StepsLe.call Stdio.syscallRet_within func___mprotect call_ pre
  obtain ⟨ret, value, frame, err, ok⟩ := Stdio.syscallRet_post inner post
  have accept : Frame.accepts (some ⟨64, retPc⟩) o.tag = true := by rw [ret.1, pcIn]; rfl
  have ent : Thread.enter image "__mprotect" 3 o.values o.store [] =
      some (atBlock 3 Fn.__mprotect.b3 o.values o.store []) := by
    simp [Thread.enter_of_func func___mprotect, Fn.__mprotect.ir]
  have steps := resume _ accept ent
  have ranges : [(c.rsp - 16, 8)] ++ Stdio.errnoWrites inner = replyRanges c v m := by
    change _ ++ [(word u 4 - 16, 8), (word u 4 - 32, 8),
      (Musl.errnoSlot (replyStore c m) (word u 53), 4)] = _
    rw [sp, fs]; rfl
  have footprint := written.trans frame
  rw [ranges] at footprint
  have rd := footprint.readable h.returnRead
  have tag : memLoad o.store c.rsp 64 = c.ret := by
    by_cases bad : Musl.ErrorResult (word v 0)
    · refine (footprint.load h.returnRead.1 ?_).trans h.tag
      intro r member
      change r ∈ (c.rsp - 16, 8) :: (replyRanges c v m).tail at member
      rcases List.mem_cons.mp member with rfl | tail
      · exact h.spillApart
      · exact h.errorApart bad r tail
    · have good : ¬Musl.ErrorResult (word u 7) := by rwa [arg]
      rw [ok good]
      exact (written.load h.returnRead.1 (by simpa using h.spillApart)).trans h.tag
  have os : Value.get 64 o.values[4] = c.rsp - 16 + 8 := by
    change word o.values 4 = _; rw [ret.2.1]; change word u 4 + 8 = _; rw [sp]
  have end_ : ∃ z, (atBlock 3 Fn.__mprotect.b3 o.values o.store []).blockStep image = .done z ∧
      c.Returns z ∧ word z.values 0 = word o.values 0 ∧ z.store = o.store := by
    rw [Thread.blockStep_enter func___mprotect, Fn.__mprotect.b3_eval, os, (stackOffsets _).2.1, tag]
    simp only [rd, h.low, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    refine ⟨_, rfl, ⟨rfl, ?_, h.kept.trans (keep.trans ret.2.2)⟩, rfl, rfl⟩
    show c.rsp - 16 + 8 + 16 = c.rsp + 8
    bv_omega
  obtain ⟨z, end_, returns, result, mem⟩ := end_
  refine ⟨z, ?_, returns, ?_, mem ▸ footprint, ?_, ?_⟩
  · apply (steps.exec (ExecWithin.doneAt func___mprotect end_
      (by decide : (Fn.__mprotect.counts 3).length ≤ 2))).mono
    change 2 + (14 + 1) + 2 ≤ 19
    decide
  · rw [result, value]; change (if Musl.ErrorResult (word u 7) then -1 else word u 7) = _; rw [arg]
  · intro bad; rw [mem, ← fs, ← arg] at *
    exact err bad
  · intro good; rw [mem]; apply ok; rwa [arg]

/-! ## The entry's facts after the call -/

section Entry

variable {v : Regs} {m : KernelData}

theorem off48 (w : Musl.WrapperEntry image.code v m mprotectDepth) {i : Nat} (hi : i ≤ 48) :
    (word v 4 - BitVec.ofNat 64 i).toNat = (word v 4 - 48).toNat + (48 - i) := by
  let p := word v 4
  have lo : (p - 48).toNat + 48 ≤ 2 ^ 47 := w.frame.1.1
  have eq : (48 : BitVec 64) = BitVec.ofNat 64 i + BitVec.ofNat 64 (48 - i) := by
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le hi]; rfl
  change (p - _).toNat = (p - 48).toNat + (48 - i)
  rw [show p - BitVec.ofNat 64 i = (p - 48) + BitVec.ofNat 64 (48 - i) from by
    rw [eq, ← BitVec.sub_sub, BitVec.sub_add_cancel]]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem top48 (w : Musl.WrapperEntry image.code v m mprotectDepth) :
    (word v 4).toNat = (word v 4 - 48).toNat + 48 := by
  have z := off48 w (i := 0) (by decide)
  rwa [show word v 4 - BitVec.ofNat 64 0 = word v 4 from BitVec.sub_zero _] at z

variable {S : Nat → Prop}

theorem coverWin (w : Musl.WrapperEntry image.code v m mprotectDepth)
    (cover : ∀ x, MprotectKept v m x → S x) {i n : Nat} (hi : i ≤ 48) (hn : n ≤ i + 8) :
    Covers S (word v 4 - BitVec.ofNat 64 i) n := by
  intro j hj
  apply cover
  have a := off48 w hi
  have t := top48 w
  have b : word v 4 - BitVec.ofNat 64 mprotectDepth = word v 4 - 48 := rfl
  refine .inr (.inl ⟨?_, ?_⟩)
  · rw [b]; omega
  · omega

theorem coverFs (cover : ∀ x, MprotectKept v m x → S x) : Covers S (word v 53) 8 :=
  fun _ hj => cover _ (.inr (.inr (.inl ⟨by omega, by omega⟩)))

theorem coverSlot (cover : ∀ x, MprotectKept v m x → S x) :
    Covers S (Musl.errnoSlotOf v m) 4 :=
  fun _ hj => cover _ (.inr (.inr (.inr ⟨by omega, by omega⟩)))

theorem coverText (w : Musl.WrapperEntry image.code v m mprotectDepth)
    (cover : ∀ x, MprotectKept v m x → S x) :
    ∀ x ∈ image.code, x.1.toNat + 1 ≤ Memory.userLimit ∧ Covers S x.1 1 :=
  fun x hx => ⟨w.codeLow x hx, fun j hj => cover _ (.inl ⟨x, hx, by omega⟩)⟩

theorem win48 (w : Musl.WrapperEntry image.code v m mprotectDepth) {i : Nat} (li : 8 ≤ i)
    (hi : i ≤ 48) :
    Writable image.code m (word v 4 - BitVec.ofNat 64 i) 8 ∧
      Readable m (word v 4 - BitVec.ofNat 64 i) 8 := by
  have off := off48 w hi
  exact ⟨w.frame.1.sub (by change (word v 4 - 48).toNat ≤ _; omega)
      (by change _ ≤ (word v 4 - 48).toNat + 48; omega),
    w.frame.2.sub (by change (word v 4 - 48).toNat ≤ _; omega)
      (by change _ ≤ (word v 4 - 48).toNat + 48; omega)⟩

theorem stackApart48 (w : Musl.WrapperEntry image.code v m mprotectDepth) {i j : Nat}
    (hi : i ≤ 48) (hj : j ≤ 48) (sep : i + 8 ≤ j ∨ j + 8 ≤ i) :
    Apart m (word v 4 - BitVec.ofNat 64 i) 8 (word v 4 - BitVec.ofNat 64 j) 8 := by
  have a := off48 w hi
  have b := off48 w hj
  have t := top48 w
  have low : (word v 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
  apply w.stack.apart (by omega) (by omega)
  · intro x hx; change (word v 4 - 48).toNat ≤ _ ∧ _ < (word v 4 - 48).toNat + 48 + 8
    constructor <;> omega
  · intro x hx; change (word v 4 - 48).toNat ≤ _ ∧ _ < (word v 4 - 48).toNat + 48 + 8
    constructor <;> omega
  · omega

theorem fullApart48 (w : Musl.WrapperEntry image.code v m mprotectDepth) {p : BitVec 64} {n : Nat}
    (h : Apart m p n (word v 4 - 48) 56) {i : Nat} (hi : i ≤ 48) :
    Apart m p n (word v 4 - BitVec.ofNat 64 i) 8 := by
  have a := off48 w hi
  have t := top48 w
  have low : (word v 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
  exact h.sub (by omega) (by omega) (by omega)

/-- **`__syscall_ret`'s error path, after the call**: at kernel data `k` that maps the entry's
stack window, FS's word, the `errno` slot and the Img.code as `m` does, its FS word locating the same
slot, `__syscall_ret` entered 16 bytes below the entry's RSP has what it needs. -/
theorem errorOk (w : Musl.WrapperEntry image.code v m mprotectDepth)
    (cover : ∀ x, MprotectKept v m x → S x) {k : KernelData} (hmap : MapsOn m k S)
    {a : Regs} (sp : word a 4 = word v 4 - 16) (fs : word a 53 = word v 53)
    (slot : Musl.errnoSlot k (word v 53) = Musl.errnoSlotOf v m) :
    Musl.SyscallRetErrorOk image.code (a, k) := by
  have text := coverText w cover
  have t := top48 w
  have W {i} (li : 8 ≤ i) (hi : i ≤ 48) := hmap.writable text (coverWin w cover hi (by omega))
    (win48 w li hi).1
  have R {i} (li : 8 ≤ i) (hi : i ≤ 48) := hmap.readable (coverWin w cover hi (by omega))
    (win48 w li hi).2
  have lowAt {i} (hi : i ≤ 48) : (word v 4 - BitVec.ofNat 64 i).toNat + 8 ≤ Memory.userLimit := by
    have := off48 w hi
    have low : (word v 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
    omega
  have Sapart {i j} (hi : i ≤ 48) (hj : j ≤ 48) (sep : i + 8 ≤ j ∨ j + 8 ≤ i) :=
    hmap.apart (lowAt hi) (lowAt hj) (coverWin w cover hi (by omega)) (coverWin w cover hj (by omega))
      (stackApart48 w hi hj sep)
  have fa := w.fsApart
  change Apart m (word v 53) 8 (word v 4 - 48) 56 at fa
  have F {i} (hi : i ≤ 48) := hmap.apart w.fs.1 (lowAt hi) (coverFs cover)
    (coverWin w cover hi (by omega)) (fullApart48 w fa hi)
  have ea := w.errnoApart
  change Apart m (Musl.errnoSlotOf v m) 4 (word v 4 - 48) 56 at ea
  have E {i} (hi : i ≤ 48) := hmap.apart w.errno.1 (lowAt hi) (coverSlot cover)
    (coverWin w cover hi (by omega)) (fullApart48 w ea hi)
  have s16 : word v 4 - 16 = word v 4 - BitVec.ofNat 64 16 := rfl
  have s32 : word v 4 - 16 - 16 = word v 4 - BitVec.ofNat 64 32 := by rw [BitVec.sub_sub]; rfl
  have s48 : word v 4 - 16 - 32 = word v 4 - BitVec.ofNat 64 48 := by rw [BitVec.sub_sub]; rfl
  constructor
  · exact w.codeLow
  · change Writable _ _ (word a 4 - 16) 8 ∧ Readable _ (word a 4 - 16) 8
    rw [sp, s32]; exact ⟨W (i := 32) (by decide) (by decide), R (i := 32) (by decide) (by decide)⟩
  · change Writable _ _ (word a 4 - 32) 8 ∧ Readable _ (word a 4 - 32) 8
    rw [sp, s48]; exact ⟨W (i := 48) (by decide) (by decide), R (i := 48) (by decide) (by decide)⟩
  · change Readable k (word a 53) 8
    rw [fs]; exact hmap.readable (coverFs cover) w.fs
  · change Writable _ k (Musl.errnoSlot k (word a 53)) 4
    rw [fs, slot]; exact hmap.writable text (coverSlot cover) w.errno
  · change Musl.ApartAll k [word a 53, word a 4] [(word a 4 - 16, 8)]
    rw [fs, sp, s32, s16]
    intro x hx y hy; obtain rfl := List.mem_singleton.mp hy
    rcases List.mem_cons.mp hx with rfl | h
    · exact F (i := 32) (by decide)
    · obtain rfl := List.mem_singleton.mp h; exact Sapart (i := 16) (j := 32) (by decide) (by decide) (by decide)
  · change Musl.ApartAll k [word a 53, word a 4 - 16, word a 4] [(word a 4 - 32, 8)]
    rw [fs, sp, s32, s48, s16]
    intro x hx y hy; obtain rfl := List.mem_singleton.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact F (i := 48) (by decide)
    · exact Sapart (i := 32) (j := 48) (by decide) (by decide) (by decide)
    · exact Sapart (i := 16) (j := 48) (by decide) (by decide) (by decide)
  · change Musl.ApartAll k [word a 4] [(Musl.errnoSlot k (word a 53), 4)]
    rw [fs, slot, sp, s16]
    intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy
    exact (E (i := 16) (by decide)).symm

end Entry

/-! ## The call's effect on the address space -/

section Effect

open LinuxUserProofs.Memory.Regions

theorem modify_space_some {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    (found : k.space? id = some sp) (f : AddressSpace → AddressSpace) :
    (k.modifySpace id f).space? id = some (f sp) := by
  change (k.spaces.modify id f)[id]? = _
  rw [Std.TreeMap.getElem?_modify_self, show k.spaces[id]? = some sp from found]; rfl

private theorem available_le (s : AddressSpace) (a : Mprotect.Arguments) :
    Mprotect.availablePages s a ≤ Range.pageCount a.length := by
  unfold Mprotect.availablePages mappedPrefix
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  apply List.foldlRecOn (motive := fun n => n ≤ Range.pageCount a.length)
  · omega
  · intro n ih e _
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      omega
    · exact ih

variable {k : KernelData} {t : Task} {sp : AddressSpace}
  (cur : k.currentTask? = some t) (found : k.space? t.space = some sp) (valid : Basic.Space.RegionsOk sp)
include cur found valid

/-- **An `mprotect` effect keeps the mappings outside the requested pages**, and the caller's
address space. -/
theorem mprotect_effect_maps (a : Mprotect.Arguments)
    (reply : RangeChoice (Mprotect.availablePages sp a) (Mprotect.mayFailWith a)) {eff : Syscalls.Effect}
    (takes : Mprotect.effect k t.space sp a reply = eff) :
    MapsOn k eff.kernel (Basic.Space.Outside (a.address.toNat / BackingStore.pageSize)
      (Range.pageCount a.length)) ∧ ∃ sp', eff.kernel.space? t.space = some sp' := by
  let start := a.address.toNat / BackingStore.pageSize
  let n := Range.pageCount a.length
  have update (i : Nat) (bounded : i ≤ n) :
      MapsOn k (Mprotect.protect k t.space a i) (Basic.Space.Outside start n) ∧
        (Mprotect.protect k t.space a i).space? t.space =
          some (sp.protectPages start i a.permissions) := by
    refine ⟨fun x hx => (Basic.Space.mprotect cur found valid a i).mappings x ?_,
      modify_space_some found _⟩
    unfold Basic.Space.Outside at hx ⊢; omega
  unfold Mprotect.effect at takes
  split at takes
  · cases takes; exact ⟨fun _ _ => rfl, sp, found⟩
  split at takes
  · cases takes; exact ⟨fun _ _ => rfl, sp, found⟩
  cases reply with
  | complete =>
    cases takes
    have h := update _ (available_le sp a)
    exact ⟨h.1, _, h.2⟩
  | failed err processed =>
    cases takes
    have h := update processed.val (Nat.le_trans processed.property (available_le sp a))
    simp only [Syscalls.Effect.returning]
    split
    · let mid := Mprotect.protect k t.space a processed.val
      have full := Basic.Space.splitRange (k := mid) (by exact cur) h.2 start n
        (Basic.Space.Regions.protectOrdered sp _ _ _ (valid).2)
      exact ⟨h.1.trans (fun x _ => full.mappings x trivial), _, modify_space_some h.2 _⟩
    · exact ⟨h.1, _, h.2⟩

end Effect

/-- The kernel data a call is made at: the entry's after timer expiries and the task's change of
phase, its address space and backing store the entry's, ready for a call. -/
theorem callFacts {m k₀ y : KernelData} {tid : Tid} (times : TimersExpired m k₀)
    (phase : PhaseChanged k₀ y tid) (cur : m.current = some tid) (ready : Musl.CallsReady m) :
    y.current = some tid ∧ y.currentSpace? = m.currentSpace? ∧ y.backing = m.backing ∧
      Musl.CallsReady y ∧ ∃ task, y.task? tid = some task ∧ y.currentTask? = some task := by
  have bef := TimersExpired.memory times
  have hc : k₀.current = some tid := bef.2.2.1.trans cur
  have aft := PhaseChanged.memory phase hc
  have rk : Musl.CallsReady k₀ := Musl.CallsReady.expiryKeeps.along times ready
  refine ⟨phase.current.trans hc, aft.1.trans bef.1, aft.2.trans bef.2.1, Musl.CallsReady.phase phase rk, ?_⟩
  obtain ⟨task, ph, _, _, _, rfl⟩ := phase
  refine ⟨{ task with phase := ph }, by rw [task?_setTask]; simp, ?_⟩
  simp only [KernelData.currentTask?, setTask_current, hc, Option.bind_some, task?_setTask, ↓reduceIte]

/-- **A returned `mprotect` changes only the caller's address space**, keeping its mappings
outside the requested pages (so the Img.code, when it lies outside them), the backing store and the
armed timers. -/
theorem outcome_spaceReturn {y k' : KernelData} {tid : Tid} {raw : RawArguments} {value : BitVec 64}
    (out : MprotectOutcome y raw value k') (cur : y.current = some tid)
    (valid : ∀ sp, y.currentSpace? = some sp → Basic.Space.RegionsOk sp)
    (code : ∀ b ∈ image.code, Basic.Space.Outside
      ((Mprotect.Arguments.decode raw).address.toNat / BackingStore.pageSize)
      (Range.pageCount (Mprotect.Arguments.decode raw).length) b.1.toNat) :
    SpaceReturn image y k' tid ∧ armedCount k' = armedCount y ∧
      MapsOn y k' (Basic.Space.Outside ((Mprotect.Arguments.decode raw).address.toNat / BackingStore.pageSize)
        (Range.pageCount (Mprotect.Arguments.decode raw).length)) ∧ k'.backing = y.backing ∧
      k'.currentTask? = y.currentTask? := by
  obtain ⟨task, sp, choice, eff, ht, hs, he, rfl, rfl⟩ := out
  have found : y.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?, ht, Option.bind_some] using hs
  obtain ⟨o, -, ct, cu, tk, pr, bk⟩ := mprotect_effect_keep he
  obtain ⟨maps, sp', hsp'⟩ := mprotect_effect_maps ht found (valid sp hs) _ choice he
  have cur' : eff.kernel.currentSpace? = some sp' := by
    simp only [KernelData.currentSpace?, ct, ht, Option.bind_some, hsp']
  refine ⟨⟨cu, tk, pr, ?_⟩, ?_, maps, bk, ct⟩
  · rintro task' htask' ⟨space, hspace, hcode⟩
    have same : task' = task := by
      have h : y.currentTask? = some task' := by
        simp only [KernelData.currentTask?, cur, Option.bind_some, htask']
      rw [ht] at h; exact (Option.some.inj h).symm
    subst same
    rw [found] at hspace; cases hspace
    refine ⟨sp', hsp', fun x hx => ?_⟩
    obtain ⟨low, mp, hmp, hexec, hbyte⟩ := hcode x hx
    have ms : Memory.space eff.kernel = sp' := by simp only [Memory.space, cur', Option.getD_some]
    have my : Memory.space y = sp := by simp only [Memory.space, hs, Option.getD_some]
    have hm := maps x.1.toNat (code x hx)
    rw [ms, my] at hm
    refine ⟨low, mp, hm ▸ hmp, hexec, ?_⟩
    have hl := maps.location (code x hx)
    rw [ms, my] at hl
    have e : Memory.byte sp' eff.kernel.backing x.1.toNat = Memory.byte sp y.backing x.1.toNat := by
      unfold Memory.byte; rw [hl, bk]
    exact e.trans hbyte
  · unfold armedCount armedTimers; rw [o]

theorem kept_of_eqs {v w : Regs} (h3 : w[3] = v[3]) (h5 : w[5] = v[5]) (h12 : w[12] = v[12])
    (h13 : w[13] = v[13]) (h14 : w[14] = v[14]) (h15 : w[15] = v[15]) (h39 : w[39] = v[39])
    (h53 : w[53] = v[53]) : CalleeSavedKept v w :=
  ⟨congrArg (Value.get 64) h3, congrArg (Value.get 64) h5, congrArg (Value.get 64) h12,
    congrArg (Value.get 64) h13, congrArg (Value.get 64) h14, congrArg (Value.get 64) h15,
    savedControls_of_eq (congrArg (Value.get 64) h53)
      (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) h39)⟩

/-- The `errno` slot after the call is the entry's: FS's word is outside the changed pages and
apart from the pushed return address. -/
theorem slot_eq {c : Call} {z : KernelData} {S : Nat → Prop} (pre : MprotectPre c c.args c.mem)
    (cover : ∀ x, MprotectKept c.args c.mem x → S x) (hmap : MapsOn c.mem z S)
    (back : z.backing = c.mem.backing) :
    Musl.errnoSlot (replyStore c z) (word c.args 53) = Musl.errnoSlotOf c.args c.mem := by
  have w := pre.entry
  have t := top48 w
  have low : (word c.args 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
  have fa := w.fsApart
  change Apart c.mem (word c.args 53) 8 (word c.args 4 - 48) 56 at fa
  have a16 := hmap.apart w.fs.1 (by have := off48 w (i := 16) (by decide); omega) (coverFs cover)
    (coverWin w cover (i := 16) (by decide) (by decide)) (fullApart48 w fa (i := 16) (by decide))
  have st : memLoad (replyStore c z) (word c.args 53) 64 = memLoad z (word c.args 53) 64 :=
    (KeptBytes.store z (c.rsp - 16) retPc).load w.fs.1
      (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact a16)
  unfold Musl.errnoSlot Musl.errnoSlotOf Musl.errnoSlot
  rw [st, hmap.load back w.fs.1 (coverFs cover)]
  rfl

/-- **The continuation's needs, after the call**: at the reply's kernel data `z`, which maps the
stack window, FS's word, the `errno` slot and the Img.code as the entry's did, with its backing store,
and registers `v` with RSP and the callee-saved registers as block 0 left them. -/
theorem replyReady_of {c : Call} {z : KernelData} {S : Nat → Prop} (pre : MprotectPre c c.args c.mem)
    (cover : ∀ x, MprotectKept c.args c.mem x → S x) (hmap : MapsOn c.mem z S)
    (back : z.backing = c.mem.backing) {v : Regs} (sp : word v 4 = c.rsp - 8)
    (kept : CalleeSavedKept c.args v) (fs : word v 53 = word c.args 53) : ReplyReady c v z := by
  have w := pre.entry
  have t := top48 w
  have text := coverText w cover
  have low : (word c.args 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
  have lowAt {i} (hi : i ≤ 48) : (word c.args 4 - BitVec.ofNat 64 i).toNat + 8 ≤ Memory.userLimit := by
    have := off48 w hi; omega
  have s16 : c.rsp - 16 = word c.args 4 - BitVec.ofNat 64 16 := rfl
  have s0 : c.rsp = word c.args 4 - BitVec.ofNat 64 0 := (BitVec.sub_zero _).symm
  have slot := slot_eq pre cover hmap back
  have win16 := win48 w (i := 16) (by decide) (by decide)
  have retCov : Covers S c.rsp 8 := by
    rw [s0]; exact coverWin w cover (i := 0) (by decide) (by decide)
  have fa := w.fsApart
  change Apart c.mem (word c.args 53) 8 (word c.args 4 - 48) 56 at fa
  have ea := w.errnoApart
  change Apart c.mem (Musl.errnoSlotOf c.args c.mem) 4 (word c.args 4 - 48) 56 at ea
  refine ⟨sp, kept, ?_, ?_, hmap.readable retCov w.ret, ?_, w.retLow, ?_, ?_, ?_⟩
  · rw [s16]; exact hmap.readable (coverWin w cover (by decide) (by decide)) win16.2
  · rw [s16]; exact hmap.writable text (coverWin w cover (by decide) (by decide)) win16.1
  · exact (hmap.load back w.ret.1 retCov)
  · rw [s16, s0]
    exact hmap.apart (lowAt (by decide)) (lowAt (by decide))
      (coverWin w cover (by decide) (by decide)) (coverWin w cover (by decide) (by decide))
      (stackApart48 w (i := 0) (j := 16) (by decide) (by decide) (by decide))
  · intro _ r hr
    simp only [replyRanges, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [fs, slot] at hr
    rcases hr with rfl | rfl | rfl
    · have e : c.rsp - 16 - 16 = word c.args 4 - BitVec.ofNat 64 32 := by rw [BitVec.sub_sub]; rfl
      rw [e, s0]
      exact hmap.apart (lowAt (by decide)) (lowAt (by decide))
        (coverWin w cover (i := 0) (n := 8) (by decide) (by decide))
        (coverWin w cover (i := 32) (n := 8) (by decide) (by decide))
        (stackApart48 w (i := 0) (j := 32) (by decide) (by decide) (by decide))
    · have e : c.rsp - 16 - 32 = word c.args 4 - BitVec.ofNat 64 48 := by rw [BitVec.sub_sub]; rfl
      rw [e, s0]
      exact hmap.apart (lowAt (by decide)) (lowAt (by decide))
        (coverWin w cover (i := 0) (n := 8) (by decide) (by decide))
        (coverWin w cover (i := 48) (n := 8) (by decide) (by decide))
        (stackApart48 w (i := 0) (j := 48) (by decide) (by decide) (by decide))
    · rw [s0]
      exact (hmap.apart w.errno.1 (lowAt (by decide)) (coverSlot cover)
        (coverWin w cover (by decide) (by decide)) (fullApart48 w ea (i := 0) (by decide))).symm
  · intro _ u usp ufs
    have hmap' : MapsOn c.mem (replyStore c z) S :=
      hmap.trans (MapsOn.of_space (KeptBytes.store z (c.rsp - 16) retPc).space)
    have slot' : Musl.errnoSlot (replyStore c z) (word c.args 53) = Musl.errnoSlotOf c.args c.mem := slot
    exact errorOk w cover hmap' usp (ufs.trans fs) slot'

/-! ## The contract -/

/-- The postcondition reads the output store only through loads and `CallsKeptApart`, which an
expiry keeps. -/
theorem post_kept {c : Call} {rs : List (KernelState × Decision)}
    (out : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => mprotectSpec.post c {out with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd
    ⟨t, s, d, value, k', cur, hrs, before, call, outc, ret, rax, errno, after, task, ph, W, found,
      inW, stored⟩
  exact ⟨t, s, d, value, k', cur, hrs, before, call, outc, ret, rax,
    fun h => (memLoad_expiredKernel ..).trans (errno h),
    Musl.CallsKeptApart.expiredKernel after file opened state deadline time hf ht hd,
    task, ph, W, found, inW, stored.expiredKernel time hf ht hd⟩

/-- **Every reply to the pending `mprotect`**: some reply goes on, and every accepted reply runs the
continuation to `__mprotect`'s return, where the contract's postcondition holds. -/
theorem pending_df {flagAt : Call → Value} {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α} {c : Call} {s : List (Frame KernelData)}
    (pre : MprotectPre c c.args c.mem) (cur : c.mem.current = some tid) {v raw : Regs}
    (h0 : word v 0 = 10) (h7 : word v 7 = (mprotectArgs c.args).address)
    (h6 : word v 6 = (mprotectArgs c.args).length) (h2 : word v 2 = (mprotectArgs c.args).protection)
    (h4 : word v 4 = c.rsp - 8)
    (e3 : v[3] = c.args[3]) (e5 : v[5] = c.args[5]) (e12 : v[12] = c.args[12])
    (e13 : v[13] = c.args[13]) (e14 : v[14] = c.args[14]) (e15 : v[15] = c.args[15])
    (e39 : v[39] = c.args[39]) (e53 : v[53] = c.args[53])
    (flag : v[22] = flagAt c)
    (hraw : ∀ i (hi : i < Reg.count), Live (Fn.__mprotect.live 1) i → raw[i] = v[i])
    {y : VM.State image} {regs : Regs} {k₀ : KernelData}
    (atCall : CallAt L tid raw (Fn.__mprotect.ir place___mprotect) "__mprotect" 1 2 s
      (TimersExpired c.mem) y regs k₀) :
    ReplyEvery K tid y ∧ ∀ answers z u, (linuxUserVM image K).step y (.reply answers) = .next z [] →
      Running z tid u → CallsSegment L tid obs (CallsEnd image (withDirection mprotectSpec flagAt) c s tid obs acc) 19
        (acc ++ obs y.machine (.reply answers)) u := by
  have same (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__mprotect.live 1) i) : regs[i] = v[i] :=
    (atCall.live i hi h).trans (hraw i hi h)
  have num : callNumber regs = Mprotect.number := by
    rw [atCall.number]
    change raw[0].get 64 &&& 0xffffffff = 10
    rw [hraw 0 (by decide) (by decide)]
    change word v 0 &&& 0xffffffff = 10
    rw [h0]; rfl
  have rawOk : MprotectRaw c.args (callArguments regs) := by
    change (⟨regs[7].get 64, regs[6].get 64, regs[2].get 64⟩ : Mprotect.Arguments) = mprotectArgs c.args
    rw [same 7 (by decide) (by decide), same 6 (by decide) (by decide),
      same 2 (by decide) (by decide)]
    change (⟨word v 7, word v 6, word v 2⟩ : Mprotect.Arguments) = _
    rw [h7, h6, h2]
  obtain ⟨ycur, yspace, yback, yready, task, -, ycurTask⟩ :=
    callFacts atCall.ready atCall.phase cur pre.entry.ready
  obtain ⟨sp, hsp⟩ := pre.space
  have ys : y.machine.external.currentSpace? = some sp := yspace.trans hsp
  have hx : (Mprotect.Arguments.decode (callArguments regs)).permissions.execute = false := by
    rw [rawOk]; exact pre.noExec
  have hsup : Mprotect.supported sp (.decode (callArguments regs)) = true := by
    rw [rawOk]; exact pre.supported sp hsp
  have yvalid : ∀ sp', y.machine.external.currentSpace? = some sp' → Basic.Space.RegionsOk sp' :=
    fun sp' h => pre.valid sp' (yspace.symm.trans h)
  have cover : ∀ x, MprotectKept c.args c.mem x → Basic.Space.Outside
      ((Mprotect.Arguments.decode (callArguments regs)).address.toNat / BackingStore.pageSize)
      (Range.pageCount (Mprotect.Arguments.decode (callArguments regs)).length) x := by
    rw [rawOk]; exact pre.outside
  have codeOut : ∀ b ∈ image.code, Basic.Space.Outside
      ((Mprotect.Arguments.decode (callArguments regs)).address.toNat / BackingStore.pageSize)
      (Range.pageCount (Mprotect.Arguments.decode (callArguments regs)).length) b.1.toNat :=
    fun b hb => cover _ (.inl ⟨b, hb, rfl⟩)
  let R := fun value k' => MprotectOutcome y.machine.external (callArguments regs) value k'
  have hexec : ∀ answers, (∃ err, Syscalls.execute y.machine.external Mprotect.number
      (callArguments regs) answers profileCpu = .error (.input err)) ∨ ∃ value k', R value k' ∧
      Syscalls.execute y.machine.external Mprotect.number (callArguments regs) answers profileCpu =
        .ok ⟨.returns value, k', []⟩ := by
    intro answers
    rcases mprotect_every y.machine.external task sp (callArguments regs) answers profileCpu
      ycurTask ys yready.kvm hx hsup with err | ⟨choice, eff, he, hok⟩
    · exact .inl err
    · exact .inr ⟨eff.value, eff.kernel, ⟨task, sp, choice, eff, ycurTask, ys, he, rfl, rfl⟩, hok⟩
  have facts (value : BitVec 64) (k' : KernelData) (hR : R value k') :=
    outcome_spaceReturn hR ycur yvalid codeOut
  have hb : (Fn.__mprotect.ir place___mprotect).blocks 2 = some (Fn.__mprotect.b2 place___mprotect) :=
    rfl
  have haddr : image.blockAddr "__mprotect" 2 = some 0x4083f7 :=
    Image.blockAddr_of_entry entry___mprotect 2
  have hhandler := yready.noHandler tid 0x4083f7
  refine ⟨replyEvery_space atCall.agrees atCall.pending atCall.alone R yready.quiet num hexec
    (fun value k' hR => (facts value k' hR).1) (fun _ _ hR => hR.noRestart)
    (fun value k' hR => Nat.le_of_eq (facts value k' hR).2.1)
    ?_ func___mprotect hb haddr hhandler, ?_⟩
  · obtain ⟨eff, he, hok⟩ := mprotect_some y.machine.external task sp (callArguments regs)
      profileCpu ycurTask ys yready.kvm hx hsup
    exact ⟨[.value 0], eff.value, eff.kernel, ⟨task, sp, .complete, eff, ycurTask, ys, he, rfl, rfl⟩,
      hok⟩
  intro answers z u step running
  rcases hexec answers with ⟨err, hrej⟩ | ⟨value, k', hR, hok⟩
  · rw [atCall.pending.reply_input yready.quiet (by rw [num]; exact hrej)] at step
    cases step
  obtain ⟨scope, z', regsRet, returned⟩ := reply_space_ok atCall.agrees atCall.pending yready.quiet
    num hok hR.noRestart (facts value k' hR).1 func___mprotect hb haddr hhandler
  rw [returned.step] at step
  cases step
  rw [← returned.running.thread_eq running]
  have sc (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__mprotect.live 1) i) (n0 : i ≠ 0)
      (n1 : i ≠ 1) (n11 : i ≠ 11) : scope[i] = v[i] :=
    (regsRet.2 i hi n0 n1 n11).trans (same i hi h)
  have s4 : word scope 4 = c.rsp - 8 :=
    (congrArg (Value.get 64) (sc 4 (by decide) (by decide) (by decide) (by decide) (by decide))).trans h4
  have s53 : word scope 53 = word c.args 53 :=
    congrArg (Value.get 64) ((sc 53 (by decide) (by decide) (by decide) (by decide) (by decide)).trans e53)
  have skept : CalleeSavedKept c.args scope := kept_of_eqs
    ((sc 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans e3)
    ((sc 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans e5)
    ((sc 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans e12)
    ((sc 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans e13)
    ((sc 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans e14)
    ((sc 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans e15)
    ((sc 39 (by decide) (by decide) (by decide) (by decide) (by decide)).trans e39)
    ((sc 53 (by decide) (by decide) (by decide) (by decide) (by decide)).trans e53)
  have s0 : word scope 0 = value := congrArg (Value.get 64) regsRet.1
  obtain ⟨sret, -, maps, kback, -⟩ := facts value k' hR
  have kcur : k'.current = some tid := sret.current.trans ycur
  obtain ⟨zspace, zback⟩ := PhaseChanged.memory returned.store kcur
  have yms : Memory.space y.machine.external = Memory.space c.mem := by unfold Memory.space; rw [yspace]
  have zk : Memory.space z.machine.external = Memory.space k' := by unfold Memory.space; rw [zspace]
  have hmap := ((MapsOn.of_space yms).trans maps).trans (MapsOn.of_space zk)
  have back : z.machine.external.backing = c.mem.backing := zback.trans (kback.trans yback)
  have ready := replyReady_of pre cover hmap back s4 skept s53
  have slot := slot_eq pre cover hmap back
  obtain ⟨o, path, ret, rax, footprint, errno, good⟩ := reply c scope z.machine.external ready
  have entry : Thread.enter image "__mprotect" 2 scope z.machine.external [] =
      some (atBlock 2 Fn.__mprotect.b2 scope z.machine.external []) := by
    rw [Thread.enter_of_func func___mprotect]; rfl
  have dir := Stdio.Direction.exec path.exec (show Stdio.Direction.Start scope[22] _ from
    ⟨"__mprotect", 2, scope, z.machine.external, [], by decide, trivial, rfl, entry⟩)
  have fromReply := (regsRet.2 22 (by decide) (by decide) (by decide) (by decide)).trans
    (same 22 (by decide) (by decide))
  have outputDF := dir.trans (fromReply.trans flag)
  have obsEq : acc ++ obs y.machine (.reply answers) =
      acc ++ callsObserved obs [(y.machine, .reply answers)] := by simp [callsObserved]
  rw [obsEq]
  refine tail_returned (t := atBlock 2 Fn.__mprotect.b2 scope z.machine.external []) path rfl
    (fun loc => loc "__mprotect" _ 2 _ func___mprotect hb) ?_ (fun out k file opened st deadline time hf ht hd h =>
      ⟨post_kept out k file opened st deadline time hf ht hd h.1, h.2⟩)
  refine ⟨?_, outputDF⟩
  refine ⟨tid, y.machine, .reply answers, value, k', cur, rfl, ⟨k₀, atCall.ready, atCall.phase⟩,
    ⟨callArguments regs, rawOk, ?_, answers, rfl, hok⟩, ⟨callArguments regs, rawOk, hR⟩, ret, ?_, ?_, ?_⟩
  · rw [← num]; exact atCall.pending.madeCall
  · rw [rax, s0]
  · intro bad
    rw [← s0] at bad
    have e := errno bad
    rw [s53, slot, s0] at e
    exact e
  · obtain ⟨task', ph, found, -, -, hz⟩ := returned.store
    obtain ⟨bk, hbk⟩ := footprint.1
    have w := pre.entry
    have t := top48 w
    have frameLow : (word c.args 4 - 48).toNat + 48 ≤ Memory.userLimit := w.frame.1.1
    refine ⟨⟨⟨task', ph, z.machine.external, found, ?_, by rw [hbk]⟩, ?_⟩,
      task', ph, _, found, ?inR, ⟨o.store, by rw [← hz]; exact footprint, .refl _⟩⟩
    · show TimersExpired (k'.setTask tid { task' with phase := ph }) z.machine.external
      rw [← hz]; exact .refl _
    case inR =>
      intro r hr
      simp only [replyRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      have o16 := off48 w (i := 16) (by decide)
      have o32 := off48 w (i := 32) (by decide)
      have o48 := off48 w (i := 48) (by decide)
      have s16 : c.rsp - 16 = word c.args 4 - BitVec.ofNat 64 16 := rfl
      have s32 : c.rsp - 16 - 16 = word c.args 4 - BitVec.ofNat 64 32 := by rw [BitVec.sub_sub]; rfl
      have s48 : c.rsp - 16 - 32 = word c.args 4 - BitVec.ofNat 64 48 := by rw [BitVec.sub_sub]; rfl
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self, by
          simp only [Musl.wrapperFrame, mprotectDepth]; change _ ≤ (c.rsp - 16).toNat ∧ (c.rsp - 16).toNat + 8 ≤ _
          rw [s16, o16]; change (word c.args 4 - 48).toNat ≤ _ ∧ _ ≤ (word c.args 4 - 48).toNat + 48; omega⟩
      · exact ⟨_, List.mem_cons_self, by
          simp only [Musl.wrapperFrame, mprotectDepth]; change _ ≤ (c.rsp - 16 - 16).toNat ∧ (c.rsp - 16 - 16).toNat + 8 ≤ _
          rw [s32, o32]; change (word c.args 4 - 48).toNat ≤ _ ∧ _ ≤ (word c.args 4 - 48).toNat + 48; omega⟩
      · exact ⟨_, List.mem_cons_self, by
          simp only [Musl.wrapperFrame, mprotectDepth]; change _ ≤ (c.rsp - 16 - 32).toNat ∧ (c.rsp - 16 - 32).toNat + 8 ≤ _
          rw [s48, o48]; change (word c.args 4 - 48).toNat ≤ _ ∧ _ ≤ (word c.args 4 - 48).toNat + 48; omega⟩
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        rw [s53, slot]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    intro a alow apart
    have fr : Apart z.machine.external a 8 (word c.args 4 - 48) 48 :=
      Apart.of_space zk (apart _ List.mem_cons_self)
    have sub {i : Nat} (li : 8 ≤ i) (hi : i ≤ 48) :
        Apart z.machine.external a 8 (word c.args 4 - BitVec.ofNat 64 i) 8 := by
      have := off48 w hi
      exact fr.sub frameLow (by omega) (by omega)
    have s16 : c.rsp - 16 = word c.args 4 - BitVec.ofNat 64 16 := rfl
    have mz : memLoad z.machine.external a 64 = memLoad k' a 64 :=
      Musl.memLoad_of_memory zspace zback a 64
    refine Eq.trans ?_ mz
    by_cases bad : Musl.ErrorResult (word scope 0)
    · refine footprint.load alow (fun r hr => ?_)
      simp only [replyRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [s16]; exact sub (by decide) (by decide)
      · have e : c.rsp - 16 - 16 = word c.args 4 - BitVec.ofNat 64 32 := by rw [BitVec.sub_sub]; rfl
        rw [e]; exact sub (by decide) (by decide)
      · have e : c.rsp - 16 - 32 = word c.args 4 - BitVec.ofNat 64 48 := by rw [BitVec.sub_sub]; rfl
        rw [e]; exact sub (by decide) (by decide)
      · rw [s53, slot]
        rw [s0] at bad
        refine Apart.of_space zk (apart _ (List.mem_cons_of_mem _ ?_))
        simp only [Musl.errnoWrites, bad, ↓reduceIte, List.mem_singleton]
    · rw [good bad]
      exact (KeptBytes.store z.machine.external (c.rsp - 16) retPc).load alow
        (fun r hr => by obtain rfl := List.mem_singleton.mp hr; rw [s16]; exact sub (by decide) (by decide))

/-- **`__mprotect` satisfies its contract through the kernel.** -/
theorem pending {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α} {c : Call} {s : List (Frame KernelData)}
    (pre : MprotectPre c c.args c.mem) (cur : c.mem.current = some tid) {v raw : Regs}
    (h0 : word v 0 = 10) (h7 : word v 7 = (mprotectArgs c.args).address)
    (h6 : word v 6 = (mprotectArgs c.args).length) (h2 : word v 2 = (mprotectArgs c.args).protection)
    (h4 : word v 4 = c.rsp - 8)
    (e3 : v[3] = c.args[3]) (e5 : v[5] = c.args[5]) (e12 : v[12] = c.args[12])
    (e13 : v[13] = c.args[13]) (e14 : v[14] = c.args[14]) (e15 : v[15] = c.args[15])
    (e39 : v[39] = c.args[39]) (e53 : v[53] = c.args[53])
    (hraw : ∀ i (hi : i < Reg.count), Live (Fn.__mprotect.live 1) i → raw[i] = v[i])
    {y : VM.State image} {regs : Regs} {k₀ : KernelData}
    (atCall : CallAt L tid raw (Fn.__mprotect.ir place___mprotect) "__mprotect" 1 2 s
      (TimersExpired c.mem) y regs k₀) :
    ReplyEvery K tid y ∧ ∀ answers z u, (linuxUserVM image K).step y (.reply answers) = .next z [] →
      Running z tid u → CallsSegment L tid obs (CallsEnd image mprotectSpec c s tid obs acc) 19
        (acc ++ obs y.machine (.reply answers)) u := by
  obtain ⟨every, resume⟩ := pending_df (flagAt := fun _ => v[22]) pre cur h0 h7 h6 h2 h4 e3 e5 e12 e13 e14 e15 e39 e53 rfl hraw atCall
  refine ⟨every, fun answers z u step running => ?_⟩
  exact Calls.mapEnd (resume answers z u step running) (fun _ _ final => end_of_withDirection final)

theorem mprotect_df_satisfies : SatisfiesCalls image "__mprotect" mprotectDFSpec := by
  intro limit
  refine ⟨8 + (19 + 2), ?_⟩
  rintro c args m - pre s
  obtain ⟨rfl, rfl⟩ := pre.holds
  have entered : Thread.enterFn image "__mprotect" c.args c.mem s =
      some (atBlock 0 Fn.__mprotect.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func func___mprotect]; rfl
  refine ⟨_, entered, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  obtain ⟨v, step0, h0, h7, h6, h2, h4, -, e3, e5, e12, e13, e14, e15, e39, e53⟩ :=
    b0_step c.args c.mem []
  have path := StepsN.of_blockStep (F := Fn.__mprotect.ir place___mprotect) func___mprotect step0
  have entry0 : Thread.enterFn image "__mprotect" c.args c.mem [] = some (atBlock 0 Fn.__mprotect.b0 c.args c.mem []) := by
    rw [Thread.enterFn_of_func func___mprotect]; rfl
  have keptRegs := Stdio.Direction.steps (show StepsLe image 8 _ _ from ⟨_, by change max 1 ((Fn.__mprotect.counts 0).length - 0) ≤ 8; decide, path⟩)
    (Stdio.Direction.startFn (s := []) (by decide) trivial entry0)
  have flag : v[22] = c.args[22] := keptRegs.2.2.choose_spec.1
  have under : StepsN image _ (atBlock 0 Fn.__mprotect.b0 c.args c.mem s) (atBlock 1 Fn.__mprotect.b1 v c.mem s) := path.append s
  refine (CallsInvariant.steps (b := 19 + 2) (fun loc => loc.enterFn entered) under ?_).mono
    (show max 1 ((Fn.__mprotect.counts 0).length - 0) + (19 + 2) ≤ 8 + (19 + 2) by decide)
  apply CallsInvariant.inlineSyscall site
    (fun raw => ∀ i (hi : i < Reg.count), Live (Fn.__mprotect.live 1) i → raw[i] = v[i])
  · intro k _
    obtain ⟨raw, step, live⟩ := b1_kernel v k s
    exact ⟨raw, live, step⟩
  · intro raw hraw y regs k atCall
    exact pending_df (flagAt := fun x => x.args[22]) pre taskEntry.current h0 h7 h6 h2 h4 e3 e5 e12 e13 e14 e15 e39 e53 flag hraw atCall

theorem mprotect_satisfies : SatisfiesCalls image "__mprotect" mprotectSpec := of_withDirection mprotect_df_satisfies

end ProvableZdr.Llama2c.Musl.Mman
