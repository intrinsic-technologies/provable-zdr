import ProvableZdr.Llama2c.Musl.Mman.Munmap.Kernel
import ProvableZdr.Llama2c.Musl.Mman.Mmap
import ProvableZdr.Llama2c.Img.Evals224
import ProvableZdr.Llama2c.Musl.Stdio.Direction
import ProvableZdr.Llama2c.Calls.Segments

/-!
# musl's `__munmap`, through the kernel

musl 1.2.6's `__munmap(start, len)` (`src/mman/munmap.c`) waits for the VM lock (`__vm_wait`, a
bare `ret` in this single-threaded binary), makes the raw `munmap(start, len)` call and passes the
result to `__syscall_ret`. Its lift in `runq` (`0x408405`, 16 instructions) is five blocks: the two
pushes, the frame and the call of `__vm_wait` (block 0), the call's registers (block 1), the
`syscall` (block 2), the call of `__syscall_ret` (block 3) and the pops and the return (block 4).

**Contract (`munmapSpec`, `SatisfiesCalls`).** From the musl wrapper entry (`WrapperEntry` with a
64-byte frame: the two pushes, the frame word, the return address of `__vm_wait` and of
`__syscall_ret`, and `__syscall_ret`'s two words), a valid current address space, and the
range's pages apart from the code, the stack window, FS's word and the `errno` slot
(`MmapKept`), and an address that is not valid only without its tag bits
(`Munmap.validOnlyUntagged`, where the call stops at a gap): for every reply, the one call made is `munmap(start, len)` from the entry's kernel
data with the frame written (`CallsKeptApart`, and byte by byte `KeptBytes`), its result and
kernel data a `munmap` effect of lean-x86's (`MunmapOutcome`); `__munmap` returns the result or
-1 with `errno` set, the kernel data the call's, every 8 bytes apart from the frame and the
`errno` slot as there (`CallsKeptApart`), and byte by byte (`StoredThen`).

What the effect does to the address space is in `Munmap/Kernel.lean`: a success (result 0) removes
every page of the rounded range (`effect_released_mapping`) and keeps the rest (`Space.munmap`);
a failure keeps every mapping (`effect_failed_mapping`); the backing store is kept
(`effect_backing`).
-/

namespace ProvableZdr.Llama2c.Musl.Mman.Unmap

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Basic.Space (SpaceReturn reply_space_ok replyEvery_space)

/-! ## The call -/

/-- The bytes `__munmap` and its callees write below RSP: the two pushes, its frame word, the
return address of `__vm_wait` and of `__syscall_ret`, and `__syscall_ret`'s two words. -/
abbrev munmapDepth : Nat := 64

/-- `munmap`'s arguments from `__munmap(start, len)`'s registers. -/
def munmapArgs (args : Regs) : Munmap.Arguments := ⟨word args 7, word args 6⟩

/-- The raw arguments of the call `__munmap` makes. -/
def MunmapRaw (args : Regs) (raw : RawArguments) : Prop :=
  Munmap.Arguments.decode raw = munmapArgs args

/-- **What a returned `munmap` leaves**, from the kernel data `k` it is made at: the result and
kernel data of a `munmap` effect of lean-x86's, for the current task and some reply. -/
def MunmapOutcome (k : KernelData) (raw : RawArguments) (value : BitVec 64) (k' : KernelData) :
    Prop :=
  ∃ task, ∃ ch : Munmap.Choice (Memory.space k) (.decode raw), k.currentTask? = some task ∧ value = (eff k task (.decode raw) ch).value ∧
    k' = (eff k task (.decode raw) ch).kernel

private theorem MunmapOutcome.noRestart {k raw value k'} (h : MunmapOutcome k raw value k') :
    Errno.restartCode? value = none := by
  obtain ⟨task, choice, _, rfl, rfl⟩ := h
  change Errno.restartCode? (Munmap.effect k task.space (.decode raw) choice).value = none
  cases choice with
  | released =>
    simp only [Munmap.effect]
    split
    · exact (by decide : Errno.restartCode? 0 = none)
    · exact (by decide : Errno.restartCode? Errno.EINVAL.result = none)
  | failed err allowed =>
    simp only [Munmap.effect]
    split
    · rename_i valid
      change Errno.restartCode? err.result = none
      have listed : Munmap.failureErrnos.contains err = true := by
        simp only [Munmap.mayFailWith, valid, Bool.not_true, Bool.false_or] at allowed
        exact (Bool.and_eq_true_iff.mp allowed).1
      exact not_restart_of (P := fun e => Munmap.failureErrnos.contains e = true) listed (by decide)
    · exact (by decide : Errno.restartCode? Errno.EINVAL.result = none)

/-- The bytes outside the call's rounded range: what the call keeps. -/
def UKeeps (args : Regs) (x : Nat) : Prop :=
  Basic.Space.Outside ((word args 7).toNat / BackingStore.pageSize) (Range.pageCount (word args 6)) x

/-- **`__munmap`'s precondition.** -/
structure MunmapPre (c : Call) (args : Regs) (m : KernelData) : Prop where
  holds : c.Holds args m
  entry : Musl.WrapperEntry image.code args m munmapDepth
  space : ∃ sp, m.currentSpace? = some sp
  valid : ∀ sp, m.currentSpace? = some sp → Basic.Space.RegionsOk sp
  /-- The range's pages miss the code, the stack window, FS's word and the `errno` slot. -/
  outside : ∀ x, MmapKept args m x → UKeeps args x
  /-- The address is not one that is valid only without its tag bits, where `munmap` stops at a
  gap (`Munmap.validOnlyUntagged`). -/
  untagged : Munmap.validOnlyUntagged (munmapArgs args) = false

/-- **`__munmap`'s contract through the kernel** (module docstring). -/
def munmapSpec : CallsSpec where
  Ctx := Call
  pre := MunmapPre
  post c o rs := ∃ t s d value k', c.mem.current = some t ∧ rs = [(s, d)] ∧
    Musl.CallsKeptApart c.mem s.external t id [Musl.wrapperFrame c.args munmapDepth] ∧
    (∃ m₂ k₀, KeptBytes c.mem m₂ [Musl.wrapperFrame c.args munmapDepth] ∧ TimersExpired m₂ k₀ ∧
      PhaseChanged k₀ s.external t) ∧
    Musl.CallReplied s d Munmap.number (MunmapRaw c.args) value k' ∧
    (∃ raw, MunmapRaw c.args raw ∧ MunmapOutcome s.external raw value k') ∧
    c.Returns o ∧ word o.values 0 = (if Musl.ErrorResult value then -1 else value) ∧
    (Musl.ErrorResult value →
      memLoad o.store (Musl.errnoSlotOf c.args c.mem) 32 = (-value).setWidth 32) ∧
    Musl.CallsKeptApart k' o.store t id
      (Musl.wrapperFrame c.args munmapDepth :: Musl.errnoWrites value (Musl.errnoSlotOf c.args c.mem)) ∧
    (∃ task ph W, k'.task? t = some task ∧
      InRanges W [Musl.wrapperFrame c.args munmapDepth, (Musl.errnoSlotOf c.args c.mem, 4)] ∧
      StoredThen (k'.setTask t { task with phase := ph }) o.store W)

/-- The release caller also needs the SysV direction flag at the return. -/
def munmapDFSpec : CallsSpec :=
  {munmapSpec with post := fun c o rs => munmapSpec.post c o rs ∧ o.values[22] = c.args[22]}

/-! ## The lift -/

set_option maxRecDepth 8192 in
theorem entry___munmap : image.entry "__munmap" = some ⟨Fn.__munmap.fn, place___munmap⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__munmap.fn, place___munmap⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__munmap")) rfl

theorem func___munmap : image.func "__munmap" = some (Fn.__munmap.ir place___munmap) :=
  Image.func_of_entry entry___munmap

noncomputable abbrev uBlock (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__munmap", b, 0, ⟨v, body place___munmap, m⟩, s⟩

/-- The return address of the call of `__vm_wait`: block 1's. -/
abbrev upc6 : BitVec 64 := 0x408416
/-- The return address of the call of `__syscall_ret`: block 4's. -/
abbrev upc12 : BitVec 64 := 0x40842b

theorem pc6 : place___munmap.pc Fn.__munmap.code 6 = upc6 := by decide +kernel
theorem pc12 : place___munmap.pc Fn.__munmap.code 12 = upc12 := by decide +kernel

/-- The stores of block 0: RBP at RSP - 8, RBX at RSP - 16, `__vm_wait`'s return address at
RSP - 32. -/
noncomputable abbrev st0 (m : KernelData) (v : Regs) : KernelData :=
  memStore (memStore (memStore m (word v 4 - 8) (word v 5)) (word v 4 - 16) (word v 3))
    (word v 4 - 32) upc6

/-- Block 0: the pushes, the frame, the call of `__vm_wait`. -/
theorem b0_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w8 : Writable image.code m (word v 4 - 8) 8)
    (w16 : Writable image.code (memStore m (word v 4 - 8) (word v 5)) (word v 4 - 16) 8)
    (w32 : Writable image.code (memStore (memStore m (word v 4 - 8) (word v 5)) (word v 4 - 16)
      (word v 3)) (word v 4 - 32) 8) :
    ∃ u, (uBlock 0 Fn.__munmap.b0 v m s).blockStep image = .ofOption
      (Thread.enterFn image "__vm_wait" u (st0 m v) (.call "__munmap" 1 (some ⟨64, upc6⟩) :: s)) ∧
      word u 4 = word v 4 - 32 ∧ word u 3 = word v 7 ∧ word u 5 = word v 6 ∧
      (∀ i (hi : i < Reg.count), i ≠ 3 → i ≠ 4 → i ≠ 5 → u[i] = v[i]) := by
  have w8' : Writable image.code m (Value.get 64 v[4] - 8) 8 := w8
  have w16' : Writable image.code (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[5]))
      (Value.get 64 v[4] - 16) 8 := w16
  have w32' : Writable image.code (memStore (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[5]))
      (Value.get 64 v[4] - 16) (Value.get 64 v[3])) (Value.get 64 v[4] - 32) 8 := w32
  rw [Thread.blockStep_enter func___munmap, Fn.__munmap.b0_eval]
  simp only [w8', w16', w32', ↓reduceIte, pc6]
  refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi n3 n4 n5
  change i < 55 at hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-- Block 1: the call's number and arguments. -/
theorem b1_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (uBlock 1 Fn.__munmap.b1 v m s).blockStep image = .next (uBlock 2 Fn.__munmap.b2 v' m s) ∧
      word v' 0 = 11 ∧ word v' 7 = word v 3 ∧ word v' 6 = word v 5 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 6 → i ≠ 7 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func___munmap, Fn.__munmap.b1_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func___munmap,
      Fn.__munmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro i hi n0 n6 n7
  change i < 55 at hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-- Block 2: the `syscall`, with block 1's registers. -/
theorem b2_kernel (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ raw, (uBlock 2 Fn.__munmap.b2 v m s).step image =
        .kernel raw m (.block "__munmap" 2 3 s) ∧
      ∀ i (hi : i < Reg.count), Live (Fn.__munmap.live 2) i → raw[i] = v[i] := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.step_last (t := uBlock 2 Fn.__munmap.b2 v m s) func___munmap
      (by change ¬ 0 + 1 < (Fn.__munmap.counts 2).length; decide)]
    change Thread.transfer image _ _ _ ((Fn.__munmap.b2 place___munmap).eval _ v m) = _
    rw [Fn.__munmap.b2_eval]
    rfl
  intro i hi _
  change i < 55 at hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

set_option maxRecDepth 8192 in
theorem usite : SysCall image "__munmap" (Fn.__munmap.ir place___munmap) 2 3 :=
  ⟨func___munmap, ⟨rfl, _, rfl, rfl⟩, 0x408421, Image.blockAddr_of_entry entry___munmap 2,
    Image.blockAddr_of_entry entry___munmap 3⟩

/-! ## From the entry to the `syscall` -/

/-- R12–R15 and the saved controls kept (`__munmap` restores RBX and RBP from its frame). -/
def URest (v v' : Regs) : Prop :=
  word v' 12 = word v 12 ∧ word v' 13 = word v 13 ∧ word v' 14 = word v 14 ∧
    word v' 15 = word v 15 ∧ savedControls v' = savedControls v

theorem URest.trans {v₁ v₂ v₃ : Regs} (h₁ : URest v₁ v₂) (h₂ : URest v₂ v₃) : URest v₁ v₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.trans h₁.2.2.2.2⟩

theorem URest.of_kept {v v' : Regs} (h : CalleeSavedKept v v') : URest v v' :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem URest.of_eqs {v v' : Regs} (h12 : v'[12] = v[12]) (h13 : v'[13] = v[13])
    (h14 : v'[14] = v[14]) (h15 : v'[15] = v[15]) (h39 : v'[39] = v[39]) (h53 : v'[53] = v[53]) :
    URest v v' :=
  ⟨congrArg (Value.get 64) h12, congrArg (Value.get 64) h13, congrArg (Value.get 64) h14,
    congrArg (Value.get 64) h15, savedControls_of_eq (congrArg (Value.get 64) h53)
      (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) h39)⟩

set_option maxHeartbeats 800000 in
/-- **From the entry to the `syscall`**: the call's registers, the pushed RBP and RBX, the writes
inside the frame. -/
theorem pre_path (c : Call) (w : Musl.WrapperEntry image.code c.args c.mem munmapDepth)
    (s : List (Frame KernelData)) :
    ∃ n v m', n ≤ 12 ∧ StepsN image n (uBlock 0 Fn.__munmap.b0 c.args c.mem s)
        (uBlock 2 Fn.__munmap.b2 v m' s) ∧
      KeptBytes c.mem m' [(fbase c.args, 64)] ∧
      memLoad m' (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 5 ∧
      memLoad m' (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3 ∧
      word v 0 = 11 ∧ word v 7 = word c.args 7 ∧ word v 6 = word c.args 6 ∧
      word v 4 = fbase c.args + 40 ∧ URest c.args v := by
  have lo := fbase_low w
  have t := top64 w
  have r8 : word c.args 4 - 8 = fbase c.args + BitVec.ofNat 64 56 := by
    show word c.args 4 - 8 = word c.args 4 - 64 + 56; bv_omega
  have r16 : word c.args 4 - 16 = fbase c.args + BitVec.ofNat 64 48 := by
    show word c.args 4 - 16 = word c.args 4 - 64 + 48; bv_omega
  have r32 : word c.args 4 - 32 = fbase c.args + BitVec.ofNat 64 32 := by
    show word c.args 4 - 32 = word c.args 4 - 64 + 32; bv_omega
  let m₁ := memStore c.mem (word c.args 4 - 8) (word c.args 5)
  let m₂ := memStore m₁ (word c.args 4 - 16) (word c.args 3)
  have s₁ : Memory.space m₁ = Memory.space c.mem := space_memStore _ _ _
  have s₂ : Memory.space m₂ = Memory.space c.mem := (space_memStore _ _ _).trans s₁
  have s₃ : Memory.space (st0 c.mem c.args) = Memory.space c.mem := (space_memStore _ _ _).trans s₂
  have w8 : Writable image.code c.mem (word c.args 4 - 8) 8 := by
    rw [r8]; exact (frameWR w (by decide)).1
  have w16 : Writable image.code m₁ (word c.args 4 - 16) 8 := by
    rw [r16]; exact writable_of_space s₁ (frameWR w (by decide)).1
  have w32 : Writable image.code m₂ (word c.args 4 - 32) 8 := by
    rw [r32]; exact writable_of_space s₂ (frameWR w (by decide)).1
  obtain ⟨u, call_, usp, u3, u5, ueq⟩ := b0_call c.args c.mem s w8 w16 w32
  have pushed : memLoad (st0 c.mem c.args) (word c.args 4 - 32) 64 = upc6 :=
    memLoad_memStore_kernel code m₂ _ (by decide) (by decide) _ w32
  have pre : Mman.vmWaitSpec.pre (⟨u, st0 c.mem c.args⟩ : Call) u (st0 c.mem c.args) := by
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · change Readable (st0 c.mem c.args) (word u 4) 8
      rw [usp, r32]; exact readable_of_space s₃ (frameWR w (by decide)).2
    · change (memLoad (st0 c.mem c.args) (word u 4) 64).toNat < _; rw [usp, pushed]; decide
  obtain ⟨o, ⟨ret, store⟩, resume⟩ := StepsLe.call vmWait_within func___munmap call_ pre
  have accept : Frame.accepts (some ⟨64, upc6⟩) o.tag = true := by
    rw [ret.1]; change Frame.accepts _ (some ⟨64, memLoad (st0 c.mem c.args) (word u 4) 64⟩) = true
    rw [usp, pushed]; rfl
  have ent : Thread.enter image "__munmap" 1 o.values o.store s =
      some (uBlock 1 Fn.__munmap.b1 o.values o.store s) := by
    simp [Thread.enter_of_func func___munmap, Fn.__munmap.ir]
  have steps := resume _ accept ent
  obtain ⟨v, st1, v0, v7, v6, veq⟩ := b1_step o.values o.store s
  obtain ⟨n, hn, path⟩ := StepsLe.trans steps (StepsLe.blockAt func___munmap st1 (Nat.le_refl _))
  have osp : word o.values 4 = fbase c.args + 40 := by
    rw [ret.2.1]; change word u 4 + 8 = _; rw [usp]
    show word c.args 4 - 32 + 8 = word c.args 4 - 64 + 40; bv_omega
  have kept := ret.2.2
  have urest : URest c.args u := URest.of_eqs (ueq 12 (by decide) (by decide) (by decide) (by decide))
    (ueq 13 (by decide) (by decide) (by decide) (by decide))
    (ueq 14 (by decide) (by decide) (by decide) (by decide))
    (ueq 15 (by decide) (by decide) (by decide) (by decide))
    (ueq 39 (by decide) (by decide) (by decide) (by decide))
    (ueq 53 (by decide) (by decide) (by decide) (by decide))
  have vrest : URest o.values v := URest.of_eqs (veq 12 (by decide) (by decide) (by decide) (by decide))
    (veq 13 (by decide) (by decide) (by decide) (by decide))
    (veq 14 (by decide) (by decide) (by decide) (by decide))
    (veq 15 (by decide) (by decide) (by decide) (by decide))
    (veq 39 (by decide) (by decide) (by decide) (by decide))
    (veq 53 (by decide) (by decide) (by decide) (by decide))
  have ext {k₁ : KernelData} (h : KeptBytes c.mem k₁ [(fbase c.args, 64)]) {a n : Nat} (val : BitVec n)
      (ha : a + n / 8 ≤ 64) :
      KeptBytes c.mem (memStore k₁ (fbase c.args + BitVec.ofNat 64 a) val) [(fbase c.args, 64)] := by
    have e := fbase_add w (a := a) (by omega)
    exact h.extend (KeptBytes.store k₁ _ val) (List.mem_singleton_self _) (by omega) (by omega)
      (by omega)
  have low {a n : Nat} (h : a + n ≤ 64) :
      (fbase c.args + BitVec.ofNat 64 a).toNat + n ≤ Memory.userLimit :=
    (frameWR w (a := a) (n := n) h).2.1
  have A {k : KernelData} (hk : Memory.space k = Memory.space c.mem) {a b n n' : Nat}
      (ha : a + n ≤ 72) (hb : b + n' ≤ 72) (sep : a + n ≤ b ∨ b + n' ≤ a) :=
    Apart.of_space' hk (frameApart w (a := a) (b := b) (n := n) (n' := n') ha hb sep)
  refine ⟨n, v, o.store, ?_, path, ?_, ?_, ?_, v0, ?_, ?_, ?_, ?_⟩
  · refine Nat.le_trans hn ?_
    show max 1 ((Fn.__munmap.counts 0).length - 0) + (1 + 1) +
      max 1 (Fn.__munmap.counts 1).length ≤ 12
    decide
  · rw [store]
    show KeptBytes c.mem (st0 c.mem c.args) _
    simp only [st0, r8, r16, r32]
    exact ext (ext (ext (KeptBytes.refl c.mem _) _ (by decide)) _ (by decide)) _ (by decide)
  · rw [store, ← r8]
    show memLoad (memStore m₂ (word c.args 4 - 32) upc6) (word c.args 4 - 8) 64 = _
    rw [memLoad_memStore_apart_kernel _ _ (by rw [r8]; exact low (a := 56) (n := 8) (by decide))
        (by rw [r8, r32]; exact A s₂ (a := 56) (b := 32) (n := 8) (n' := 8) (by decide) (by decide) (by decide)),
      memLoad_memStore_apart_kernel _ _ (by rw [r8]; exact low (a := 56) (n := 8) (by decide))
        (by rw [r8, r16]; exact A s₁ (a := 56) (b := 48) (n := 8) (n' := 8) (by decide) (by decide) (by decide))]
    exact memLoad_memStore_kernel code c.mem _ (by decide) (by decide) _ w8
  · rw [store, ← r16]
    show memLoad (memStore m₂ (word c.args 4 - 32) upc6) (word c.args 4 - 16) 64 = _
    rw [memLoad_memStore_apart_kernel _ _ (by rw [r16]; exact low (a := 48) (n := 8) (by decide))
        (by rw [r16, r32]; exact A s₂ (a := 48) (b := 32) (n := 8) (n' := 8) (by decide) (by decide) (by decide))]
    exact memLoad_memStore_kernel code m₁ _ (by decide) (by decide) _ w16
  · rw [v7, kept.1, u3]
  · rw [v6, kept.2.1, u5]
  · rw [show word v 4 = word o.values 4 from
      congrArg (Value.get 64) (veq 4 (by decide) (by decide) (by decide) (by decide)), osp]
  · exact (urest.trans (URest.of_kept kept)).trans vrest

/-! ## After the call: `__syscall_ret`, the pops, the return -/

/-- The store as `__syscall_ret` enters: the return address pushed at the entry's RSP - 32. -/
noncomputable abbrev st3 (z : KernelData) (c : Call) : KernelData :=
  memStore z (fbase c.args + BitVec.ofNat 64 32) upc12

section Reply

variable {c : Call} (w : Musl.WrapperEntry image.code c.args c.mem munmapDepth) {S : Nat → Prop}
  (cover : ∀ x, MmapKept c.args c.mem x → S x)
include w cover

theorem lowAt {a : Nat} (h : a + 8 ≤ 72) :
    (fbase c.args + BitVec.ofNat 64 a).toNat + 8 ≤ Memory.userLimit := by
  have := fbase_add w (a := a) (by omega)
  have r : (word c.args 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
  have := top64 w
  omega

theorem stackAp {k : KernelData} (hmap : MapsOn c.mem k S) {a b : Nat} (ha : a + 8 ≤ 72)
    (hb : b + 8 ≤ 72) (sep : a + 8 ≤ b ∨ b + 8 ≤ a) :
    Apart k (fbase c.args + BitVec.ofNat 64 a) 8 (fbase c.args + BitVec.ofNat 64 b) 8 :=
  hmap.apart (lowAt w cover ha) (lowAt w cover hb) (coverFrame w cover ha) (coverFrame w cover hb)
    (frameApart w (n := 8) (n' := 8) ha hb sep)

theorem fsAp {k : KernelData} (hmap : MapsOn c.mem k S) {a : Nat} (h : a + 8 ≤ 72) :
    Apart k (word c.args 53) 8 (fbase c.args + BitVec.ofNat 64 a) 8 := by
  have fa := w.fsApart
  change Apart c.mem (word c.args 53) 8 (fbase c.args) 72 at fa
  have e := fbase_add w (a := a) (by omega)
  have lo := fbase_low w
  exact hmap.apart w.fs.1 (lowAt w cover h) (coverFs64 cover) (coverFrame w cover h)
    (fa.sub (by have := top64 w; have r : (word c.args 4).toNat + 8 ≤ Memory.userLimit := w.ret.1; omega)
      (by omega) (by omega))

theorem slotAp {k : KernelData} (hmap : MapsOn c.mem k S) {a : Nat} (h : a + 8 ≤ 72) :
    Apart k (Musl.errnoSlotOf c.args c.mem) 4 (fbase c.args + BitVec.ofNat 64 a) 8 := by
  have ea := w.errnoApart
  change Apart c.mem (Musl.errnoSlotOf c.args c.mem) 4 (fbase c.args) 72 at ea
  have e := fbase_add w (a := a) (by omega)
  have lo := fbase_low w
  exact hmap.apart w.errno.1 (lowAt w cover h) (coverSlot64 cover) (coverFrame w cover h)
    (ea.sub (by have := top64 w; have r : (word c.args 4).toNat + 8 ≤ Memory.userLimit := w.ret.1; omega)
      (by omega) (by omega))

/-- **`__syscall_ret`'s error path, entered 32 bytes below the entry's RSP**, at kernel data `k`
that maps the kept bytes as the entry's did. -/
theorem errorOk32 {k : KernelData} (hmap : MapsOn c.mem k S) {u : Regs}
    (u4 : word u 4 = fbase c.args + BitVec.ofNat 64 32) (u53 : word u 53 = word c.args 53)
    (slot : Musl.errnoSlot k (word c.args 53) = Musl.errnoSlotOf c.args c.mem) :
    Musl.SyscallRetErrorOk image.code (u, k) := by
  have text := coverText64 w cover
  have W {a} (h : a + 8 ≤ 64) := hmap.writable text (coverFrame w cover (a := a) (n := 8) (by omega))
    (frameWR w (a := a) (n := 8) h).1
  have R {a} (h : a + 8 ≤ 64) := hmap.readable (coverFrame w cover (a := a) (n := 8) (by omega))
    (frameWR w (a := a) (n := 8) h).2
  have r16 : word u 4 - 16 = fbase c.args + BitVec.ofNat 64 16 := by rw [u4]; bv_omega
  have r32 : word u 4 - 32 = fbase c.args + BitVec.ofNat 64 0 := by rw [u4]; bv_omega
  constructor
  · exact w.codeLow
  · change Writable _ _ (word u 4 - 16) 8 ∧ Readable _ (word u 4 - 16) 8
    rw [r16]; exact ⟨W (by decide), R (by decide)⟩
  · change Writable _ _ (word u 4 - 32) 8 ∧ Readable _ (word u 4 - 32) 8
    rw [r32]; exact ⟨W (by decide), R (by decide)⟩
  · change Readable k (word u 53) 8
    rw [u53]; exact hmap.readable (coverFs64 cover) w.fs
  · change Writable _ k (Musl.errnoSlot k (word u 53)) 4
    rw [u53, slot]; exact hmap.writable text (coverSlot64 cover) w.errno
  · change Musl.ApartAll k [word u 53, word u 4] [(word u 4 - 16, 8)]
    rw [r16, u53, u4]
    intro x hx y hy; obtain rfl := List.mem_singleton.mp hy
    rcases List.mem_cons.mp hx with rfl | h
    · exact fsAp w cover hmap (by decide)
    · obtain rfl := List.mem_singleton.mp h
      exact stackAp w cover hmap (a := 32) (b := 16) (by decide) (by decide) (by decide)
  · change Musl.ApartAll k [word u 53, word u 4 - 16, word u 4] [(word u 4 - 32, 8)]
    rw [r32, r16, u53, u4]
    intro x hx y hy; obtain rfl := List.mem_singleton.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact fsAp w cover hmap (by decide)
    · exact stackAp w cover hmap (a := 16) (b := 0) (by decide) (by decide) (by decide)
    · exact stackAp w cover hmap (a := 32) (b := 0) (by decide) (by decide) (by decide)
  · change Musl.ApartAll k [word u 4] [(Musl.errnoSlot k (word u 53), 4)]
    rw [u53, slot, u4]
    intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy
    exact (slotAp w cover hmap (by decide)).symm

set_option maxHeartbeats 800000 in
/-- **The continuation** (block 3) returns through `__syscall_ret`: the result or -1 with `errno`
set, RBX and RBP reloaded from the frame. -/
theorem ureply {z : KernelData} (hmap : MapsOn c.mem z S)
    (slot : Musl.errnoSlot z (word c.args 53) = Musl.errnoSlotOf c.args c.mem)
    (val48 : memLoad z (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3)
    (val56 : memLoad z (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 5)
    (tag : memLoad z c.rsp 64 = c.ret) {v : Regs} (sp : word v 4 = fbase c.args + 40)
    (rest : URest c.args v) (fs : word v 53 = word c.args 53) :
    ∃ o, ExecWithin image 24 (uBlock 3 Fn.__munmap.b3 v z []) o ∧ c.Returns o ∧
      word o.values 0 = (if Musl.ErrorResult (word v 0) then -1 else word v 0) ∧
      KeptBytes z o.store [(fbase c.args + BitVec.ofNat 64 32, 8), (fbase c.args + BitVec.ofNat 64 16, 8),
        (fbase c.args + BitVec.ofNat 64 0, 8), (Musl.errnoSlotOf c.args c.mem, 4)] ∧
      (Musl.ErrorResult (word v 0) → memLoad o.store (Musl.errnoSlotOf c.args c.mem) 32 =
        (-(word v 0)).setWidth 32) ∧
      (¬Musl.ErrorResult (word v 0) → o.store = st3 z c) := by
  have text := coverText64 w cover
  have top : c.rsp = fbase c.args + BitVec.ofNat 64 64 := (BitVec.sub_add_cancel _ _).symm
  have W {a} (h : a + 8 ≤ 64) := hmap.writable text (coverFrame w cover (a := a) (n := 8) (by omega))
    (frameWR w (a := a) (n := 8) h).1
  have R {a} (h : a + 8 ≤ 64) := hmap.readable (coverFrame w cover (a := a) (n := 8) (by omega))
    (frameWR w (a := a) (n := 8) h).2
  have s3 : Memory.space (st3 z c) = Memory.space z := space_memStore _ _ _
  have sp8 : Value.get 64 v[4] - 8 = fbase c.args + BitVec.ofNat 64 32 := by
    change word v 4 - 8 = _; rw [sp]; bv_omega
  have call_ : ∃ u, (uBlock 3 Fn.__munmap.b3 v z []).blockStep image = .ofOption
      (Thread.enterFn image "__syscall_ret" u (st3 z c) [.call "__munmap" 4 (some ⟨64, upc12⟩)]) ∧
      word u 7 = word v 0 ∧ word u 4 = fbase c.args + BitVec.ofNat 64 32 ∧
      (∀ i (hi : i < Reg.count), i ≠ 4 → i ≠ 7 → u[i] = v[i]) := by
    have w' : Writable image.code z (Value.get 64 v[4] - 8) 8 := by rw [sp8]; exact W (by decide)
    rw [Thread.blockStep_enter func___munmap, Fn.__munmap.b3_eval]
    simp only [w', ↓reduceIte, pc12]
    rw [sp8]
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    intro i hi n4 n7
    change i < 55 at hi
    iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)
  obtain ⟨u, call_, u7, u4, ueq⟩ := call_
  have u53 : word u 53 = word c.args 53 :=
    (congrArg (Value.get 64) (ueq 53 (by decide) (by decide) (by decide))).trans fs
  let inner : Call := ⟨u, st3 z c⟩
  have written : KeptBytes z (st3 z c) [(fbase c.args + BitVec.ofNat 64 32, 8)] := KeptBytes.store z _ upc12
  have pcIn : inner.ret = upc12 := by
    change memLoad (st3 z c) (word u 4) 64 = upc12
    rw [u4]; exact memLoad_memStore_kernel code z _ (by decide) (by decide) _ (W (by decide))
  have hmap3 : MapsOn c.mem (st3 z c) S := hmap.trans (MapsOn.of_space s3)
  have slot3 : Musl.errnoSlot (st3 z c) (word c.args 53) = Musl.errnoSlotOf c.args c.mem := by
    rw [← slot]; unfold Musl.errnoSlot
    rw [memLoad_memStore_apart_kernel z _ w.fs.1 (fsAp w cover hmap (a := 32) (by decide))]
  have pre : (Musl.syscallRetSpec image.code).pre (u, st3 z c) u (st3 z c) := by
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · change Readable (st3 z c) (word u 4) 8; rw [u4]; exact hmap3.readable (coverFrame w cover (by decide))
        (frameWR w (a := 32) (n := 8) (by decide)).2
    · change inner.ret.toNat < _; rw [pcIn]; decide
    · intro _; exact errorOk32 w cover hmap3 u4 u53 slot3
  obtain ⟨o, post, resume⟩ := StepsLe.call Stdio.syscallRet_within func___munmap call_ pre
  obtain ⟨ret, value, frame, err, ok⟩ := Stdio.syscallRet_post inner post
  have accept : Frame.accepts (some ⟨64, upc12⟩) o.tag = true := by rw [ret.1, pcIn]; rfl
  have ent : Thread.enter image "__munmap" 4 o.values o.store [] =
      some (uBlock 4 Fn.__munmap.b4 o.values o.store []) := by
    simp [Thread.enter_of_func func___munmap, Fn.__munmap.ir]
  have steps := resume _ accept ent
  have ranges : [(fbase c.args + BitVec.ofNat 64 32, 8)] ++ Stdio.errnoWrites inner =
      [(fbase c.args + BitVec.ofNat 64 32, 8), (fbase c.args + BitVec.ofNat 64 16, 8),
        (fbase c.args + BitVec.ofNat 64 0, 8), (Musl.errnoSlotOf c.args c.mem, 4)] := by
    change _ ++ [(word u 4 - 16, 8), (word u 4 - 32, 8), (Musl.errnoSlot (st3 z c) (word u 53), 4)] = _
    rw [u53, slot3, u4]
    have e16 : fbase c.args + BitVec.ofNat 64 32 - 16 = fbase c.args + BitVec.ofNat 64 16 := by bv_omega
    have e0 : fbase c.args + BitVec.ofNat 64 32 - 32 = fbase c.args + BitVec.ofNat 64 0 := by bv_omega
    rw [e16, e0]; rfl
  have footprint := written.trans frame
  rw [ranges] at footprint
  have ld {a : Nat} (ha : a + 8 ≤ 72) (h32 : a = 48 ∨ a = 56 ∨ a = 64) :
      memLoad o.store (fbase c.args + BitVec.ofNat 64 a) 64 = memLoad z (fbase c.args + BitVec.ofNat 64 a) 64 := by
    refine footprint.load (lowAt w cover ha) (fun r hr => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact stackAp w cover hmap ha (by decide) (by omega)
    · exact stackAp w cover hmap ha (by decide) (by omega)
    · exact stackAp w cover hmap ha (by decide) (by omega)
    · exact (slotAp w cover hmap ha).symm
  have rd {a : Nat} (ha : a + 8 ≤ 64) : Readable o.store (fbase c.args + BitVec.ofNat 64 a) 8 :=
    footprint.readable (R ha)
  have os : Value.get 64 o.values[4] = fbase c.args + 40 := by
    change word o.values 4 = _; rw [ret.2.1]; change word u 4 + 8 = _; rw [u4]; bv_omega
  have a8 : fbase c.args + 40 + 8 = fbase c.args + BitVec.ofNat 64 48 := by bv_omega
  have a16 : fbase c.args + 40 + 16 = fbase c.args + BitVec.ofNat 64 56 := by bv_omega
  have a24 : fbase c.args + 40 + 24 = c.rsp := by rw [top]; bv_omega
  have l48 : memLoad o.store (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3 := by
    rw [ld (by decide) (by decide), val48]
  have l56 : memLoad o.store (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 5 := by
    rw [ld (by decide) (by decide), val56]
  have tagO : memLoad o.store c.rsp 64 = c.ret := by
    rw [top, ld (by decide) (by decide), ← top, tag]
  have rdRet : Readable o.store c.rsp 8 := by
    have cv : Covers S c.rsp 8 := by rw [top]; exact coverFrame w cover (by decide)
    exact footprint.readable (hmap.readable cv w.ret)
  have low : c.ret.toNat < Memory.userLimit := w.retLow
  have urest : URest v u := URest.of_eqs (ueq 12 (by decide) (by decide) (by decide))
    (ueq 13 (by decide) (by decide) (by decide)) (ueq 14 (by decide) (by decide) (by decide))
    (ueq 15 (by decide) (by decide) (by decide)) (ueq 39 (by decide) (by decide) (by decide))
    (ueq 53 (by decide) (by decide) (by decide))
  have orest : URest c.args o.values := (rest.trans urest).trans (URest.of_kept ret.2.2)
  have end_ : ∃ z', (uBlock 4 Fn.__munmap.b4 o.values o.store []).blockStep image = .done z' ∧
      c.Returns z' ∧ word z'.values 0 = word o.values 0 ∧ z'.store = o.store := by
    rw [Thread.blockStep_enter func___munmap, Fn.__munmap.b4_eval, os, a8, a16, a24, tagO]
    simp only [rd (a := 48) (by decide), rd (a := 56) (by decide), rdRet, low, and_self,
      ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    refine ⟨_, rfl, ⟨rfl, ?_, ?_⟩, rfl, rfl⟩
    · show fbase c.args + 40 + 32 = c.rsp + 8
      rw [top]; bv_omega
    · exact ⟨l48, l56, orest.1, orest.2.1, orest.2.2.1, orest.2.2.2.1, orest.2.2.2.2⟩
  obtain ⟨z', end_, returns, result, mem⟩ := end_
  refine ⟨z', ?_, returns, ?_, mem ▸ footprint, ?_, ?_⟩
  · apply (steps.exec (ExecWithin.doneAt func___munmap end_
      (by decide : (Fn.__munmap.counts 4).length ≤ 4))).mono
    change max 1 ((Fn.__munmap.counts 3).length - 0) + (14 + 1) + 4 ≤ 24
    decide
  · rw [result, value]; change (if Musl.ErrorResult (word u 7) then -1 else word u 7) = _; rw [u7]
  · intro bad; rw [mem]
    have e := err (by rw [u7]; exact bad)
    change memLoad o.store (Musl.errnoSlot (st3 z c) (word u 53)) 32 = (-(word u 7)).setWidth 32 at e
    rw [u53, slot3, u7] at e; exact e
  · intro good; rw [mem]; apply ok; change ¬Musl.ErrorResult (word u 7); rwa [u7]

end Reply

/-! ## The call's effect -/

/-- **A returned `munmap` changes only the caller's address space**, keeping the code in it (the
code lies outside the range), the armed timers, and every byte outside the range. -/
theorem uoutcome_facts {y k' : KernelData} {tid : Tid} {raw : RawArguments} {value : BitVec 64}
    (out : MunmapOutcome y raw value k') (cur : y.current = some tid) {sp : AddressSpace}
    (hs : y.currentSpace? = some sp) (valid : Basic.Space.RegionsOk sp)
    (code : ∀ b ∈ image.code, Basic.Space.Outside
      ((Munmap.Arguments.decode raw).address.toNat / BackingStore.pageSize)
      (Range.pageCount (Munmap.Arguments.decode raw).length) b.1.toNat) :
    SpaceReturn image y k' tid ∧ armedCount k' = armedCount y ∧
      View y k' (Basic.Space.Outside ((Munmap.Arguments.decode raw).address.toNat / BackingStore.pageSize)
        (Range.pageCount (Munmap.Arguments.decode raw).length)) := by
  obtain ⟨task, ch, ht, rfl, rfl⟩ := out
  have found : y.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?, ht, Option.bind_some] using hs
  have frame := Basic.Space.munmap ht found valid (.decode raw) ch
  obtain ⟨op, -, ct, cu, tk, pr, bk⟩ := effect_keeps y task (.decode raw) ch
  have view : View y (eff y task (.decode raw) ch).kernel (Basic.Space.Outside
      ((Munmap.Arguments.decode raw).address.toNat / BackingStore.pageSize)
      (Range.pageCount (Munmap.Arguments.decode raw).length)) :=
    ⟨fun x hx => frame.mappings x hx, fun x hx => by unfold Memory.byte; rw [frame.location hx, bk]⟩
  have hsp' : ∃ sp', (eff y task (.decode raw) ch).kernel.space? task.space = some sp' := by
    cases ch <;> by_cases h : Munmap.valid (.decode raw) = true <;>
      simp only [eff, Munmap.effect, h, if_true, if_false, Bool.false_eq_true, Effect.returning]
    all_goals first | exact ⟨_, modify_space_some found _⟩ | exact ⟨_, found⟩
  refine ⟨⟨cu, tk, pr, ?_⟩, by unfold armedCount armedTimers; rw [op], view⟩
  rintro task' htask' ⟨space, hspace, hcode⟩
  have same : task' = task := by
    have h : y.currentTask? = some task' := by
      simp only [KernelData.currentTask?, cur, Option.bind_some, htask']
    rw [ht] at h; exact (Option.some.inj h).symm
  subst same
  rw [found] at hspace; cases hspace
  obtain ⟨sp', hsp'⟩ := hsp'
  have cur' : (eff y task' (.decode raw) ch).kernel.currentSpace? = some sp' := by
    simp only [KernelData.currentSpace?, ct, ht, Option.bind_some, hsp']
  have ms : Memory.space (eff y task' (.decode raw) ch).kernel = sp' :=
    congrArg (fun s : Option AddressSpace => s.getD {}) cur'
  have my : Memory.space y = sp := by simp only [Memory.space, hs, Option.getD_some]
  refine ⟨sp', hsp', fun x hx => ?_⟩
  obtain ⟨low, mp, hmp, hexec, hbyte⟩ := hcode x hx
  have hm := view.maps x.1.toNat (code x hx)
  rw [ms, my] at hm
  refine ⟨low, mp, hm ▸ hmp, hexec, ?_⟩
  have hb := view.bytes x.1.toNat (code x hx)
  rw [ms] at hb
  exact hb.trans ((congrArg (fun s => Memory.byte s y.backing x.1.toNat) my).trans hbyte)

/-! ## The contract -/

theorem upost_kept {c : Call} {rs : List (KernelState × Decision)}
    (out : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => munmapSpec.post c {out with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd
    ⟨t, s, d, value, k', cur, hrs, before, pushed, call, outc, ret, rax, errno, after,
      ⟨task, ph, W, found, inW, stored⟩⟩
  exact ⟨t, s, d, value, k', cur, hrs, before, pushed, call, outc, ret, rax,
    fun h => (memLoad_expiredKernel ..).trans (errno h),
    Musl.CallsKeptApart.expiredKernel after file opened state deadline time hf ht hd,
    ⟨task, ph, W, found, inW, stored.expiredKernel time hf ht hd⟩⟩

set_option maxHeartbeats 1600000 in
/-- **Every reply to the pending `munmap`**: some reply goes on, and every accepted reply runs the
continuation to `__munmap`'s return, where the contract's postcondition holds. -/
theorem upending_df {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α} {c : Call} {s : List (Frame KernelData)}
    (pre : MunmapPre c c.args c.mem) (cur : c.mem.current = some tid) {v raw : Regs} {m₂ : KernelData}
    (kept : KeptBytes c.mem m₂ [(fbase c.args, 64)])
    (p56 : memLoad m₂ (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 5)
    (p48 : memLoad m₂ (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3)
    (h0 : word v 0 = 11) (h7 : word v 7 = word c.args 7) (h6 : word v 6 = word c.args 6)
    (h4 : word v 4 = fbase c.args + 40) (rest : URest c.args v) (flag : v[22] = c.args[22])
    (hraw : ∀ i (hi : i < Reg.count), Live (Fn.__munmap.live 2) i → raw[i] = v[i])
    {y : VM.State image} {regs : Regs} {k₀ : KernelData}
    (atCall : CallAt L tid raw (Fn.__munmap.ir place___munmap) "__munmap" 2 3 s
      (TimersExpired m₂) y regs k₀) :
    ReplyEvery K tid y ∧ ∀ answers z u, (linuxUserVM image K).step y (.reply answers) = .next z [] →
      Running z tid u → CallsSegment L tid obs (CallsEnd image munmapDFSpec c s tid obs acc) 24
        (acc ++ obs y.machine (.reply answers)) u := by
  have w := pre.entry
  have same (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__munmap.live 2) i) : regs[i] = v[i] :=
    (atCall.live i hi h).trans (hraw i hi h)
  have sw (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__munmap.live 2) i) :
      word regs i hi = word v i hi := congrArg (Value.get 64) (same i hi h)
  have num : callNumber regs = Munmap.number := by
    change word regs 0 &&& 0xffffffff = 11
    rw [sw 0 (by decide) (by decide), h0]; rfl
  have rawOk : MunmapRaw c.args (callArguments regs) := by
    change (⟨word regs 7, word regs 6⟩ : Munmap.Arguments) = munmapArgs c.args
    rw [sw 7 (by decide) (by decide), sw 6 (by decide) (by decide), h7, h6]; rfl
  obtain ⟨bk, hbk⟩ := kept.1
  have cur₂ : m₂.current = some tid := by rw [hbk]; exact cur
  have ready₂ : Musl.CallsReady m₂ := by
    have r := w.ready
    rw [hbk]; exact ⟨r.quiet, ⟨r.kvm.files, r.kvm.vms⟩, r.noHandler⟩
  obtain ⟨ycur, yspace, yback, yready, task, -, ycurTask⟩ :=
    callFacts atCall.ready atCall.phase cur₂ ready₂
  have sp₂ : m₂.currentSpace? = c.mem.currentSpace? := by rw [hbk]; rfl
  obtain ⟨sp, hsp⟩ := pre.space
  have ys : y.machine.external.currentSpace? = some sp := yspace.trans (sp₂.trans hsp)
  have valid : Basic.Space.RegionsOk sp := pre.valid sp hsp
  have cover : ∀ x, MmapKept c.args c.mem x → Basic.Space.Outside
      ((Munmap.Arguments.decode (callArguments regs)).address.toNat / BackingStore.pageSize)
      (Range.pageCount (Munmap.Arguments.decode (callArguments regs)).length) x := by
    rw [rawOk]; exact pre.outside
  have codeOut : ∀ b ∈ image.code, Basic.Space.Outside
      ((Munmap.Arguments.decode (callArguments regs)).address.toNat / BackingStore.pageSize)
      (Range.pageCount (Munmap.Arguments.decode (callArguments regs)).length) b.1.toNat :=
    fun b hb => cover _ (.inl ⟨b, hb, rfl⟩)
  have untagged : Munmap.validOnlyUntagged (.decode (callArguments regs)) = false := by
    rw [rawOk]; exact pre.untagged
  have actualSpace : Memory.space y.machine.external = sp := by simp [Memory.space, ys]
  subst sp
  let sp := Memory.space y.machine.external
  let R := fun value k' => MunmapOutcome y.machine.external (callArguments regs) value k'
  have hexec : ∀ answers, (∃ err, Syscalls.execute y.machine.external Munmap.number
      (callArguments regs) answers profileCpu = .error (.input err)) ∨ ∃ value k', R value k' ∧
      Syscalls.execute y.machine.external Munmap.number (callArguments regs) answers profileCpu =
        .ok ⟨.returns value, k', []⟩ := by
    intro answers
    rcases execute_every_untagged y.machine.external task sp (callArguments regs) profileCpu ycurTask ys
      yready.kvm untagged answers with err | ⟨ch, hok⟩
    · exact .inl err
    · exact .inr ⟨_, _, ⟨task, ch, ycurTask, rfl, rfl⟩, hok⟩
  have facts (value : BitVec 64) (k' : KernelData) (hR : R value k') :=
    uoutcome_facts hR ycur ys valid codeOut
  have hb : (Fn.__munmap.ir place___munmap).blocks 3 = some (Fn.__munmap.b3 place___munmap) := rfl
  have haddr : image.blockAddr "__munmap" 3 = some 0x408423 :=
    Image.blockAddr_of_entry entry___munmap 3
  have hhandler := yready.noHandler tid 0x408423
  refine ⟨replyEvery_space atCall.agrees atCall.pending atCall.alone R yready.quiet num hexec
    (fun value k' hR => (facts value k' hR).1) (fun _ _ hR => hR.noRestart)
    (fun value k' hR => Nat.le_of_eq (facts value k' hR).2.1)
    ⟨_, _, _, ⟨task, .released, ycurTask, rfl, rfl⟩,
      execute_choice y.machine.external task sp (callArguments regs) profileCpu ycurTask ys yready.kvm
        untagged .released⟩ func___munmap hb haddr hhandler, ?_⟩
  intro answers z u step running
  rcases hexec answers with ⟨err, hrej⟩ | ⟨value, k', hR, hok⟩
  · rw [atCall.pending.reply_input yready.quiet (by rw [num]; exact hrej)] at step
    cases step
  obtain ⟨scope, z', regsRet, returned⟩ := reply_space_ok atCall.agrees atCall.pending yready.quiet
    num hok hR.noRestart (facts value k' hR).1 func___munmap hb haddr hhandler
  rw [returned.step] at step
  cases step
  rw [← returned.running.thread_eq running]
  have sc (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__munmap.live 2) i) (n0 : i ≠ 0)
      (n1 : i ≠ 1) (n11 : i ≠ 11) : scope[i] = v[i] :=
    (regsRet.2 i hi n0 n1 n11).trans (same i hi h)
  have s4 : word scope 4 = fbase c.args + 40 :=
    (congrArg (Value.get 64) (sc 4 (by decide) (by decide) (by decide) (by decide) (by decide))).trans h4
  have srest : URest c.args scope := rest.trans (URest.of_eqs
    (sc 12 (by decide) (by decide) (by decide) (by decide) (by decide))
    (sc 13 (by decide) (by decide) (by decide) (by decide) (by decide))
    (sc 14 (by decide) (by decide) (by decide) (by decide) (by decide))
    (sc 15 (by decide) (by decide) (by decide) (by decide) (by decide))
    (sc 39 (by decide) (by decide) (by decide) (by decide) (by decide))
    (sc 53 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have s53 : word scope 53 = word c.args 53 := congrArg Prod.fst srest.2.2.2.2
  have s0 : word scope 0 = value := congrArg (Value.get 64) regsRet.1
  obtain ⟨sret, -, eview⟩ := facts value k' hR
  have kcur : k'.current = some tid := sret.current.trans ycur
  obtain ⟨zspace, zback⟩ := PhaseChanged.memory returned.store kcur
  have view : View m₂ z.machine.external (UKeeps c.args) := by
    have v1 : View m₂ y.machine.external (UKeeps c.args) := View.of_eq yspace yback
    have v2 : View y.machine.external k' (UKeeps c.args) := by rw [rawOk] at eview; exact eview
    exact (v1.trans v2).trans (View.of_eq zspace zback)
  have hmap : MapsOn c.mem z.machine.external (UKeeps c.args) :=
    (MapsOn.of_space kept.space).trans view.maps
  have top : c.rsp = fbase c.args + BitVec.ofNat 64 64 := (BitVec.sub_add_cancel _ _).symm
  have t := top64 w
  have lo := fbase_low w
  have e0 : fbase c.args + BitVec.ofNat 64 0 = fbase c.args := BitVec.add_zero _
  have far {a : BitVec 64} {n : Nat} (h : Apart c.mem a n (fbase c.args) 64) :
      ∀ w' ∈ [(fbase c.args, 64)], Apart c.mem a n w'.1 w'.2 := by
    intro w' hw'; obtain rfl := List.mem_singleton.mp hw'; exact h
  have fa := w.fsApart
  change Apart c.mem (word c.args 53) 8 (fbase c.args) 72 at fa
  have r8 : (word c.args 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
  have fa64 : Apart c.mem (word c.args 53) 8 (fbase c.args) 64 :=
    fa.sub (by omega) (Nat.le_refl _) (by omega)
  have slot : Musl.errnoSlot z.machine.external (word c.args 53) = Musl.errnoSlotOf c.args c.mem := by
    unfold Musl.errnoSlot Musl.errnoSlotOf Musl.errnoSlot
    rw [view.load w.fs.1 (coverFs64 pre.outside), kept.load w.fs.1 (far fa64)]; rfl
  have retAp : Apart c.mem c.rsp 8 (fbase c.args) 64 := by
    have h := frameApart w (a := 64) (b := 0) (n := 8) (n' := 64) (by decide) (by decide) (by decide)
    rw [e0] at h; rw [top]; exact h
  have cvRet : Covers (UKeeps c.args) c.rsp 8 := by rw [top]; exact coverFrame w pre.outside (by decide)
  have tag : memLoad z.machine.external c.rsp 64 = c.ret := by
    rw [view.load w.ret.1 cvRet, kept.load w.ret.1 (far retAp)]; rfl
  have val48 : memLoad z.machine.external (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3 := by
    rw [view.load (frameWR w (a := 48) (n := 8) (by decide)).2.1 (coverFrame w pre.outside (by decide)), p48]
  have val56 : memLoad z.machine.external (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 5 := by
    rw [view.load (frameWR w (a := 56) (n := 8) (by decide)).2.1 (coverFrame w pre.outside (by decide)), p56]
  obtain ⟨o, path, ret, rax, footprint, errno, good⟩ :=
    ureply w pre.outside hmap slot val48 val56 tag s4 srest s53
  have entry3 : Thread.enter image "__munmap" 3 scope z.machine.external [] =
      some (uBlock 3 Fn.__munmap.b3 scope z.machine.external []) := by rw [Thread.enter_of_func func___munmap]; rfl
  have dir := Stdio.Direction.exec path.exec (show Stdio.Direction.Start scope[22] _ from
    ⟨"__munmap",3,scope,z.machine.external,[],by decide,trivial,rfl,entry3⟩)
  have outputDF := dir.trans ((sc 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans flag)
  have obsEq : acc ++ obs y.machine (.reply answers) =
      acc ++ callsObserved obs [(y.machine, .reply answers)] := by simp [callsObserved]
  rw [obsEq]
  refine tail_returned (t := uBlock 3 Fn.__munmap.b3 scope z.machine.external []) path rfl
    (fun loc => loc "__munmap" _ 3 _ func___munmap hb) ?_ (fun out k file opened st deadline time hf ht hd h =>
      ⟨upost_kept out k file opened st deadline time hf ht hd h.1,h.2⟩)
  refine ⟨?_,outputDF⟩
  have f32 := fbase_add w (a := 32) (by decide)
  have f16 := fbase_add w (a := 16) (by decide)
  have f0 := fbase_add w (a := 0) (by decide)
  refine ⟨tid, y.machine, .reply answers, value, k', cur, rfl, ?_, ⟨m₂, k₀, kept, atCall.ready, atCall.phase⟩,
    ⟨callArguments regs, rawOk, ?_, answers, rfl, hok⟩, ⟨callArguments regs, rawOk, hR⟩, ret, ?_, ?_, ?_, ?inR⟩
  case inR =>
    obtain ⟨task'', ph, found, -, -, hz⟩ := returned.store
    refine ⟨task'', ph, _, found, ?_, ⟨o.store, by rw [← hz]; exact footprint, .refl _⟩⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · refine ⟨_, List.mem_cons_self, ?_⟩
      change (fbase c.args).toNat ≤ (fbase c.args + BitVec.ofNat 64 32).toNat ∧
        (fbase c.args + BitVec.ofNat 64 32).toNat + 8 ≤ (fbase c.args).toNat + 64
      omega
    · refine ⟨_, List.mem_cons_self, ?_⟩
      change (fbase c.args).toNat ≤ (fbase c.args + BitVec.ofNat 64 16).toNat ∧
        (fbase c.args + BitVec.ofNat 64 16).toNat + 8 ≤ (fbase c.args).toNat + 64
      omega
    · refine ⟨_, List.mem_cons_self, ?_⟩
      change (fbase c.args).toNat ≤ (fbase c.args + BitVec.ofNat 64 0).toNat ∧
        (fbase c.args + BitVec.ofNat 64 0).toNat + 8 ≤ (fbase c.args).toNat + 64
      omega
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_refl _, Nat.le_refl _⟩
  · refine Musl.wrapper_before_call ⟨kept.1, fun a low apart => kept.load low (fun w' hw' => ?_)⟩
      atCall.ready atCall.phase cur₂
    obtain rfl := List.mem_singleton.mp hw'
    exact apart _ List.mem_cons_self
  · rw [← num]; exact atCall.pending.madeCall
  · rw [rax, s0]
  · intro bad; rw [← s0] at bad; have e := errno bad; rw [s0] at e; exact e
  · refine Musl.wrapper_after_call returned.store (.refl _) ⟨footprint.1, fun a alow apart => ?_⟩ kcur
    have fr := apart _ List.mem_cons_self
    change Apart z.machine.external a 8 (fbase c.args) 64 at fr
    by_cases bad : Musl.ErrorResult (word scope 0)
    · refine footprint.load alow (fun r hr => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · dsimp only; exact fr.sub lo (by omega) (by omega)
      · dsimp only; exact fr.sub lo (by omega) (by omega)
      · dsimp only; exact fr.sub lo (by omega) (by omega)
      · rw [s0] at bad
        exact apart _ (List.mem_cons_of_mem _ (by
          simp only [Musl.errnoWrites, bad, ↓reduceIte, List.mem_singleton]))
    · rw [good bad]
      exact (KeptBytes.store z.machine.external _ upc12).load alow
        (fun r hr => by obtain rfl := List.mem_singleton.mp hr; dsimp only; exact fr.sub lo (by omega) (by omega))

/-- **`__munmap` satisfies its contract through the kernel.** -/
theorem munmap_df_satisfies : SatisfiesCalls image "__munmap" munmapDFSpec := by
  intro limit
  refine ⟨12 + (24 + 2), ?_⟩
  rintro c args m - pre s
  obtain ⟨rfl, rfl⟩ := pre.holds
  have entered : Thread.enterFn image "__munmap" c.args c.mem s =
      some (uBlock 0 Fn.__munmap.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func func___munmap]; rfl
  refine ⟨_, entered, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  obtain ⟨n, v, m₂, hn, path, kept, p56, p48, h0, h7, h6, h4, rest⟩ := pre_path c pre.entry []
  have entry0 : Thread.enterFn image "__munmap" c.args c.mem [] = some (uBlock 0 Fn.__munmap.b0 c.args c.mem []) := by
    rw [Thread.enterFn_of_func func___munmap]; rfl
  have keptRegs := Stdio.Direction.steps (show StepsLe image 12 _ _ from ⟨n,hn,path⟩)
    (Stdio.Direction.startFn (s := []) (by decide) trivial entry0)
  have flag : v[22] = c.args[22] := keptRegs.2.2.choose_spec.1
  have under : StepsN image n (uBlock 0 Fn.__munmap.b0 c.args c.mem s) (uBlock 2 Fn.__munmap.b2 v m₂ s) := path.append s
  refine (CallsInvariant.steps (b := 24 + 2) (fun loc => loc.enterFn entered) under ?_).mono
    (by omega)
  apply CallsInvariant.inlineSyscall usite
    (fun raw => ∀ i (hi : i < Reg.count), Live (Fn.__munmap.live 2) i → raw[i] = v[i])
  · intro k _
    obtain ⟨raw, step, live⟩ := b2_kernel v k s
    exact ⟨raw, live, step⟩
  · intro raw hraw y regs k atCall
    exact upending_df pre taskEntry.current kept p56 p48 h0 h7 h6 h4 rest flag hraw atCall

/-- The original wrapper interface follows by projecting away the direction-flag guarantee. -/
theorem munmap_satisfies : SatisfiesCalls image "__munmap" munmapSpec := by
  intro lim
  obtain ⟨budget,body⟩ := munmap_df_satisfies lim
  refine ⟨budget,fun c v m small pre stack => ?_⟩
  obtain ⟨t,ent,run⟩ := body c v m small pre stack
  refine ⟨t,ent,fun K L tid cur alone α obs acc => ?_⟩
  apply Calls.mapEnd (run K L tid cur alone α obs acc)
  intro observed u end_
  rcases end_ with ⟨F,o,rs,found,last,frames,what,post,log⟩ | stop
  · exact CallsEnd.of_returnThread ⟨F,found,last,frames,what⟩ post.1 log
  · exact .inr stop

end ProvableZdr.Llama2c.Musl.Mman.Unmap
