import ProvableZdr.Llama2c.Musl.Mman.Direction
import ProvableZdr.Llama2c.Musl.Mman.Mprotect
import ProvableZdr.Llama2c.Img.Evals222
import ProvableZdr.Llama2c.Img.Evals223
import X86Proofs.Refine.Lemma.Norm
import ProvableZdr.Llama2c.Musl.Mman.Errno

/-!
# musl's `__mmap`, through the kernel (anonymous mappings)

musl 1.2.6's `__mmap(start, len, prot, flags, fd, off)` (`src/mman/mmap.c`): `EINVAL` for an
unaligned offset, `ENOMEM` for a length from `PTRDIFF_MAX`, `__vm_wait()` for `MAP_FIXED`, the
raw `mmap` syscall, `-EPERM` turned into `-ENOMEM` for a non-fixed anonymous call at address 0,
and a tail call of `__syscall_ret`. Its lift in `runq` (`0x408308`) is 16 blocks; `__vm_wait` is a
bare `ret` in this single-threaded binary.

**Contract (`mmapSpec`, `SatisfiesCalls`)**, for the anonymous private calls the heap makes
(`MAP_PRIVATE|MAP_ANONYMOUS`, with or without `MAP_FIXED`), with an aligned offset: a length from
`PTRDIFF_MAX` is refused in user space (`MmapRefused`: -1, `errno = ENOMEM`, no call); otherwise, for
every reply, the one call made is
`mmap(start, len, prot, flags, fd, off)` from the entry's kernel data with the frame written
(`CallsKeptApart`, `CallReplied`); its result and kernel data are an `mmap` effect of lean-x86's
(`MmapOutcome`, R3's `mmapAnon_every`); `__mmap` returns the fixed-up result or -1 with `errno` set.
-/

namespace ProvableZdr.Llama2c.Musl.Mman

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Basic.Space (SpaceReturn reply_space_ok replyEvery_space mmap_effect_keep mmapAnon_every
  mmapAnon_some AnonFlags)

/-! ## The effect of an anonymous `mmap` on the address space -/

theorem outside_of_unmapped {sp : AddressSpace} {start count x : Nat}
    (un : sp.Unmapped start count) {mp : AddressSpace.Mapping} (hm : sp.mappingAt? x = some mp) :
    Basic.Space.Outside start count x := by
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at hm
  cases hd : sp.pages.get? (x / BackingStore.pageSize) with
  | none => rw [hd] at hm; cases hm
  | some d =>
    rw [hd] at hm
    cases hr : sp.region? (x / BackingStore.pageSize) with
    | none => simp [hr] at hm
    | some e =>
      obtain ⟨mem, lo, hi⟩ := LinuxUserProofs.Memory.Regions.region?_eq_some sp _ e hr
      have := List.all_eq_true.mp un e mem
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      unfold Basic.Space.Outside
      omega

section Effect

open LinuxUserProofs.Memory.Regions

variable {k : KernelData} {t : Task} {sp : AddressSpace}
  (cur : k.currentTask? = some t) (found : k.space? t.space = some sp) (valid : Basic.Space.RegionsOk sp)
include cur found valid

/-- **An anonymous `mmap` effect keeps every mapped byte** outside a `MAP_FIXED` range, and every
allocated backing page, and the caller's address space. -/
theorem mmap_effect_maps (a : Mmap.Arguments) (flags : a.flags = 0x22 ∨ a.flags = 0x32)
    (choice : Mmap.Choice sp k.placementFloor a (.ofAnonymous a)) :
    (∀ x, (∃ mp, sp.mappingAt? x = some mp) →
      (a.flags = 0x32 → Basic.Space.Outside (a.addressHint.toNat / BackingStore.pageSize)
        (Range.pageCount a.length) x) →
      (Memory.space (Mmap.effect k t.space sp a choice).kernel).mappingAt? x =
        (Memory.space k).mappingAt? x) ∧
    (∀ p, p < k.backing.nextPage → ∀ off, off < BackingStore.pageSize →
      (Mmap.effect k t.space sp a choice).kernel.backing.read p off = k.backing.read p off) ∧
    ∃ sp', (Mmap.effect k t.space sp a choice).kernel.space? t.space = some sp' := by
  have fixed : a.replaces = true → a.flags = 0x32 := by
    rcases flags with h | h <;> simp [Mmap.Arguments.replaces, Mmap.Arguments.hasFlag,
      Mmap.Arguments.MAP_FIXED, h]
  unfold Mmap.effect
  split
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, sp, found⟩
  cases choice with
  | failed err =>
    simp only [Mmap.Choice.resolve, Syscalls.Effect.returning]
    split
    · have f := Basic.Space.splitRange cur found (a.addressHint.toNat / BackingStore.pageSize)
        (Range.pageCount a.length) (valid).2
      exact ⟨fun x _ _ => f.mappings x trivial, f.backing, _, modify_space_some found _⟩
    · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, sp, found⟩
  | failedAfterUnmap err replaces =>
    simp only [Mmap.Choice.resolve]
    split
    · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, sp, found⟩
    · have f := Basic.Space.unmap cur found valid (a.addressHint.toNat / BackingStore.pageSize)
        (Range.pageCount a.length)
      exact ⟨fun x _ hx => f.mappings x (hx (fixed replaces)), f.backing, _,
        modify_space_some found _⟩
  | allocated addr =>
    simp only [Mmap.Choice.resolve]
    split
    · exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, sp, found⟩
    · rename_i hv
      have ty : (if a.mappingType == Mmap.Arguments.MAP_SHARED then
          AddressSpace.BackingKind.sharedAnonymous else .privateAnonymous) = .privateAnonymous := by
        rcases flags with h | h <;> simp [Mmap.Arguments.mappingType, Mmap.Arguments.MAP_TYPE,
          Mmap.Arguments.MAP_SHARED, h]
      have down : a.hasFlag Mmap.Arguments.MAP_GROWSDOWN = false := by
        rcases flags with h | h <;> simp [Mmap.Arguments.hasFlag, Mmap.Arguments.MAP_GROWSDOWN, h]
      simp only [Mmap.install, Syscalls.Effect.returning, ty, down]
      have f := Basic.Space.fresh cur found valid (addr.val / BackingStore.pageSize)
        (Range.pageCount a.length) a.permissions
      have post := Musl.InitTls.mapFresh_current cur found (addr.val / BackingStore.pageSize)
        (Range.pageCount a.length) a.permissions
      refine ⟨fun x mapped hx => f.mappings x ?_, f.backing, ?_⟩
      · obtain ⟨mp, hmp⟩ := mapped
        have cand := addr.property
        unfold Mmap.Arguments.Candidate at cand
        by_cases hf : a.fixed = true
        · rw [if_pos hf] at cand
          have h32 : a.flags = 0x32 := by
            rcases flags with h | h
            · simp [Mmap.Arguments.fixed, Mmap.Arguments.hasFlag, Mmap.Arguments.MAP_FIXED,
                Mmap.Arguments.MAP_FIXED_NOREPLACE, h] at hf
            · exact h
          rw [cand]; exact hx h32
        · rw [if_neg hf] at cand
          have placed : Mmap.validatePlacement sp k.capMmapFloor a addr.val = none := by
            unfold Mmap.validate at hv
            split at hv
            · cases hv
            · assumption
          unfold Mmap.validatePlacement at placed
          split at placed
          · cases placed
          rename_i hlen
          split at placed
          · cases placed
          rename_i hlim
          have pos : 0 < Range.byteLength a.length := by
            unfold Range.byteLength Range.pageCount BackingStore.pageCount
            simp only [beq_iff_eq] at hlen
            have : a.length.toNat ≠ 0 := fun h => hlen (BitVec.eq_of_toNat_eq h)
            unfold BackingStore.pageSize; omega
          have le : Range.byteLength a.length ≤ a.addressLimit := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt] at hlim; omega
          rw [if_pos ⟨pos, le⟩] at cand
          exact outside_of_unmapped cand.2.2.2 hmp
      · have ct : (k.mapFreshPages t.space (addr.val / BackingStore.pageSize)
            (Range.pageCount a.length) a.permissions .privateAnonymous false).currentTask? =
            some t := by
          have c' := cur
          unfold KernelData.currentTask? KernelData.task? at c' ⊢
          rw [post.2.2.1, post.2.2.2]; exact c'
        have sel := post.1
        simp only [KernelData.currentSpace?, ct, Option.bind_some] at sel
        exact ⟨_, sel⟩

end Effect

/-! ## The call -/

/-- The bytes `__mmap` and its callees write below RSP: two pushes, its frame (40), `__vm_wait`'s
return address; `__syscall_ret`, tail-called at the entry's RSP, writes inside them. -/
abbrev mmapDepth : Nat := 64

/-- `mmap`'s arguments from `__mmap(start, len, prot, flags, fd, off)`'s registers. -/
def mmapArgs (args : Regs) : Mmap.Arguments where
  addressHint := word args 7
  length := word args 6
  protection := ((word args 2).setWidth 32).signExtend 64
  flags := ((word args 1).setWidth 32).signExtend 64
  descriptor := ((word args 8).setWidth 32).signExtend 64
  offset := word args 9

/-- The raw arguments of the call `__mmap` makes. -/
def MmapRaw (args : Regs) (raw : RawArguments) : Prop :=
  Mmap.Arguments.decode raw = mmapArgs args

/-- **What a returned anonymous `mmap` leaves**: the result and kernel data of an `mmap` effect of
lean-x86's, for the current task's address space and some reply. -/
def MmapOutcome (k : KernelData) (raw : RawArguments) (value : BitVec 64) (k' : KernelData) :
    Prop :=
  ∃ task sp, k.currentTask? = some task ∧ k.currentSpace? = some sp ∧
    ∃ choice : Mmap.Choice sp k.placementFloor (.decode raw) (.ofAnonymous (.decode raw)),
      value = (Mmap.effect k task.space sp (.decode raw) choice).value ∧
      k' = (Mmap.effect k task.space sp (.decode raw) choice).kernel

private theorem fixedAddress_restart {a : Mmap.Arguments} {addr : Nat} {e : Errno}
    (address : a.fixed = true → addr = a.addressHint.toNat)
    (hint : a.fixed = true → Errno.restartCode? a.addressHint = none)
    (encoded : a.fixedAddressError? addr = some e) : Errno.restartCode? e.result = none := by
  unfold Mmap.Arguments.fixedAddressError? at encoded
  split at encoded
  next fixed =>
    split at encoded
    next bounds =>
      cases encoded
      have eq : Errno.result ⟨2^64-addr,bounds⟩ = a.addressHint := by
        apply BitVec.eq_of_toNat_eq
        rw [Syscalls.Errno.result_toNat]
        change 2^64 - (2^64-addr) = a.addressHint.toNat
        rw [address fixed]
        have := a.addressHint.isLt
        omega
      rw [eq]
      exact hint fixed
    · contradiction
  · contradiction

private theorem mmap_validate_restart (sp : AddressSpace) (capFloor : Nat) (a : Mmap.Arguments)
    (addr : Nat) (address : a.fixed = true → addr = a.addressHint.toNat)
    (hint : a.fixed = true → Errno.restartCode? a.addressHint = none) :
    match Mmap.validate sp capFloor a addr with
    | some e => Errno.restartCode? e.result = none
    | none => Errno.restartCode? (BitVec.ofNat 64 addr) = none := by
  have place : match Mmap.validatePlacement sp capFloor a addr with
      | some e => Errno.restartCode? e.result = none
      | none => Errno.restartCode? (BitVec.ofNat 64 addr) = none := by
    by_cases zero : (a.length == 0) = true
    · simp only [Mmap.validatePlacement, zero, ↓reduceIte]; decide
    by_cases large : Range.byteLength a.length > a.addressLimit
    · simp only [Mmap.validatePlacement, zero, large, Bool.false_eq_true, ↓reduceIte]; decide
    cases enc : a.fixedAddressError? addr with
    | some e =>
      simpa only [Mmap.validatePlacement,zero,large,enc,Option.filter_some,Bool.false_eq_true, ↓reduceIte] using
        fixedAddress_restart address hint enc
    | none =>
      by_cases high : addr + Range.byteLength a.length > Range.taskSize
      · simp only [Mmap.validatePlacement,zero,large,enc,Option.filter_none,high,Bool.false_eq_true, ↓reduceIte]; decide
      by_cases misaligned : (addr % BackingStore.pageSize != 0) = true
      · simp only [Mmap.validatePlacement,zero,large,enc,Option.filter_none,high,misaligned,Bool.false_eq_true, ↓reduceIte]; decide
      by_cases floor : addr < capFloor
      · simp only [Mmap.validatePlacement,zero,large,enc,Option.filter_none,high,misaligned,floor,Bool.false_eq_true, ↓reduceIte]; decide
      by_cases occupied : (a.hasFlag Mmap.Arguments.MAP_FIXED_NOREPLACE &&
        !decide (sp.Unmapped (addr / BackingStore.pageSize) (Range.pageCount a.length))) = true
      · simp only [Mmap.validatePlacement,zero,large,enc,Option.filter_none,high,misaligned,floor,occupied,Bool.false_eq_true, ↓reduceIte]; decide
      simp only [Mmap.validatePlacement,zero,large,enc,Option.filter_none,high,misaligned,floor,occupied,Bool.false_eq_true, ↓reduceIte]
      apply restartCode?_eq_none_of_lt
      have bound : Range.taskSize < 2^64-516 := by decide
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  unfold Mmap.validate
  cases hp : Mmap.validatePlacement sp capFloor a addr with
  | some err => simpa only [hp] using place
  | none =>
    simp only [hp] at place
    by_cases typ : (a.mappingType != Mmap.Arguments.MAP_PRIVATE && a.mappingType != Mmap.Arguments.MAP_SHARED) = true
    · simp only [typ,↓reduceIte]; decide
    by_cases grows : (a.mappingType == Mmap.Arguments.MAP_SHARED && a.hasFlag Mmap.Arguments.MAP_GROWSDOWN) = true
    · simp only [typ,grows,Bool.false_eq_true, ↓reduceIte]; decide
    simpa only [typ,grows,Bool.false_eq_true, ↓reduceIte] using place

/-- A placement that passes with the capability floor passes without it. -/
private theorem validatePlacement_zero {sp : AddressSpace} {capFloor : Nat} {a : Mmap.Arguments}
    {addr : Nat} {keeps : Bool} (h : Mmap.validatePlacement sp capFloor a addr keeps = none) :
    Mmap.validatePlacement sp 0 a addr keeps = none := by
  unfold Mmap.validatePlacement at h ⊢
  by_cases c1 : (a.length == 0) = true
  · simp only [c1, ↓reduceIte] at h; cases h
  simp only [c1, ↓reduceIte, Bool.false_eq_true] at h ⊢
  by_cases c2 : Range.byteLength a.length > a.addressLimit
  · simp only [c2, ↓reduceIte] at h; cases h
  simp only [c2, ↓reduceIte] at h ⊢
  cases c3 : (a.fixedAddressError? addr).filter (fun _ => keeps) with
  | some e => simp only [c3] at h; cases h
  | none =>
  simp only [c3] at h ⊢
  by_cases c4 : addr + Range.byteLength a.length > Range.taskSize
  · simp only [c4, ↓reduceIte] at h; cases h
  simp only [c4, ↓reduceIte] at h ⊢
  by_cases c5 : (addr % BackingStore.pageSize != 0) = true
  · simp only [c5, ↓reduceIte] at h; cases h
  simp only [c5, ↓reduceIte, Nat.not_lt_zero, Bool.false_eq_true] at h ⊢
  by_cases c6 : addr < capFloor
  · simp only [c6, ↓reduceIte] at h; cases h
  simpa only [c6, ↓reduceIte] using h

private theorem mmap_effect_restart {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    {a : Mmap.Arguments}
    (flags : a.flags = 0x22 ∨ a.flags = 0x32)
    (fixedHint : a.flags = 0x32 → Errno.restartCode? a.addressHint = none)
    (ch : Mmap.Choice sp k.placementFloor a (.ofAnonymous a)) :
    Errno.restartCode? (Mmap.effect k id sp a ch).value = none := by
  have privateForm : Mmap.Form.ofAnonymous a = .anonymousPrivate := by
    rcases flags with h | h <;> simp only [Mmap.Form.ofAnonymous, Mmap.Arguments.mappingType,h] <;> rfl
  have hint (fixed : a.fixed = true) : Errno.restartCode? a.addressHint = none := by
    rcases flags with h | h
    · simp only [Mmap.Arguments.fixed, Mmap.Arguments.hasFlag,h] at fixed
      exact False.elim ((by decide : ¬(((0x22 : BitVec 64) &&& Mmap.Arguments.MAP_FIXED != 0) ||
        ((0x22 : BitVec 64) &&& Mmap.Arguments.MAP_FIXED_NOREPLACE != 0)) = true) fixed)
    · exact fixedHint h
  unfold Mmap.effect
  split
  · exact (by decide : Errno.restartCode? Errno.EINVAL.result = none)
  next offset =>
    cases ch with
    | failed e allowed =>
      change Errno.restartCode? e.result = none
      have listed : ([Errno.ENOMEM, .EINVAL, .EPERM, .EACCES].contains e) = true := by
        simpa only [Mmap.Form.mayFailWith, privateForm, Mmap.Form.admitsRestart, Mmap.Form.failureErrnos?,
          Mmap.listedOrNotYet, offset, Bool.true_and, Bool.or_false] using allowed
      exact not_restart_of (P := fun c => [Errno.ENOMEM, .EINVAL, .EPERM, .EACCES].contains c = true) listed (by decide)
    | allocated dest =>
      have address (hf : a.fixed = true) : dest.val = a.addressHint.toNat := by
        simpa only [Mmap.Arguments.Candidate,hf,↓reduceIte] using dest.property
      have result := mmap_validate_restart sp k.capMmapFloor a dest.val address hint
      simp only [Mmap.Choice.resolve]
      cases hv : Mmap.validate sp k.capMmapFloor a dest.val with
      | none => simpa only [hv, Mmap.install, Effect.returning] using result
      | some err => simpa only [hv, Mmap.install, Effect.returning] using result
    | failedAfterUnmap e _ allowed =>
      have result := mmap_validate_restart sp k.capMmapFloor a a.addressHint.toNat (fun _ => rfl) hint
      simp only [Mmap.Choice.resolve]
      cases hv : Mmap.validate sp k.capMmapFloor a a.addressHint.toNat with
      | some err => simpa only [hv, Mmap.install, Effect.returning] using result
      | none =>
        have place : Mmap.validatePlacement sp 0 a a.addressHint.toNat = none := by
          unfold Mmap.validate at hv
          cases hp : Mmap.validatePlacement sp k.capMmapFloor a a.addressHint.toNat
          · exact validatePlacement_zero hp
          · simp only [hp] at hv; cases hv
        have listed : [Errno.ENOMEM].contains e = true := by
          simpa only [Mmap.Form.mayFailAfterUnmapWith, privateForm, Mmap.Form.preUnmapRefused,
            Mmap.Form.admitsRestart, Mmap.Form.failureErrnosAfterUnmap?, Mmap.listedOrNotYet, place,
            Option.isSome_none, offset, Bool.false_or, Bool.true_and, Bool.or_false] using allowed
        change Errno.restartCode? e.result = none
        exact not_restart_of (P := fun c => [Errno.ENOMEM].contains c = true) listed (by decide)

private theorem MmapOutcome.noRestart {k raw value k'} (h : MmapOutcome k raw value k')
    (flags : (Mmap.Arguments.decode raw).flags = 0x22 ∨ (Mmap.Arguments.decode raw).flags = 0x32)
    (hint : (Mmap.Arguments.decode raw).flags = 0x32 →
      Errno.restartCode? (Mmap.Arguments.decode raw).addressHint = none) :
    Errno.restartCode? value = none := by
  obtain ⟨task, sp, _, _, choice, rfl, rfl⟩ := h
  exact mmap_effect_restart flags hint choice

/-- musl's fix-up of a wrong `EPERM`: `-ENOMEM` for a non-fixed anonymous call at address 0. -/
def mmapFix (args : Regs) (value : BitVec 64) : BitVec 64 :=
  if value = -1 ∧ word args 7 = 0 ∧ (word args 1).setWidth 32 &&& 0x30 = 0x20 then -12 else value

/-- The bytes a `MAP_FIXED` range must miss: the Img.code, the stack window, FS's word and the `errno`
slot. -/
def MmapKept (args : Regs) (m : KernelData) (x : Nat) : Prop :=
  (∃ b ∈ image.code, b.1.toNat = x) ∨
    ((word args 4 - BitVec.ofNat 64 mmapDepth).toNat ≤ x ∧ x < (word args 4).toNat + 8) ∨
    ((word args 53).toNat ≤ x ∧ x < (word args 53).toNat + 8) ∨
    ((Musl.errnoSlotOf args m).toNat ≤ x ∧ x < (Musl.errnoSlotOf args m).toNat + 4)

/-- **`__mmap`'s precondition**, for the anonymous private calls the heap makes. -/
structure MmapPre (c : Call) (args : Regs) (m : KernelData) : Prop where
  holds : c.Holds args m
  entry : Musl.WrapperEntry image.code args m mmapDepth
  space : ∃ sp, m.currentSpace? = some sp
  valid : ∀ sp, m.currentSpace? = some sp → Basic.Space.RegionsOk sp
  /-- Every mapped byte's backing page is allocated (`Basic.Space.Allocated.mapped`). -/
  alloc : ∀ x p off, Memory.location (Memory.space m) x = some (p, off) → p < m.backing.nextPage
  flags : (mmapArgs args).flags = 0x22 ∨ (mmapArgs args).flags = 0x32
  offset : (word args 9).setWidth 32 &&& 0xfff = 0
  /-- Fixed placement decodes a high address as an errno before the range and alignment checks. -/
  fixedHint : (mmapArgs args).flags = 0x32 → Errno.restartCode? (mmapArgs args).addressHint = none
  fixedOutside : (mmapArgs args).flags = 0x32 → ∀ x, MmapKept args m x →
    Basic.Space.Outside ((word args 7).toNat / BackingStore.pageSize) (Range.pageCount (word args 6)) x

/-- **`__mmap`'s refusal of a length from `PTRDIFF_MAX`**: -1 and `errno = ENOMEM`, the frame and
the `errno` slot written, then timer expiries. -/
def MmapRefused (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  0x7ffffffffffffffe < word c.args 6 ∧ c.Returns o ∧ word o.values 0 = -1 ∧
    memLoad o.store (Musl.errnoSlotOf c.args c.mem) 32 = 12 ∧
    ∃ W, InRanges W [Musl.wrapperFrame c.args mmapDepth, (Musl.errnoSlotOf c.args c.mem, 4)] ∧
      StoredThen c.mem o.store W

/-- **`__mmap`'s contract through the kernel** (module docstring). -/
def mmapSpec : CallsSpec where
  Ctx := Call
  pre := MmapPre
  post c o rs := (∃ t s d value k', c.mem.current = some t ∧ rs = [(s, d)] ∧
    Musl.CallsKeptApart c.mem s.external t id [Musl.wrapperFrame c.args mmapDepth] ∧
    Musl.CallReplied s d Mmap.number (MmapRaw c.args) value k' ∧
    (∃ raw, MmapRaw c.args raw ∧ MmapOutcome s.external raw value k') ∧
    c.Returns o ∧
    word o.values 0 = (if Musl.ErrorResult (mmapFix c.args value) then -1 else mmapFix c.args value) ∧
    (Musl.ErrorResult (mmapFix c.args value) →
      memLoad o.store (Musl.errnoSlotOf c.args c.mem) 32 = (-(mmapFix c.args value)).setWidth 32) ∧
    Musl.CallsKeptApart k' o.store t id
      (Musl.wrapperFrame c.args mmapDepth ::
        Musl.errnoWrites (mmapFix c.args value) (Musl.errnoSlotOf c.args c.mem)) ∧
    (∃ m₄ k₀, KeptBytes c.mem m₄ [Musl.wrapperFrame c.args mmapDepth] ∧ TimersExpired m₄ k₀ ∧
      PhaseChanged k₀ s.external t) ∧
    (∃ task ph W, k'.task? t = some task ∧
      InRanges W [Musl.wrapperFrame c.args mmapDepth, (Musl.errnoSlotOf c.args c.mem, 4)] ∧
      StoredThen (k'.setTask t { task with phase := ph }) o.store W) ∧
    (∀ b ∈ image.code, ∃ mp, (Memory.space c.mem).mappingAt? b.1.toNat = some mp)) ∨
    (rs = [] ∧ MmapRefused c o)

/-- The mmap wrapper preserves DF on every return. -/
def mmapDFSpec : CallsSpec := withDirection mmapSpec (fun c => c.args[22])

/-! ## The lift -/

set_option maxRecDepth 8192 in
theorem entry___mmap : image.entry "__mmap" = some ⟨Fn.__mmap.fn, place___mmap⟩ :=
  Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__mmap.fn, place___mmap⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__mmap")) rfl

theorem func___mmap : image.func "__mmap" = some (Fn.__mmap.ir place___mmap) :=
  Image.func_of_entry entry___mmap

noncomputable abbrev mBlock (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__mmap", b, 0, ⟨v, body place___mmap, m⟩, s⟩

/-- Block 0: the two pushes, the frame, the offset test. -/
theorem m0_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w8 : Writable image.code m (word v 4 - 8) 8)
    (w16 : Writable image.code (memStore m (word v 4 - 8) (word v 12)) (word v 4 - 16) 8)
    (off : (word v 9).setWidth 32 &&& 0xfff = 0) :
    ∃ v', (mBlock 0 Fn.__mmap.b0 v m s).blockStep image =
        .next (mBlock 1 Fn.__mmap.b1 v'
          (memStore (memStore m (word v 4 - 8) (word v 12)) (word v 4 - 16) (word v 3)) s) ∧
      word v' 4 = word v 4 - 56 ∧ (∀ i (hi : i < Reg.count), i ≠ 4 → i ≠ 19 → v'[i] = v[i]) := by
  have off' : BitVec.setWidth 32 (Value.get 64 v[9]) &&& 4095 = 0 := off
  have zf : (!(testFlags (0 : BitVec 32)).ZF.getD false) = false := by decide
  have w8' : Writable image.code m (Value.get 64 v[4] - 8) 8 := w8
  have w16' : Writable image.code (memStore m (Value.get 64 v[4] - 8) (Value.get 64 v[12]))
      (Value.get 64 v[4] - 16) 8 := w16
  rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b0_eval]
  simp only [w8', w16', off', zf, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?step, ?rsp, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
      Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case rsp => rfl
  intro i hi n4 n19
  change i < 55 at hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-- Block 1: the length test. -/
theorem m1_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (len : word v 6 ≤ 0x7ffffffffffffffe) :
    ∃ v', (mBlock 1 Fn.__mmap.b1 v m s).blockStep image = .next (mBlock 2 Fn.__mmap.b2 v' m s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 16 → v'[i] = v[i]) := by
  have hcf : decide ((9223372036854775806 : BitVec 64).toNat < (Value.get 64 v[6]).toNat) = false := by
    have h : (Value.get 64 v[6]).toNat ≤ 9223372036854775806 := len
    have e : (9223372036854775806 : BitVec 64).toNat = 9223372036854775806 := rfl
    rw [e, decide_eq_false_iff_not]; omega
  rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b1_eval]
  simp only [X86Proofs.Refine.cmpSpec_CF, hcf, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
      Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  intro i hi n0 n16
  change i < 55 at hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-- Block 2: `start` and `flags` kept in R12 and EBX, and the `MAP_FIXED` test. -/
theorem m2_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (mBlock 2 Fn.__mmap.b2 v m s).blockStep image =
        .next (if ((word v 1).setWidth 8 &&& 0x10) = 0 then mBlock 3 Fn.__mmap.b3 v' m s
          else mBlock 14 Fn.__mmap.b14 v' m s) ∧
      word v' 12 = word v 7 ∧ word v' 3 = ((word v 1).setWidth 32).setWidth 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 3 → i ≠ 12 → i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b2_eval]
  simp only [X86Proofs.Refine.testFlags_ZF]
  by_cases h : BitVec.setWidth 8 (Value.get 64 v[1]) &&& 16 = 0
  · have h' : BitVec.setWidth 8 (word v 1) &&& 16 = 0 := h
    simp only [h, h', beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?r12, ?r3, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
        Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    case r12 => rfl
    case r3 => rfl
    intro i hi n3 n12 n19
    change i < 55 at hi
    iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)
  · have h' : ¬BitVec.setWidth 8 (word v 1) &&& 16 = 0 := h
    have hb : (!(BitVec.setWidth 8 (Value.get 64 v[1]) &&& 16 == 0)) = true := by simpa using h
    simp only [hb, h', ↓reduceIte]
    refine ⟨?_, ?step, ?r12, ?r3, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
        Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    case r12 => rfl
    case r3 => rfl
    intro i hi n3 n12 n19
    change i < 55 at hi
    iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-- Block 3: the call's arguments. -/
theorem m3_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (mBlock 3 Fn.__mmap.b3 v m s).blockStep image = .next (mBlock 4 Fn.__mmap.b4 v' m s) ∧
      word v' 0 = 9 ∧ word v' 7 = word v 12 ∧ word v' 6 = word v 6 ∧
      word v' 2 = ((word v 2).setWidth 32).signExtend 64 ∧
      word v' 10 = ((word v 3).setWidth 32).signExtend 64 ∧
      word v' 8 = ((word v 8).setWidth 32).signExtend 64 ∧ word v' 9 = word v 9 ∧
      v'[3] = v[3] ∧ v'[4] = v[4] ∧ v'[5] = v[5] ∧ v'[12] = v[12] ∧ v'[13] = v[13] ∧
      v'[14] = v[14] ∧ v'[15] = v[15] ∧ v'[39] = v[39] ∧ v'[53] = v[53] := by
  rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b3_eval]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
      Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Block 4: the `syscall`, with block 3's registers. -/
theorem m4_kernel (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ raw, (mBlock 4 Fn.__mmap.b4 v m s).step image =
        .kernel raw m (.block "__mmap" 4 5 s) ∧
      ∀ i (hi : i < Reg.count), Live (Fn.__mmap.live 4) i → raw[i] = v[i] := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.step_last (t := mBlock 4 Fn.__mmap.b4 v m s) func___mmap
      (by change ¬ 0 + 1 < (Fn.__mmap.counts 4).length; decide)]
    change Thread.transfer image _ _ _ ((Fn.__mmap.b4 place___mmap).eval _ v m) = _
    rw [Fn.__mmap.b4_eval]
    rfl
  intro i hi _
  change i < 55 at hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-! ## `__vm_wait`: a bare `ret` -/

/-- `__vm_wait`'s contract: it returns, the store as it was. -/
def vmWaitSpec : FnSpec KernelData where
  Ctx := Call
  pre c args m := c.Holds args m ∧ c.Returnable
  post c o := c.Returns o ∧ o.store = c.mem

set_option maxRecDepth 8192 in
theorem func___vm_wait : image.func "__vm_wait" = some (Fn.__vm_wait.ir place___vm_wait) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__vm_wait.fn, place___vm_wait⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__vm_wait")) rfl

theorem vmWait_within : SatisfiesWithin image "__vm_wait" vmWaitSpec (fun _ => 1) := by
  rintro c args m ⟨⟨rfl, rfl⟩, rd, low⟩
  have entered : Thread.enterFn image "__vm_wait" c.args c.mem [] =
      some ⟨"__vm_wait", 0, 0, ⟨c.args, Fn.__vm_wait.b0 place___vm_wait, c.mem⟩, []⟩ := by
    rw [Thread.enterFn_of_func func___vm_wait]; rfl
  have rd' : Readable c.mem (Value.get 64 c.args[4]) 8 := rd
  have low' : (memLoad c.mem (Value.get 64 c.args[4]) 64).toNat < Memory.userLimit := low
  have done_ : ∃ o, (⟨"__vm_wait", 0, 0, ⟨c.args, Fn.__vm_wait.b0 place___vm_wait, c.mem⟩, []⟩ :
      Thread KernelData).blockStep image = .done o ∧ c.Returns o ∧ o.store = c.mem := by
    rw [Thread.blockStep_enter func___vm_wait, Fn.__vm_wait.b0_eval]
    simp only [rd', low', and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    exact ⟨_, rfl, ⟨rfl, rfl, CalleeSavedKept.refl _⟩, rfl⟩
  obtain ⟨o, hdone, ret, store⟩ := done_
  exact ⟨_, o, entered, ExecWithin.doneAt func___vm_wait hdone
    (show (Fn.__vm_wait.counts 0).length ≤ 1 by decide), ret, store⟩

/-! ## The frame, measured from its base -/

section Entry64

variable {v : Regs} {m : KernelData}

/-- The frame's base: 64 bytes below the entry's RSP. -/
abbrev fbase (v : Regs) : BitVec 64 := word v 4 - 64

theorem fbase_low (w : Musl.WrapperEntry image.code v m mmapDepth) :
    (fbase v).toNat + 64 ≤ Memory.userLimit := w.frame.1.1

theorem top64 (w : Musl.WrapperEntry image.code v m mmapDepth) :
    (word v 4).toNat = (fbase v).toNat + 64 := by
  have lo := fbase_low w
  have hu : Memory.userLimit = 2 ^ 47 := rfl
  have e : word v 4 = fbase v + 64 := (BitVec.sub_add_cancel _ _).symm
  rw [e, BitVec.toNat_add, show (64 : BitVec 64).toNat = 64 from rfl]; omega

theorem fbase_add (w : Musl.WrapperEntry image.code v m mmapDepth) {a : Nat} (ha : a ≤ 72) :
    (fbase v + BitVec.ofNat 64 a).toNat = (fbase v).toNat + a := by
  have lo := fbase_low w
  have hu : Memory.userLimit = 2 ^ 47 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem frameWR (w : Musl.WrapperEntry image.code v m mmapDepth) {a n : Nat} (h : a + n ≤ 64) :
    Writable image.code m (fbase v + BitVec.ofNat 64 a) n ∧ Readable m (fbase v + BitVec.ofNat 64 a) n := by
  have e := fbase_add w (a := a) (by omega)
  exact ⟨w.frame.1.sub (by change (fbase v).toNat ≤ _; omega) (by change _ ≤ (fbase v).toNat + 64; omega),
    w.frame.2.sub (by change (fbase v).toNat ≤ _; omega) (by change _ ≤ (fbase v).toNat + 64; omega)⟩

theorem frameApart (w : Musl.WrapperEntry image.code v m mmapDepth) {a b n n' : Nat}
    (ha : a + n ≤ 72) (hb : b + n' ≤ 72) (sep : a + n ≤ b ∨ b + n' ≤ a) :
    Apart m (fbase v + BitVec.ofNat 64 a) n (fbase v + BitVec.ofNat 64 b) n' := by
  have ea := fbase_add w (a := a) (by omega)
  have eb := fbase_add w (a := b) (by omega)
  have lo := fbase_low w
  have low : (word v 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
  have t := top64 w
  apply w.stack.apart (by omega) (by omega)
  · intro x hx; change (fbase v).toNat ≤ _ ∧ _ < (fbase v).toNat + 64 + 8; constructor <;> omega
  · intro x hx; change (fbase v).toNat ≤ _ ∧ _ < (fbase v).toNat + 64 + 8; constructor <;> omega
  · omega

variable {S : Nat → Prop}

theorem coverFrame (w : Musl.WrapperEntry image.code v m mmapDepth)
    (cover : ∀ x, MmapKept v m x → S x) {a n : Nat} (h : a + n ≤ 72) :
    Covers S (fbase v + BitVec.ofNat 64 a) n := by
  intro j hj
  apply cover
  have e := fbase_add w (a := a) (by omega)
  have t := top64 w
  have b : word v 4 - BitVec.ofNat 64 mmapDepth = fbase v := rfl
  refine .inr (.inl ⟨?_, ?_⟩)
  · rw [b]; omega
  · omega

theorem coverFs64 (cover : ∀ x, MmapKept v m x → S x) : Covers S (word v 53) 8 :=
  fun _ hj => cover _ (.inr (.inr (.inl ⟨by omega, by omega⟩)))

theorem coverSlot64 (cover : ∀ x, MmapKept v m x → S x) : Covers S (Musl.errnoSlotOf v m) 4 :=
  fun _ hj => cover _ (.inr (.inr (.inr ⟨by omega, by omega⟩)))

theorem coverText64 (w : Musl.WrapperEntry image.code v m mmapDepth)
    (cover : ∀ x, MmapKept v m x → S x) :
    ∀ x ∈ image.code, x.1.toNat + 1 ≤ Memory.userLimit ∧ Covers S x.1 1 :=
  fun x hx => ⟨w.codeLow x hx, fun j hj => cover _ (.inl ⟨x, hx, by omega⟩)⟩

end Entry64

/-! ## The `MAP_FIXED` path: the spills, `__vm_wait`, the reloads -/

theorem writable_of_space {code : CodeMap} {k m₀ : KernelData} (hs : Memory.space k = Memory.space m₀)
    {a : BitVec 64} {n : Nat} (hw : Writable code m₀ a n) : Writable code k a n :=
  ⟨hw.1, Accessible.of_space' hs hw.2.1, fun x hx => Apart.of_space' hs (hw.2.2 x hx)⟩

theorem readable_of_space {k m₀ : KernelData} (hs : Memory.space k = Memory.space m₀)
    {a : BitVec 64} {n : Nat} (hr : Readable m₀ a n) : Readable k a n :=
  ⟨hr.1, Accessible.of_space' hs hr.2⟩

/-- RBP, R13–R15 and the saved controls kept (`__mmap` restores RBX and R12 from its frame). -/
def KeepRest (v v' : Regs) : Prop :=
  word v' 5 = word v 5 ∧ word v' 13 = word v 13 ∧ word v' 14 = word v 14 ∧ word v' 15 = word v 15 ∧
    savedControls v' = savedControls v

theorem KeepRest.trans {v₁ v₂ v₃ : Regs} (h₁ : KeepRest v₁ v₂) (h₂ : KeepRest v₂ v₃) :
    KeepRest v₁ v₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.trans h₁.2.2.2.2⟩

theorem KeepRest.of_kept {v v' : Regs} (h : CalleeSavedKept v v') : KeepRest v v' :=
  ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- The return address of the call of `__vm_wait`: block 15's. -/
abbrev vmPc : BitVec 64 := 0x4083b5

/-- The spills of block 14, at RSP + 24, + 20, + 16, + 8, and the return address of `__vm_wait`. -/
noncomputable abbrev sp1 (m : KernelData) (v : Regs) : KernelData :=
  memStore m (Value.get 64 v[4] + 24) (Value.get 64 v[9])
noncomputable abbrev sp2 (m : KernelData) (v : Regs) : KernelData :=
  memStore (sp1 m v) (Value.get 64 v[4] + 20) (BitVec.setWidth 32 (Value.get 64 v[8]))
noncomputable abbrev sp3 (m : KernelData) (v : Regs) : KernelData :=
  memStore (sp2 m v) (Value.get 64 v[4] + 16) (BitVec.setWidth 32 (Value.get 64 v[2]))
noncomputable abbrev sp4 (m : KernelData) (v : Regs) : KernelData :=
  memStore (sp3 m v) (Value.get 64 v[4] + 8) (Value.get 64 v[6])
noncomputable abbrev sp5 (m : KernelData) (v : Regs) : KernelData :=
  memStore (sp4 m v) (Value.get 64 v[4] - 8) vmPc

set_option maxHeartbeats 800000 in
/-- **The `MAP_FIXED` path** from block 14 to block 3: the four spills, `__vm_wait`, the reloads.
The low 32 bits of RDX and R8, RSI and R9 come back as they were; the writes are in the first 40
bytes of the frame. -/
theorem fixed_path {c : Call} (w : Musl.WrapperEntry image.code c.args c.mem mmapDepth) {v : Regs}
    {m : KernelData} (s : List (Frame KernelData)) (hsp : Memory.space m = Memory.space c.mem)
    (h4 : word v 4 = fbase c.args + 8) :
    ∃ n v' m', n ≤ 12 ∧ StepsN image n (mBlock 14 Fn.__mmap.b14 v m s) (mBlock 3 Fn.__mmap.b3 v' m' s) ∧
      KeptBytes m m' [(fbase c.args, 40)] ∧
      word v' 2 = ((word v 2).setWidth 32).setWidth 64 ∧ word v' 6 = word v 6 ∧
      word v' 8 = ((word v 8).setWidth 32).setWidth 64 ∧ word v' 9 = word v 9 ∧
      word v' 4 = word v 4 ∧ word v' 3 = word v 3 ∧ word v' 12 = word v 12 ∧ KeepRest v v' := by
  have h4' : Value.get 64 v[4] = fbase c.args + 8 := h4
  have a24 : Value.get 64 v[4] + 24 = fbase c.args + BitVec.ofNat 64 32 := by rw [h4', BitVec.add_assoc]; rfl
  have a20 : Value.get 64 v[4] + 20 = fbase c.args + BitVec.ofNat 64 28 := by rw [h4', BitVec.add_assoc]; rfl
  have a16 : Value.get 64 v[4] + 16 = fbase c.args + BitVec.ofNat 64 24 := by rw [h4', BitVec.add_assoc]; rfl
  have a8 : Value.get 64 v[4] + 8 = fbase c.args + BitVec.ofNat 64 16 := by rw [h4', BitVec.add_assoc]; rfl
  have am8 : Value.get 64 v[4] - 8 = fbase c.args + BitVec.ofNat 64 0 := by
    rw [h4', BitVec.add_sub_cancel]; exact (BitVec.add_zero (fbase c.args)).symm
  let m₁ := sp1 m v
  let m₂ := sp2 m v
  let m₃ := sp3 m v
  let m₄ := sp4 m v
  let m₅ := sp5 m v
  have s₁ : Memory.space m₁ = Memory.space c.mem := (space_memStore _ _ _).trans hsp
  have s₂ : Memory.space m₂ = Memory.space c.mem := (space_memStore _ _ _).trans s₁
  have s₃ : Memory.space m₃ = Memory.space c.mem := (space_memStore _ _ _).trans s₂
  have s₄ : Memory.space m₄ = Memory.space c.mem := (space_memStore _ _ _).trans s₃
  have s₅ : Memory.space m₅ = Memory.space c.mem := (space_memStore _ _ _).trans s₄
  have W {k : KernelData} (hk : Memory.space k = Memory.space c.mem) {a n : Nat} (h : a + n ≤ 64) :=
    writable_of_space hk (frameWR w (a := a) (n := n) h).1
  have R {k : KernelData} (hk : Memory.space k = Memory.space c.mem) {a n : Nat} (h : a + n ≤ 64) :=
    readable_of_space hk (frameWR w (a := a) (n := n) h).2
  have A {k : KernelData} (hk : Memory.space k = Memory.space c.mem) {a b n n' : Nat}
      (ha : a + n ≤ 72) (hb : b + n' ≤ 72) (sep : a + n ≤ b ∨ b + n' ≤ a) :=
    Apart.of_space' hk (frameApart w (a := a) (b := b) (n := n) (n' := n') ha hb sep)
  have low {a n : Nat} (h : a + n ≤ 64) : (fbase c.args + BitVec.ofNat 64 a).toNat + n ≤ Memory.userLimit :=
    (frameWR w (a := a) (n := n) h).2.1
  -- the call of `__vm_wait`
  have call_ : ∃ u, (mBlock 14 Fn.__mmap.b14 v m s).blockStep image = .ofOption
      (Thread.enterFn image "__vm_wait" u (sp5 m v) (.call "__mmap" 15 (some ⟨64, vmPc⟩) :: s)) ∧
      word u 4 = word v 4 - 8 ∧ (∀ i (hi : i < Reg.count), i ≠ 4 → u[i] = v[i]) := by
    have g1 : Writable image.code m (Value.get 64 v[4] + 24) 8 := by
      rw [a24]; exact W hsp (by decide)
    have g2 : Writable image.code (sp1 m v) (Value.get 64 v[4] + 20) 4 := by
      rw [a20]; exact W s₁ (by decide)
    have g3 : Writable image.code (sp2 m v) (Value.get 64 v[4] + 16) 4 := by
      rw [a16]; exact W s₂ (by decide)
    have g4 : Writable image.code (sp3 m v) (Value.get 64 v[4] + 8) 8 := by
      rw [a8]; exact W s₃ (by decide)
    have g5 : Writable image.code (sp4 m v) (Value.get 64 v[4] - 8) 8 := by
      rw [am8]; exact W s₄ (by decide)
    rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b14_eval]
    simp only [sp1, sp2, sp3, sp4, sp5] at g2 g3 g4 g5 ⊢
    simp only [g1, g2, g3, g4, g5, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · rfl
    intro i hi n4
    change i < 55 at hi
    iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)
  obtain ⟨u, call_, usp, ueq⟩ := call_
  have pushed : memLoad m₅ (word v 4 - 8) 64 = vmPc :=
    memLoad_memStore_kernel code m₄ _ (by decide) (by decide) _
      (show Writable code m₄ (Value.get 64 v[4] - 8) 8 by rw [am8]; exact W s₄ (by decide))
  have pre : vmWaitSpec.pre (⟨u, m₅⟩ : Call) u m₅ := by
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · have am8w : word v 4 - 8 = fbase c.args + BitVec.ofNat 64 0 := am8
      change Readable m₅ (word u 4) 8; rw [usp, am8w]; exact R s₅ (by decide)
    · change (memLoad m₅ (word u 4) 64).toNat < _; rw [usp, pushed]; decide
  obtain ⟨o, ⟨ret, store⟩, resume⟩ := StepsLe.call vmWait_within func___mmap call_ pre
  have accept : Frame.accepts (some ⟨64, vmPc⟩) o.tag = true := by
    rw [ret.1]; change Frame.accepts _ (some ⟨64, memLoad m₅ (word u 4) 64⟩) = true
    rw [usp, pushed]; rfl
  have ent : Thread.enter image "__mmap" 15 o.values o.store s =
      some (mBlock 15 Fn.__mmap.b15 o.values o.store s) := by
    simp [Thread.enter_of_func func___mmap, Fn.__mmap.ir]
  have steps := resume _ accept ent
  have osp : word o.values 4 = word v 4 := by rw [ret.2.1]; change word u 4 + 8 = _; rw [usp]; bv_omega
  -- the reloads
  have l24 : memLoad m₅ (Value.get 64 v[4] + 24) 64 = word v 9 := by
    rw [a24]
    rw [memLoad_memStore_apart_kernel m₄ _ (low (by decide)) (by rw [am8]; exact A s₄ (by decide) (by decide) (by decide)),
      memLoad_memStore_apart_kernel m₃ _ (low (by decide)) (by rw [a8]; exact A s₃ (by decide) (by decide) (by decide)),
      memLoad_memStore_apart_kernel m₂ _ (low (by decide)) (by rw [a16]; exact A s₂ (by decide) (by decide) (by decide)),
      memLoad_memStore_apart_kernel m₁ _ (low (by decide)) (by rw [a20]; exact A s₁ (by decide) (by decide) (by decide))]
    rw [← a24]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ (by rw [a24]; exact W hsp (by decide))
  have l20 : memLoad m₅ (Value.get 64 v[4] + 20) 32 = (word v 8).setWidth 32 := by
    rw [a20]
    rw [memLoad_memStore_apart_kernel m₄ _ (low (by decide)) (by rw [am8]; exact A s₄ (by decide) (by decide) (by decide)),
      memLoad_memStore_apart_kernel m₃ _ (low (by decide)) (by rw [a8]; exact A s₃ (by decide) (by decide) (by decide)),
      memLoad_memStore_apart_kernel m₂ _ (low (by decide)) (by rw [a16]; exact A s₂ (by decide) (by decide) (by decide))]
    rw [← a20]; exact memLoad_memStore_kernel code m₁ _ (by decide) (by decide) _ (by rw [a20]; exact W s₁ (by decide))
  have l16 : memLoad m₅ (Value.get 64 v[4] + 16) 32 = (word v 2).setWidth 32 := by
    rw [a16]
    rw [memLoad_memStore_apart_kernel m₄ _ (low (by decide)) (by rw [am8]; exact A s₄ (by decide) (by decide) (by decide)),
      memLoad_memStore_apart_kernel m₃ _ (low (by decide)) (by rw [a8]; exact A s₃ (by decide) (by decide) (by decide))]
    rw [← a16]; exact memLoad_memStore_kernel code m₂ _ (by decide) (by decide) _ (by rw [a16]; exact W s₂ (by decide))
  have l8 : memLoad m₅ (Value.get 64 v[4] + 8) 64 = word v 6 := by
    rw [a8]
    rw [memLoad_memStore_apart_kernel m₄ _ (low (by decide)) (by rw [am8]; exact A s₄ (by decide) (by decide) (by decide))]
    rw [← a8]; exact memLoad_memStore_kernel code m₃ _ (by decide) (by decide) _ (by rw [a8]; exact W s₃ (by decide))
  have reload : ∃ v', (mBlock 15 Fn.__mmap.b15 o.values o.store s).blockStep image =
      .next (mBlock 3 Fn.__mmap.b3 v' o.store s) ∧
      word v' 2 = ((word v 2).setWidth 32).setWidth 64 ∧ word v' 6 = word v 6 ∧
      word v' 8 = ((word v 8).setWidth 32).setWidth 64 ∧ word v' 9 = word v 9 ∧
      (∀ i (hi : i < Reg.count), i ≠ 2 → i ≠ 6 → i ≠ 8 → i ≠ 9 → i < 16 → v'[i] = o.values[i]) ∧
      savedControls v' = savedControls o.values := by
    have q : Value.get 64 o.values[4] = Value.get 64 v[4] := osp
    have r1 : Readable o.store (Value.get 64 o.values[4] + 24) 8 := by
      rw [q, a24, store]; exact R s₅ (by decide)
    have r2 : Readable o.store (Value.get 64 o.values[4] + 20) 4 := by
      rw [q, a20, store]; exact R s₅ (by decide)
    have r3 : Readable o.store (Value.get 64 o.values[4] + 16) 4 := by
      rw [q, a16, store]; exact R s₅ (by decide)
    have r4 : Readable o.store (Value.get 64 o.values[4] + 8) 8 := by
      rw [q, a8, store]; exact R s₅ (by decide)
    rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b15_eval]
    simp only [r1, r2, r3, r4, ↓reduceIte]
    refine ⟨?_, ?step, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
        Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    · change BitVec.setWidth 64 (memLoad o.store (Value.get 64 o.values[4] + 16) 32) = _
      rw [q, store, l16]
    · change memLoad o.store (Value.get 64 o.values[4] + 8) 64 = _
      rw [q, store, l8]
    · change BitVec.setWidth 64 (memLoad o.store (Value.get 64 o.values[4] + 20) 32) = _
      rw [q, store, l20]
    · change memLoad o.store (Value.get 64 o.values[4] + 24) 64 = _
      rw [q, store, l24]
    · intro i hi n2 n6 n8 n9 h16
      iterate 16 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)
    · rfl
  obtain ⟨v', reload, e2, e6, e8, e9, same, ctrl⟩ := reload
  have uk : CalleeSavedKept v u := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | exact congrArg (Value.get 64) (ueq _ (by decide) (by decide))
      | exact savedControls_of_eq (congrArg (Value.get 64) (ueq 53 (by decide) (by decide)))
          (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32))
            (ueq 39 (by decide) (by decide)))
  have ok := uk.trans ret.2.2
  obtain ⟨n, hn, path⟩ := StepsLe.trans steps (StepsLe.blockAt func___mmap reload (Nat.le_refl _))
  have ext {k₁ : KernelData} (h : KeptBytes m k₁ [(fbase c.args, 40)]) {a n : Nat} (val : BitVec n)
      (ha : a + n / 8 ≤ 40) : KeptBytes m (memStore k₁ (fbase c.args + BitVec.ofNat 64 a) val) [(fbase c.args, 40)] := by
    have e := fbase_add w (a := a) (by omega)
    have lo := fbase_low w
    exact h.extend (KeptBytes.store k₁ _ val) (List.mem_singleton_self _) (by omega) (by omega)
      (by omega)
  refine ⟨n, v', o.store, ?_, path, ?_, e2, e6, e8, e9, ?_, ?_, ?_, ?_⟩
  · refine Nat.le_trans hn ?_
    show max 1 ((Fn.__mmap.counts 14).length - 0) + (1 + 1) + max 1 (Fn.__mmap.counts 15).length ≤ 12
    decide
  · rw [store]
    show KeptBytes m (sp5 m v) _
    simp only [sp5, sp4, sp3, sp2, sp1, a24, a20, a16, a8, am8]
    exact ext (ext (ext (ext (ext (KeptBytes.refl m _) _ (by decide)) _ (by decide)) _ (by decide))
      _ (by decide)) _ (by decide)
  · rw [← osp]; exact congrArg (Value.get 64) (same 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact (congrArg (Value.get 64) (same 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans ok.1
  · exact (congrArg (Value.get 64) (same 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans ok.2.2.1
  · exact KeepRest.trans (KeepRest.of_kept ok) ⟨congrArg (Value.get 64) (same 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      congrArg (Value.get 64) (same 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      congrArg (Value.get 64) (same 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      congrArg (Value.get 64) (same 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)), ctrl⟩

/-! ## From the entry to the `syscall` -/

theorem setWidth_signExtend32 (y : BitVec 32) : (y.signExtend 64).setWidth 32 = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_signExtend, hi]
  omega

theorem low_byte_flags {args : Regs} (h : (mmapArgs args).flags = 0x22 ∨ (mmapArgs args).flags = 0x32) :
    ((word args 1).setWidth 32 = 0x22 ∧ (word args 1).setWidth 8 &&& 0x10 = 0) ∨
      ((word args 1).setWidth 32 = 0x32 ∧ (word args 1).setWidth 8 &&& 0x10 ≠ 0) := by
  simp only [mmapArgs] at h
  have e8 : (word args 1).setWidth 8 = ((word args 1).setWidth 32).setWidth 8 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  rcases h with h | h
  · have h32 : (word args 1).setWidth 32 = 0x22 := by
      have := congrArg (BitVec.setWidth 32) h
      rwa [setWidth_signExtend32] at this
    left; refine ⟨h32, ?_⟩; rw [e8, h32]; decide
  · have h32 : (word args 1).setWidth 32 = 0x32 := by
      have := congrArg (BitVec.setWidth 32) h
      rwa [setWidth_signExtend32] at this
    right; refine ⟨h32, ?_⟩; rw [e8, h32]; decide

set_option maxHeartbeats 800000 in
/-- **From the entry to the `syscall`**, on either path: the call's registers, the pushed RBX and
R12, the writes inside the frame. Over the wrapper's entry, an aligned offset and a length below
`PTRDIFF_MAX` (also the file-backed calls'). -/
theorem pre_path (c : Call) (w₀ : Musl.WrapperEntry image.code c.args c.mem mmapDepth)
    (offset : (word c.args 9).setWidth 32 &&& 0xfff = 0) (length : word c.args 6 ≤ 0x7ffffffffffffffe)
    (s : List (Frame KernelData)) :
    ∃ n v m', n ≤ 40 ∧ StepsN image n (mBlock 0 Fn.__mmap.b0 c.args c.mem s) (mBlock 4 Fn.__mmap.b4 v m' s) ∧
      KeptBytes c.mem m' [(fbase c.args, 64)] ∧
      memLoad m' (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 12 ∧
      memLoad m' (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3 ∧
      word v 0 = 9 ∧ word v 7 = word c.args 7 ∧ word v 6 = word c.args 6 ∧
      word v 2 = ((word c.args 2).setWidth 32).signExtend 64 ∧
      word v 10 = ((word c.args 1).setWidth 32).signExtend 64 ∧
      word v 8 = ((word c.args 8).setWidth 32).signExtend 64 ∧ word v 9 = word c.args 9 ∧
      word v 3 = ((word c.args 1).setWidth 32).setWidth 64 ∧ word v 12 = word c.args 7 ∧
      word v 4 = fbase c.args + 8 ∧ KeepRest c.args v := by
  have w := w₀
  have lo := fbase_low w
  have t := top64 w
  have r8 : word c.args 4 - 8 = fbase c.args + BitVec.ofNat 64 56 := by
    show word c.args 4 - 8 = word c.args 4 - 64 + 56; bv_omega
  have r16 : word c.args 4 - 16 = fbase c.args + BitVec.ofNat 64 48 := by
    show word c.args 4 - 16 = word c.args 4 - 64 + 48; bv_omega
  have r56 : word c.args 4 - 56 = fbase c.args + 8 := by
    show word c.args 4 - 56 = word c.args 4 - 64 + 8; bv_omega
  let m₁ := memStore (memStore c.mem (word c.args 4 - 8) (word c.args 12)) (word c.args 4 - 16) (word c.args 3)
  have s₁ : Memory.space m₁ = Memory.space c.mem :=
    (space_memStore _ _ _).trans (space_memStore _ _ _)
  have w8 : Writable image.code c.mem (word c.args 4 - 8) 8 := by
    rw [r8]; exact (frameWR w (by decide)).1
  have w16 : Writable image.code (memStore c.mem (word c.args 4 - 8) (word c.args 12))
      (word c.args 4 - 16) 8 := by
    rw [r16]; exact writable_of_space (space_memStore _ _ _) (frameWR w (by decide)).1
  obtain ⟨v₁, st0, sp₁, eq₁⟩ := m0_step c.args c.mem s w8 w16 offset
  obtain ⟨v₂, st1, eq₂⟩ := m1_step v₁ m₁ s (by
    rw [show word v₁ 6 = word c.args 6 from congrArg (Value.get 64) (eq₁ 6 (by decide) (by decide) (by decide))]
    exact length)
  obtain ⟨v₃, st2, r12, r3, eq₃⟩ := m2_step v₂ m₁ s
  have e1 : word v₂ 1 = word c.args 1 :=
    (congrArg (Value.get 64) (eq₂ 1 (by decide) (by decide) (by decide))).trans
      (congrArg (Value.get 64) (eq₁ 1 (by decide) (by decide) (by decide)))
  have eqv (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h3 : i ≠ 3) (h4 : i ≠ 4) (h12 : i ≠ 12)
      (h16 : i ≠ 16) (h19 : i ≠ 19) : v₃[i] = c.args[i] :=
    ((eq₃ i hi h3 h12 h19).trans (eq₂ i hi h0 h16)).trans (eq₁ i hi h4 h19)
  have sp₃ : word v₃ 4 = fbase c.args + 8 := by
    rw [show word v₃ 4 = word v₁ 4 from (congrArg (Value.get 64) ((eq₃ 4 (by decide) (by decide) (by decide)
      (by decide)).trans (eq₂ 4 (by decide) (by decide) (by decide)))), sp₁, r56]
  have p56 : memLoad m₁ (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 12 := by
    rw [← r8]
    rw [memLoad_memStore_apart_kernel _ _ (by rw [r8]; exact (frameWR w (by decide)).2.1)
      (by rw [r8, r16]; exact Apart.of_space' (space_memStore _ _ _) (frameApart w (by decide) (by decide) (by decide)))]
    exact memLoad_memStore_kernel code c.mem _ (by decide) (by decide) _ w8
  have p48 : memLoad m₁ (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3 := by
    rw [← r16]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ w16
  have k₁ : KeptBytes c.mem m₁ [(fbase c.args, 64)] := by
    have e56 := fbase_add w (a := 56) (by decide)
    have e48 := fbase_add w (a := 48) (by decide)
    have e8' : (word c.args 4 - 8).toNat = (fbase c.args).toNat + 56 := by rw [r8]; exact e56
    have e16' : (word c.args 4 - 16).toNat = (fbase c.args).toNat + 48 := by rw [r16]; exact e48
    refine ((KeptBytes.refl c.mem _).extend (KeptBytes.store c.mem _ (word c.args 12))
      (List.mem_singleton_self _) ?_ ?_ (by omega)).extend (KeptBytes.store _ _ (word c.args 3))
      (List.mem_singleton_self _) ?_ ?_ (by omega)
    all_goals (try simp only [Nat.reduceDiv]); omega
  -- the two paths meet at block 3
  have meet : ∃ n₃ v₄ m₃, n₃ ≤ 12 ∧
      StepsN image n₃ (if ((word v₂ 1).setWidth 8 &&& 0x10) = 0 then mBlock 3 Fn.__mmap.b3 v₃ m₁ s
        else mBlock 14 Fn.__mmap.b14 v₃ m₁ s) (mBlock 3 Fn.__mmap.b3 v₄ m₃ s) ∧
      KeptBytes m₁ m₃ [(fbase c.args, 40)] ∧
      (word v₄ 2).setWidth 32 = (word c.args 2).setWidth 32 ∧ word v₄ 6 = word c.args 6 ∧
      (word v₄ 8).setWidth 32 = (word c.args 8).setWidth 32 ∧ word v₄ 9 = word c.args 9 ∧
      word v₄ 4 = fbase c.args + 8 ∧ word v₄ 3 = ((word c.args 1).setWidth 32).setWidth 64 ∧
      word v₄ 12 = word c.args 7 ∧ KeepRest c.args v₄ := by
    have base : KeepRest c.args v₃ :=
      ⟨congrArg (Value.get 64) (eqv 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        congrArg (Value.get 64) (eqv 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        congrArg (Value.get 64) (eqv 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        congrArg (Value.get 64) (eqv 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        savedControls_of_eq
          (congrArg (Value.get 64) (eqv 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
          (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32))
            (eqv 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))⟩
    have g (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h3 : i ≠ 3) (h4 : i ≠ 4) (h12 : i ≠ 12)
        (h16 : i ≠ 16) (h19 : i ≠ 19) : word v₃ i hi = word c.args i hi :=
      congrArg (Value.get 64) (eqv i hi h0 h3 h4 h12 h16 h19)
    have r3' : word v₃ 3 = ((word c.args 1).setWidth 32).setWidth 64 := by rw [r3, e1]
    have r12' : word v₃ 12 = word c.args 7 := by
      rw [r12]
      exact congrArg (Value.get 64) ((eq₂ 7 (by decide) (by decide) (by decide)).trans
        (eq₁ 7 (by decide) (by decide) (by decide)))
    by_cases fx : (word v₂ 1).setWidth 8 &&& 0x10 = 0
    · rw [if_pos fx]
      exact ⟨0, v₃, m₁, by decide, .zero _, KeptBytes.refl _ _,
        congrArg _ (g 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        g 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        congrArg _ (g 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
        g 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        sp₃, r3', r12', base⟩
    · rw [if_neg fx]
      obtain ⟨n, v₄, m₃, hn, path, kept, e2, e6, e8, e9, e4, e3, e12, rest⟩ := fixed_path w s s₁ sp₃
      refine ⟨n, v₄, m₃, hn, path, kept, ?_, ?_, ?_, ?_, e4.trans sp₃, e3.trans r3', e12.trans r12',
        base.trans rest⟩
      · rw [e2, g 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
      · rw [e6, g 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      · rw [e8, g 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
      · rw [e9, g 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  obtain ⟨n₃, v₄, m₃, hn₃, path₃, kept₃, e2, e6, e8, e9, e4, e3, e12, rest⟩ := meet
  obtain ⟨v₅, st3, f0, f7, f6, f2, f10, f8, f9, x3, x4, x5, x12, x13, x14, x15, x39, x53⟩ :=
    m3_step v₄ m₃ s
  have l0 : (Fn.__mmap.counts 0).length = 5 := by decide
  have l1 : (Fn.__mmap.counts 1).length = 3 := by decide
  have l2 : (Fn.__mmap.counts 2).length ≤ 5 := by decide
  have l3 : (Fn.__mmap.counts 3).length ≤ 6 := by decide
  have path := (StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st0).trans
    ((StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st1).trans
    ((StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st2).trans
    (path₃.trans (StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st3))))
  have low56 := (frameWR w (a := 56) (n := 8) (by decide)).2.1
  have low48 := (frameWR w (a := 48) (n := 8) (by decide)).2.1
  have lo40 : (fbase c.args).toNat + 40 ≤ Memory.userLimit := by omega
  have z56 : (fbase c.args + BitVec.ofNat 64 0).toNat = (fbase c.args).toNat :=
    fbase_add w (by decide)
  refine ⟨_, v₅, m₃, ?_, path, ?_, ?_, ?_, f0, f7.trans e12, f6.trans e6, ?_, ?_, ?_, f9.trans e9,
    ?_, ?_, ?_, ?_⟩
  · change max 1 ((Fn.__mmap.counts 0).length - 0) + (max 1 ((Fn.__mmap.counts 1).length - 0) +
      (max 1 ((Fn.__mmap.counts 2).length - 0) + (n₃ + max 1 ((Fn.__mmap.counts 3).length - 0)))) ≤ 40
    omega
  · refine k₁.absorb kept₃ (fun w' hw' => ⟨(fbase c.args, 64), List.mem_singleton_self _, ?_⟩)
    obtain rfl := List.mem_singleton.mp hw'
    exact ⟨Nat.le_refl _, by dsimp only; omega, lo⟩
  · have ap : Apart m₁ (fbase c.args + BitVec.ofNat 64 56) 8 (fbase c.args) 40 := by
      have := Apart.of_space' s₁ (frameApart w (a := 56) (b := 0) (n := 8) (n' := 40)
        (by decide) (by decide) (by decide))
      rwa [show fbase c.args + BitVec.ofNat 64 0 = fbase c.args from BitVec.add_zero _] at this
    rw [kept₃.load low56 (fun w' hw' => by obtain rfl := List.mem_singleton.mp hw'; exact ap), p56]
  · have ap : Apart m₁ (fbase c.args + BitVec.ofNat 64 48) 8 (fbase c.args) 40 := by
      have := Apart.of_space' s₁ (frameApart w (a := 48) (b := 0) (n := 8) (n' := 40)
        (by decide) (by decide) (by decide))
      rwa [show fbase c.args + BitVec.ofNat 64 0 = fbase c.args from BitVec.add_zero _] at this
    rw [kept₃.load low48 (fun w' hw' => by obtain rfl := List.mem_singleton.mp hw'; exact ap), p48]
  · rw [f2, e2]
  · rw [f10, e3]
    congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  · rw [f8, e8]
  · rw [show word v₅ 3 = word v₄ 3 from congrArg (Value.get 64) x3, e3]
  · rw [show word v₅ 12 = word v₄ 12 from congrArg (Value.get 64) x12, e12]
  · rw [show word v₅ 4 = word v₄ 4 from congrArg (Value.get 64) x4, e4]
  · exact rest.trans ⟨congrArg (Value.get 64) x5, congrArg (Value.get 64) x13, congrArg (Value.get 64) x14,
      congrArg (Value.get 64) x15, savedControls_of_eq (congrArg (Value.get 64) x53)
        (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) x39)⟩

/-! ## After the call: the `EPERM` fix-up, the pops, `__syscall_ret` -/

/-- musl's fix-up, on the registers: the result, R12 (`start`) and RBX (`flags`). -/
def fixOf (value start flags : BitVec 64) : BitVec 64 :=
  if value = -1 ∧ start = 0 ∧ flags.setWidth 32 &&& 0x30 = 0x20 then -12 else value

theorem fixOf_eq {args : Regs} {value start flags : BitVec 64} (hs : start = word args 7)
    (hf : flags.setWidth 32 = (word args 1).setWidth 32) :
    fixOf value start flags = mmapFix args value := by
  unfold fixOf mmapFix; rw [hs, hf]

theorem m5_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (mBlock 5 Fn.__mmap.b5 v m s).blockStep image =
        .next (if word v 0 = -1 then mBlock 6 Fn.__mmap.b6 v' m s else mBlock 8 Fn.__mmap.b8 v' m s) ∧
      word v' 7 = word v 0 ∧ (∀ i (hi : i < Reg.count), i ≠ 7 → i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b5_eval, cmpSpec_ZF]
  by_cases h : Value.get 64 v[0] = -1
  · have h' : word v 0 = -1 := h
    have z : (!(Value.get 64 v[0] == 18446744073709551615)) = false := by rw [h]; decide
    simp only [z, h', Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?r7, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
        Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    case r7 => exact h
    intro i hi n7 n19
    change i < 55 at hi
    iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)
  · have h' : ¬word v 0 = -1 := h
    have z : (!(Value.get 64 v[0] == 18446744073709551615)) = true := by
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact h
    simp only [z, h', ↓reduceIte]
    refine ⟨?_, ?step, ?r7, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
        Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    case r7 => rfl
    intro i hi n7 n19
    change i < 55 at hi
    iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

theorem m6_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (mBlock 6 Fn.__mmap.b6 v m s).blockStep image =
        .next (if word v 12 = 0 then mBlock 7 Fn.__mmap.b7 v' m s else mBlock 8 Fn.__mmap.b8 v' m s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b6_eval, X86Proofs.Refine.testFlags_ZF,
    BitVec.and_self]
  by_cases h : Value.get 64 v[12] = 0
  · have h' : word v 12 = 0 := h
    simp only [h, h', beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
        Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    intro i hi n19
    change i < 55 at hi
    iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)
  · have h' : ¬word v 12 = 0 := h
    have z : (!(Value.get 64 v[12] == 0)) = true := by
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact h
    simp only [z, h', ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step =>
      simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
        Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    intro i hi n19
    change i < 55 at hi
    iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

theorem m7_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ v', (mBlock 7 Fn.__mmap.b7 v m s).blockStep image = .next (mBlock 8 Fn.__mmap.b8 v' m s) ∧
      word v' 7 = (if (word v 3).setWidth 32 &&& 0x30 = 0x20 then -12 else -1) ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 3 → i ≠ 7 → i ≠ 19 → v'[i] = v[i]) := by
  rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b7_eval]
  refine ⟨?_, ?step, ?r7, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
      Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  case r7 =>
    change (if (!(cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]) &&& 48) 32).ZF) = true then
      (18446744073709551615 : BitVec 64) else 18446744073709551604) = _
    rw [cmpSpec_ZF]
    by_cases h : BitVec.setWidth 32 (Value.get 64 v[3]) &&& 48 = 32
    · have h' : (word v 3).setWidth 32 &&& 0x30 = 0x20 := h
      simp only [h, h', beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    · have h' : ¬(word v 3).setWidth 32 &&& 0x30 = 0x20 := h
      have z : (!(BitVec.setWidth 32 (Value.get 64 v[3]) &&& 48 == 32)) = true := by
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact h
      simp only [z, h', ↓reduceIte]; rfl
  intro i hi n0 n3 n7 n19
  change i < 55 at hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-- Blocks 5–7: the result into RDI, `-ENOMEM` for a non-fixed anonymous `-EPERM` at address 0. -/
theorem fix_path (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ n v', n ≤ 10 ∧ StepsN image n (mBlock 5 Fn.__mmap.b5 v m s) (mBlock 8 Fn.__mmap.b8 v' m s) ∧
      word v' 7 = fixOf (word v 0) (word v 12) (word v 3) ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 3 → i ≠ 7 → i ≠ 19 → v'[i] = v[i]) := by
  have l5 : (Fn.__mmap.counts 5).length ≤ 3 := by decide
  have l6 : (Fn.__mmap.counts 6).length ≤ 2 := by decide
  have l7 : (Fn.__mmap.counts 7).length ≤ 5 := by decide
  obtain ⟨v₅, st5, e7, eq5⟩ := m5_step v m s
  by_cases h1 : word v 0 = -1
  · rw [if_pos h1] at st5
    obtain ⟨v₆, st6, eq6⟩ := m6_step v₅ m s
    have r12 : word v₅ 12 = word v 12 := congrArg (Value.get 64) (eq5 12 (by decide) (by decide) (by decide))
    by_cases h2 : word v 12 = 0
    · rw [if_pos (r12.trans h2)] at st6
      obtain ⟨v₇, st7, f7, eq7⟩ := m7_step v₆ m s
      refine ⟨_, v₇, ?_, (StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st5).trans
        ((StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st6).trans
        (StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st7)), ?_, ?_⟩
      · change max 1 ((Fn.__mmap.counts 5).length - 0) + (max 1 ((Fn.__mmap.counts 6).length - 0) +
          max 1 ((Fn.__mmap.counts 7).length - 0)) ≤ 10
        omega
      · have r3 : word v₆ 3 = word v 3 := congrArg (Value.get 64)
          ((eq6 3 (by decide) (by decide)).trans (eq5 3 (by decide) (by decide) (by decide)))
        rw [f7, r3]; unfold fixOf
        by_cases h3 : (word v 3).setWidth 32 &&& 0x30 = 0x20
        · rw [if_pos h3, if_pos ⟨h1, h2, h3⟩]
        · rw [if_neg h3, if_neg (fun h => h3 h.2.2), h1]
      · intro i hi n0 n3 n7 n19
        exact ((eq7 i hi n0 n3 n7 n19).trans (eq6 i hi n19)).trans (eq5 i hi n7 n19)
    · rw [if_neg (fun h => h2 (r12.symm.trans h))] at st6
      refine ⟨_, v₆, ?_, (StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st5).trans
        (StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st6), ?_, ?_⟩
      · change max 1 ((Fn.__mmap.counts 5).length - 0) + max 1 ((Fn.__mmap.counts 6).length - 0) ≤ 10
        omega
      · rw [show word v₆ 7 = word v₅ 7 from congrArg (Value.get 64) (eq6 7 (by decide) (by decide)), e7]
        unfold fixOf; rw [if_neg (fun h => h2 h.2.1)]
      · intro i hi n0 n3 n7 n19
        exact (eq6 i hi n19).trans (eq5 i hi n7 n19)
  · rw [if_neg h1] at st5
    refine ⟨_, v₅, ?_, StepsN.of_blockStep (F := Fn.__mmap.ir place___mmap) func___mmap st5, ?_,
      fun i hi n0 n3 n7 n19 => eq5 i hi n7 n19⟩
    · change max 1 ((Fn.__mmap.counts 5).length - 0) ≤ 10; omega
    · rw [e7]; unfold fixOf; rw [if_neg (fun h => h1 h.1)]

/-- Block 8: the frame released, RBX and R12 popped, the tail call of `__syscall_ret`. -/
theorem m8_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (r40 : Readable m (word v 4 + 40) 8) (r48 : Readable m (word v 4 + 48) 8) :
    ∃ u, (mBlock 8 Fn.__mmap.b8 v m s).blockStep image =
        .ofOption (Thread.enterFn image "__syscall_ret" u m s) ∧
      word u 4 = word v 4 + 56 ∧ word u 3 = memLoad m (word v 4 + 40) 64 ∧
      word u 12 = memLoad m (word v 4 + 48) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 3 → i ≠ 4 → i ≠ 12 → u[i] = v[i]) := by
  have r40' : Readable m (Value.get 64 v[4] + 40) 8 := r40
  have r48' : Readable m (Value.get 64 v[4] + 48) 8 := r48
  rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b8_eval]
  simp only [r40', r48', ↓reduceIte, Thread.transfer_jump_fn]
  refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi n3 n4 n12
  change i < 55 at hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-! ## The refusal of a length from `PTRDIFF_MAX` (blocks 1, 12, 13, 11) -/

theorem mpc40 : place___mmap.pc Fn.__mmap.code 40 = 0x408395 := by
  decide +kernel

/-- Block 1, the length refused. -/
theorem m1_refuse (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (len : 0x7ffffffffffffffe < word v 6) :
    ∃ v', (mBlock 1 Fn.__mmap.b1 v m s).blockStep image = .next (mBlock 12 Fn.__mmap.b12 v' m s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 16 → v'[i] = v[i]) := by
  have hcf : decide ((9223372036854775806 : BitVec 64).toNat < (Value.get 64 v[6]).toNat) = true := by
    have h : (9223372036854775806 : BitVec 64).toNat < (Value.get 64 v[6]).toNat := BitVec.lt_def.1 len
    exact decide_eq_true h
  rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b1_eval]
  simp only [X86Proofs.Refine.cmpSpec_CF, hcf, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
      Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  intro i hi n0 n16
  change i < 55 at hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-- Block 12: `__errno_location()` for the refused length. -/
theorem m12_call (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w : Writable image.code m (word v 4 - 8) 8) :
    ∃ u, (mBlock 12 Fn.__mmap.b12 v m s).blockStep image = .ofOption
        (Thread.enterFn image "__errno_location" u (memStore m (word v 4 - 8) (0x408395 : BitVec 64))
          (.call "__mmap" 13 (some ⟨64, 0x408395⟩) :: s)) ∧
      word u 4 = word v 4 - 8 ∧ (∀ i (hi : i < Reg.count), i ≠ 4 → u[i] = v[i]) := by
  have w' : Writable image.code m (Value.get 64 v[4] - 8) 8 := w
  rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b12_eval]
  simp only [w', ↓reduceIte, mpc40]
  refine ⟨_, rfl, rfl, ?_⟩
  intro i hi n4
  change i < 55 at hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-- Block 13: `errno = ENOMEM`, to the epilogue. -/
theorem m13_step (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (w : Writable image.code m (word v 0) 4) :
    ∃ v', (mBlock 13 Fn.__mmap.b13 v m s).blockStep image =
        .next (mBlock 11 Fn.__mmap.b11 v' (memStore m (word v 0) (12 : BitVec 32)) s) ∧
      (∀ i (hi : i < Reg.count), i ≠ 19 → v'[i] = v[i]) := by
  have w' : Writable image.code m (Value.get 64 v[0]) 4 := w
  rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b13_eval]
  simp only [w', ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step =>
    simp only [Thread.transfer_jump_local, Thread.enter_of_func func___mmap,
      Fn.__mmap.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  intro i hi n19
  change i < 55 at hi
  iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)

/-- Block 11: the frame released, RBX and R12 popped, return -1. -/
theorem m11_done (v : Regs) (m : KernelData)
    (r40 : Readable m (word v 4 + 40) 8) (r48 : Readable m (word v 4 + 48) 8)
    (r56 : Readable m (word v 4 + 56) 8) (lo : (memLoad m (word v 4 + 56) 64).toNat < Memory.userLimit) :
    ∃ o : CFG.Output Value KernelData Reg.count,
      (mBlock 11 Fn.__mmap.b11 v m []).blockStep image = .done o ∧
      o.store = m ∧ o.tag = some ⟨64, memLoad m (word v 4 + 56) 64⟩ ∧
      word o.values 0 = -1 ∧ word o.values 3 = memLoad m (word v 4 + 40) 64 ∧
      word o.values 4 = word v 4 + 64 ∧ word o.values 12 = memLoad m (word v 4 + 48) 64 ∧
      (∀ i (hi : i < Reg.count), i ≠ 0 → i ≠ 3 → i ≠ 4 → i ≠ 12 → i ≠ 16 → o.values[i] = v[i]) := by
  have r40' : Readable m (Value.get 64 v[4] + 40) 8 := r40
  have r48' : Readable m (Value.get 64 v[4] + 48) 8 := r48
  have r56' : Readable m (Value.get 64 v[4] + 56) 8 := r56
  have lo' : (memLoad m (Value.get 64 v[4] + 56) 64).toNat < Memory.userLimit := lo
  rw [Thread.blockStep_enter func___mmap, Fn.__mmap.b11_eval]
  simp only [r40', r48', r56', lo', and_self, ↓reduceIte]
  refine ⟨?_, ?step, ?a1, ?a2, ?a3, ?a4, ?a5, ?a6, ?k⟩
  case step =>
    simp only [Thread.transfer_returned, Thread.ret_nil]
    rfl
  case k =>
    intro i hi n0 n3 n4 n12 n16
    change i < 55 at hi
    iterate 55 (cases ‹Nat› <;> first | rfl | (exfalso; omega) | skip)
  all_goals rfl

set_option maxHeartbeats 8000000 in
/-- **`__mmap`'s refusal of a length from `PTRDIFF_MAX`**: `errno = ENOMEM`, -1 returned, the frame
and `errno` written. -/
theorem refuse_run (c : Call) (w : Musl.WrapperEntry image.code c.args c.mem mmapDepth)
    (offset : (word c.args 9).setWidth 32 &&& 0xfff = 0) (len : 0x7ffffffffffffffe < word c.args 6) :
    ∃ o, ExecWithin image 40 (mBlock 0 Fn.__mmap.b0 c.args c.mem []) o ∧ c.Returns o ∧
      word o.values 0 = -1 ∧ ∃ W, InRanges W [Musl.wrapperFrame c.args mmapDepth,
        (Musl.errnoSlotOf c.args c.mem, 4)] ∧
        KeptBytes c.mem o.store W ∧ memLoad o.store (Musl.errnoSlotOf c.args c.mem) 32 = 12 := by
  have lo := fbase_low w
  have t := top64 w
  have rlow : (word c.args 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
  have r8 : word c.args 4 - 8 = fbase c.args + BitVec.ofNat 64 56 := by
    show word c.args 4 - 8 = word c.args 4 - 64 + 56; bv_omega
  have r16 : word c.args 4 - 16 = fbase c.args + BitVec.ofNat 64 48 := by
    show word c.args 4 - 16 = word c.args 4 - 64 + 48; bv_omega
  have r56 : word c.args 4 - 56 = fbase c.args + 8 := by
    show word c.args 4 - 56 = word c.args 4 - 64 + 8; bv_omega
  have r0 : fbase c.args + 8 - 8 = fbase c.args + BitVec.ofNat 64 0 := by bv_omega
  have r64 : fbase c.args + BitVec.ofNat 64 64 = word c.args 4 := by
    show word c.args 4 - 64 + 64 = word c.args 4; bv_omega
  have fa := w.fsApart
  change Apart c.mem (word c.args 53) 8 (fbase c.args) 72 at fa
  have ea := w.errnoApart
  change Apart c.mem (Musl.errnoSlotOf c.args c.mem) 4 (fbase c.args) 72 at ea
  have lowAt {a : Nat} (h : a + 8 ≤ 72) : (fbase c.args + BitVec.ofNat 64 a).toNat + 8 ≤ Memory.userLimit := by
    have := fbase_add w (a := a) (by omega); omega
  have FS {a : Nat} (h : a + 8 ≤ 72) : Apart c.mem (word c.args 53) 8 (fbase c.args + BitVec.ofNat 64 a) 8 := by
    have e := fbase_add w (a := a) (by omega)
    exact fa.sub (by omega) (by omega) (by omega)
  have ES {a : Nat} (h : a + 8 ≤ 72) :
      Apart c.mem (fbase c.args + BitVec.ofNat 64 a) 8 (Musl.errnoSlotOf c.args c.mem) 4 := by
    have e := fbase_add w (a := a) (by omega)
    exact (ea.sub (by omega) (by omega) (by omega)).symm
  have FA {a b : Nat} (ha : a + 8 ≤ 72) (hb : b + 8 ≤ 72) (sep : a + 8 ≤ b ∨ b + 8 ≤ a) :
      Apart c.mem (fbase c.args + BitVec.ofNat 64 a) 8 (fbase c.args + BitVec.ofNat 64 b) 8 :=
    frameApart w ha hb sep
  -- block 0
  have w8 : Writable image.code c.mem (word c.args 4 - 8) 8 := by
    rw [r8]; exact (frameWR w (by decide)).1
  have w16 : Writable image.code (memStore c.mem (word c.args 4 - 8) (word c.args 12))
      (word c.args 4 - 16) 8 := by
    rw [r16]; exact writable_of_space (space_memStore _ _ _) (frameWR w (by decide)).1
  obtain ⟨v₁, st0, sp₁, eq₁⟩ := m0_step c.args c.mem [] w8 w16 offset
  rw [r8, r16] at st0
  generalize hm₁ : memStore (memStore c.mem (fbase c.args + BitVec.ofNat 64 56) (word c.args 12))
    (fbase c.args + BitVec.ofNat 64 48) (word c.args 3) = m₁ at st0
  have kb₁ : KeptBytes c.mem m₁
      ([(fbase c.args + BitVec.ofNat 64 56, 8)] ++ [(fbase c.args + BitVec.ofNat 64 48, 8)]) :=
    hm₁ ▸ (KeptBytes.store _ _ _).trans (KeptBytes.store _ _ _)
  have p56 : memLoad m₁ (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 12 := by
    rw [← hm₁, memLoad_memStore_apart_kernel _ _ (lowAt (a := 56) (by decide))
      (Apart.of_space' (space_memStore _ _ _) (FA (a := 56) (b := 48) (by decide) (by decide) (by decide)))]
    exact memLoad_memStore_kernel image.code c.mem _ (by decide) (by decide) _ (by rw [← r8]; exact w8)
  have p48 : memLoad m₁ (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3 := by
    rw [← hm₁]
    exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
      (writable_of_space (space_memStore _ _ _) (frameWR w (by decide)).1)
  -- block 1
  obtain ⟨v₂, st1, eq₂⟩ := m1_refuse v₁ m₁ [] (by
    rw [show word v₁ 6 = word c.args 6 from congrArg (Value.get 64) (eq₁ 6 (by decide) (by decide) (by decide))]
    exact len)
  have sp₂ : word v₂ 4 = fbase c.args + 8 := by
    rw [show word v₂ 4 = word v₁ 4 from congrArg (Value.get 64) (eq₂ 4 (by decide) (by decide) (by decide)),
      sp₁, r56]
  -- block 12: `__errno_location()`
  have w0 : Writable image.code m₁ (word v₂ 4 - 8) 8 := by
    rw [sp₂, r0]; exact kb₁.writable (frameWR w (by decide)).1
  obtain ⟨u, st12, u4, ku⟩ := m12_call v₂ m₁ [] w0
  rw [sp₂, r0] at st12 u4
  generalize hzf : memStore m₁ (fbase c.args + BitVec.ofNat 64 0) (0x408395 : BitVec 64) = zf at st12
  have kbf : KeptBytes m₁ zf [(fbase c.args + BitVec.ofNat 64 0, 8)] := hzf ▸ KeptBytes.store _ _ _
  have kb₂ := kb₁.trans kbf
  have gu (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h4 : i ≠ 4) (h16 : i ≠ 16) (h19 : i ≠ 19) :
      u[i] = c.args[i] := ((ku i hi h4).trans (eq₂ i hi h0 h16)).trans (eq₁ i hi h4 h19)
  have u53 : word u 53 = word c.args 53 :=
    congrArg (Value.get 64) (gu 53 (by decide) (by decide) (by decide) (by decide) (by decide))
  have ldfs : memLoad zf (word c.args 53) 64 = memLoad c.mem (word c.args 53) 64 := by
    refine kb₂.load (by
      have h := w.fs.1; change (word c.args 53).toNat + 8 ≤ _ at h; simp only [Nat.reduceDiv]; omega) fun w' hw' => ?_
    simp only [List.mem_append, List.mem_singleton] at hw'
    rcases hw' with (rfl | rfl) | rfl <;> exact FS (by decide)
  have slot : Musl.errnoSlot zf (word u 53) = Musl.errnoSlotOf c.args c.mem := by
    unfold Musl.errnoSlotOf Musl.errnoSlot
    rw [u53, ldfs]; rfl
  have hpre : Musl.errnoLocationSpec.pre (u, zf) u zf := by
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · change Readable zf (word u 53) 8; rw [u53]; exact kb₂.readable w.fs
    · change Readable zf (word u 4) 8; rw [u4]; exact kb₂.readable (frameWR w (by decide)).2
    · change (memLoad zf (word u 4) 64).toNat < _
      rw [u4, ← hzf, memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
        (kb₁.writable (frameWR w (by decide)).1)]
      decide
  obtain ⟨o', ⟨o0, o4, okb, otag, ostore⟩, cont⟩ := ProvableZdr.Llama2c.StepsLe.call errno_within func___mmap st12 hpre
  have accept : Frame.accepts (some ⟨64, 0x408395⟩) o'.tag = true := by
    rw [otag]; change Frame.accepts _ (some ⟨64, memLoad zf (word u 4) 64⟩) = true
    rw [u4, ← hzf, memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
      (kb₁.writable (frameWR w (by decide)).1)]
    simp [Frame.accepts]
  have p12 := cont _ accept (Thread.enter_of_blocks func___mmap (body := Fn.__mmap.b13 place___mmap)
    rfl o'.values o'.store [])
  rw [ostore] at p12
  -- block 13: `errno = ENOMEM`
  have e0 : word o'.values 0 = Musl.errnoSlotOf c.args c.mem := by
    change o'.values[0].get 64 = _
    rw [o0]; exact slot
  have wE : Writable image.code zf (word o'.values 0) 4 := by rw [e0]; exact kb₂.writable w.errno
  obtain ⟨v₄, st13, eq₄⟩ := m13_step o'.values zf [] wE
  rw [e0] at st13
  generalize hm₅ : memStore zf (Musl.errnoSlotOf c.args c.mem) (12 : BitVec 32) = m₅ at st13
  have kb₅ : KeptBytes zf m₅ [(Musl.errnoSlotOf c.args c.mem, 32 / 8)] := hm₅ ▸ KeptBytes.store _ _ _
  have kb₃ := kb₂.trans kb₅
  -- block 11: the return
  have g4 (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h4 : i ≠ 4) (h19 : i ≠ 19) :
      v₄[i] = u[i] := (eq₄ i hi h19).trans (okb.get i hi (by simp [h0, h4]))
  have sp₄ : word v₄ 4 = fbase c.args + BitVec.ofNat 64 0 + 8 := by
    rw [show word v₄ 4 = word o'.values 4 from congrArg (Value.get 64) (eq₄ 4 (by decide) (by decide))]
    change o'.values[4].get 64 = _
    rw [o4]; change word u 4 + 8 = _; rw [u4]
  have a40 : word v₄ 4 + 40 = fbase c.args + BitVec.ofNat 64 48 := by rw [sp₄]; bv_omega
  have a48 : word v₄ 4 + 48 = fbase c.args + BitVec.ofNat 64 56 := by rw [sp₄]; bv_omega
  have a56 : word v₄ 4 + 56 = word c.args 4 := by rw [sp₄, ← r64]; bv_omega
  have a64 : word v₄ 4 + 64 = word c.args 4 + 8 := by rw [sp₄, ← r64]; bv_omega
  have ld_kept : ∀ {a : Nat}, a + 8 ≤ 72 → 8 ≤ a →
      memLoad m₅ (fbase c.args + BitVec.ofNat 64 a) 64 = memLoad m₁ (fbase c.args + BitVec.ofNat 64 a) 64 := by
    intro a ha h8
    rw [← hm₅, memLoad_memStore_apart_kernel _ _ (by have := lowAt ha; simp only [Nat.reduceDiv]; omega)
      (Apart.of_space' kb₂.space (ES ha)), ← hzf, memLoad_memStore_apart_kernel _ _ (by
        have := lowAt ha; simp only [Nat.reduceDiv]; omega)
      (Apart.of_space' kb₁.space (FA ha (by decide) (by omega)))]
  have ret₅ : memLoad m₅ (word c.args 4) 64 = memLoad c.mem (word c.args 4) 64 := by
    rw [← r64]
    refine kb₃.load (by rw [r64]; omega) fun w' hw' => ?_
    simp only [List.mem_append, List.mem_singleton] at hw'
    rcases hw' with ((rfl | rfl) | rfl) | rfl
    · exact FA (by decide) (by decide) (by decide)
    · exact FA (by decide) (by decide) (by decide)
    · exact FA (by decide) (by decide) (by decide)
    · exact ES (by decide)
  have rd : ∀ {a : Nat}, a + 8 ≤ 64 → Readable m₅ (fbase c.args + BitVec.ofNat 64 a) 8 :=
    fun ha => kb₃.readable (frameWR w ha).2
  obtain ⟨o, st11, ostore', otag', o0', o3', o4', o12', ok'⟩ := m11_done v₄ m₅
    (by rw [a40]; exact rd (by decide)) (by rw [a48]; exact rd (by decide))
    (by rw [a56]; exact kb₃.readable w.ret)
    (by rw [a56, ret₅]; exact w.retLow)
  have ex11 := ExecWithin.doneAt (F := Fn.__mmap.ir place___mmap) func___mmap st11 (n := 5) (by decide)
  have path := ((ProvableZdr.Llama2c.StepsLe.blockAt func___mmap st0 (n := 5) (by decide)).trans
    ((ProvableZdr.Llama2c.StepsLe.blockAt func___mmap st1 (n := 3) (by decide)).trans
    (p12.trans (ProvableZdr.Llama2c.StepsLe.blockAt func___mmap st13 (n := 2) (by decide)))))
  refine ⟨o, (path.exec ex11).mono ?gbound, ⟨?gtag, ?grsp, ?gck⟩, o0',
    [(fbase c.args + BitVec.ofNat 64 56, 8)] ++ [(fbase c.args + BitVec.ofNat 64 48, 8)] ++
      [(fbase c.args + BitVec.ofNat 64 0, 8)] ++ [(Musl.errnoSlotOf c.args c.mem, 32 / 8)], ?gin, ?gkept, ?gerr⟩
  case gbound =>
    have : (Fn.__mmap.counts 12).length ≤ 1 := by decide
    change 5 + (3 + ((max 1 ((Fn.__mmap.counts 12).length - 0) + (3 + 1)) + 2)) + 5 ≤ 40
    omega
  case gtag =>
    rw [otag', a56, ret₅]; rfl
  case grsp =>
    rw [o4', a64]; rfl
  case gck =>
    have gv (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h3 : i ≠ 3) (h4 : i ≠ 4) (h12 : i ≠ 12)
        (h16 : i ≠ 16) (h19 : i ≠ 19) : word o.values i hi = word c.args i hi :=
      congrArg (Value.get 64) (((ok' i hi h0 h3 h4 h12 h16).trans (g4 i hi h0 h4 h19)).trans
        (gu i hi h0 h4 h16 h19))
    refine ⟨?_, gv 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ?_, gv 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      gv 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      gv 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
    · rw [o3', a40, ld_kept (by decide) (by decide), p48]
    · rw [o12', a48, ld_kept (by decide) (by decide), p56]
    · exact savedControls_of_eq
        (gv 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (by rw [((ok' 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (g4 39 (by decide) (by decide) (by decide) (by decide))).trans
          (gu 39 (by decide) (by decide) (by decide) (by decide) (by decide))])
  case gin =>
    intro w' hw'
    simp only [List.mem_append, List.mem_singleton] at hw'
    have fr : Musl.wrapperFrame c.args mmapDepth = (fbase c.args, 64) := rfl
    rcases hw' with ((rfl | rfl) | rfl) | rfl
    · refine ⟨_, List.mem_cons_self, ?_⟩; rw [fr]; have := fbase_add w (a := 56) (by decide); dsimp only; omega
    · refine ⟨_, List.mem_cons_self, ?_⟩; rw [fr]; have := fbase_add w (a := 48) (by decide); dsimp only; omega
    · refine ⟨_, List.mem_cons_self, ?_⟩; rw [fr]; have := fbase_add w (a := 0) (by decide); dsimp only; omega
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by dsimp only; omega⟩
  case gkept => rw [ostore']; exact kb₃
  case gerr =>
    rw [ostore', ← hm₅]
    exact memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (kb₂.writable w.errno)

/-- **The machine state after the call** (block 5), as the fix-up, the pops, `__syscall_ret` and
the return need it. -/
structure MReplyReady (c : Call) (v : Regs) (z : KernelData) : Prop where
  stack : word v 4 = fbase c.args + 8
  r12 : word v 12 = word c.args 7
  r3 : (word v 3).setWidth 32 = (word c.args 1).setWidth 32
  rest : KeepRest c.args v
  pop48 : Readable z (fbase c.args + BitVec.ofNat 64 48) 8
  pop56 : Readable z (fbase c.args + BitVec.ofNat 64 56) 8
  val48 : memLoad z (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3
  val56 : memLoad z (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 12
  retRead : Readable z c.rsp 8
  tag : memLoad z c.rsp 64 = c.ret
  low : c.ret.toNat < Memory.userLimit
  top : c.rsp = fbase c.args + 64
  errno : ∀ u : Regs, Musl.ErrorResult (word u 7) → word u 4 = c.rsp → word u 53 = word c.args 53 →
    Musl.SyscallRetErrorOk image.code (u, z)

theorem reply_kept {c : Call} {u : Regs} {o : CFG.Output Value KernelData Reg.count} {v : Regs}
    (rest : KeepRest c.args v) (k5 : word u 5 = word v 5) (k13 : word u 13 = word v 13)
    (k14 : word u 14 = word v 14) (k15 : word u 15 = word v 15) (kc : savedControls u = savedControls v)
    (k3 : word u 3 = word c.args 3) (k12 : word u 12 = word c.args 12)
    (ret : CalleeSavedKept u o.values) : CalleeSavedKept c.args o.values :=
  ⟨ret.1.trans k3, ret.2.1.trans (k5.trans rest.1), ret.2.2.1.trans k12,
    ret.2.2.2.1.trans (k13.trans rest.2.1), ret.2.2.2.2.1.trans (k14.trans rest.2.2.1),
    ret.2.2.2.2.2.1.trans (k15.trans rest.2.2.2.1), ret.2.2.2.2.2.2.trans (kc.trans rest.2.2.2.2)⟩

/-- **The continuation** returns through `__syscall_ret`: the fixed-up result or -1 with `errno`
set. -/
theorem mreply (c : Call) (v : Regs) (z : KernelData) (h : MReplyReady c v z) :
    ∃ o, ExecWithin image 30 (mBlock 5 Fn.__mmap.b5 v z []) o ∧ c.Returns o ∧
      word o.values 0 = (if Musl.ErrorResult (mmapFix c.args (word v 0)) then -1
        else mmapFix c.args (word v 0)) ∧
      KeptBytes z o.store [(c.rsp - 16, 8), (c.rsp - 32, 8),
        (Musl.errnoSlot z (word c.args 53), 4)] ∧
      (Musl.ErrorResult (mmapFix c.args (word v 0)) →
        memLoad o.store (Musl.errnoSlot z (word c.args 53)) 32 =
          (-(mmapFix c.args (word v 0))).setWidth 32) ∧
      (¬Musl.ErrorResult (mmapFix c.args (word v 0)) → o.store = z) := by
  obtain ⟨n, v', hn, path, f7, eqf⟩ := fix_path v z []
  have g (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h3 : i ≠ 3) (h7 : i ≠ 7) (h19 : i ≠ 19) :
      word v' i hi = word v i hi := congrArg (Value.get 64) (eqf i hi h0 h3 h7 h19)
  have sp' : word v' 4 = fbase c.args + 8 := (g 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.stack
  have a40 : word v' 4 + 40 = fbase c.args + BitVec.ofNat 64 48 := by rw [sp', BitVec.add_assoc]; rfl
  have a48 : word v' 4 + 48 = fbase c.args + BitVec.ofNat 64 56 := by rw [sp', BitVec.add_assoc]; rfl
  obtain ⟨u, st8, u4, u3, u12, equ⟩ := m8_step v' z [] (by rw [a40]; exact h.pop48) (by rw [a48]; exact h.pop56)
  have hu (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h3 : i ≠ 3) (h4 : i ≠ 4) (h7 : i ≠ 7)
      (h12 : i ≠ 12) (h19 : i ≠ 19) : word u i hi = word v i hi :=
    (congrArg (Value.get 64) (equ i hi h3 h4 h12)).trans (g i hi h0 h3 h7 h19)
  have u4' : word u 4 = c.rsp := by
    rw [u4, sp', h.top, BitVec.add_assoc]; rfl
  have u7 : word u 7 = mmapFix c.args (word v 0) := by
    rw [show word u 7 = word v' 7 from congrArg (Value.get 64) (equ 7 (by decide) (by decide) (by decide) (by decide)),
      f7, fixOf_eq h.r12 h.r3]
  have u53 : word u 53 = word c.args 53 := by
    rw [hu 53 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact congrArg Prod.fst h.rest.2.2.2.2
  have u3' : word u 3 = word c.args 3 := by rw [u3, a40, h.val48]
  have u12' : word u 12 = word c.args 12 := by rw [u12, a48, h.val56]
  have pre : (Musl.syscallRetSpec image.code).pre (u, z) u z := by
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · change Readable z (word u 4) 8; rw [u4']; exact h.retRead
    · change (memLoad z (word u 4) 64).toNat < _; rw [u4', h.tag]; exact h.low
    · intro err; exact h.errno u err u4' u53
  obtain ⟨t, o, entered, exec, post⟩ := Stdio.syscallRet_within (u, z) u z pre
  have st8' : (mBlock 8 Fn.__mmap.b8 v' z []).blockStep image = .next t := by
    rw [st8, entered]; rfl
  obtain ⟨ret, value, frame, err, ok⟩ := Stdio.syscallRet_post ⟨u, z⟩ post
  have l8 : (Fn.__mmap.counts 8).length ≤ 4 := by decide
  refine ⟨o, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have e := (StepsLe.exec ⟨n, Nat.le_refl _, path⟩ (ExecWithin.next func___mmap st8' exec))
    refine e.mono ?_
    change n + (max 1 ((Fn.__mmap.counts 8).length - 0) + 14) ≤ 30
    omega
  · rw [ret.1]; change some (⟨64, memLoad z (word u 4) 64⟩ : Value) = _; rw [u4', h.tag]
  · rw [ret.2.1]; change word u 4 + 8 = _; rw [u4']
  · exact reply_kept h.rest (hu 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hu 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hu 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hu 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (savedControls_of_eq (u53.trans (congrArg Prod.fst h.rest.2.2.2.2).symm)
        (by rw [show u[39] = v[39] from (equ 39 (by decide) (by decide) (by decide) (by decide)).trans
          (eqf 39 (by decide) (by decide) (by decide) (by decide) (by decide))]))
      u3' u12' ret.2.2
  · rw [value, u7]
  · have ranges : Stdio.errnoWrites ⟨u, z⟩ = [(c.rsp - 16, 8), (c.rsp - 32, 8),
        (Musl.errnoSlot z (word c.args 53), 4)] := by
      change [(word u 4 - 16, 8), (word u 4 - 32, 8), (Musl.errnoSlot z (word u 53), 4)] = _
      rw [u4', u53]
    rw [← ranges]; exact frame
  · intro bad; rw [← u7] at bad; have e := err bad; rw [u53, u7] at e; exact e
  · intro good; rw [← u7] at good; exact ok good

/-! ## The bytes the call keeps -/

/-- The bytes an anonymous `mmap` keeps, of the entry's kernel data: those mapped there, outside the
range of a `MAP_FIXED` call. -/
def MmapKeeps (c : Call) (x : Nat) : Prop :=
  (∃ mp, (Memory.space c.mem).mappingAt? x = some mp) ∧
    ((mmapArgs c.args).flags = 0x32 →
      Basic.Space.Outside ((word c.args 7).toNat / BackingStore.pageSize) (Range.pageCount (word c.args 6)) x)

/-- `z` maps the bytes of `S` as `m` does, and they hold the same values. -/
structure View (m z : KernelData) (S : Nat → Prop) : Prop where
  maps : MapsOn m z S
  bytes : ∀ x, S x → Memory.byte (Memory.space z) z.backing x = Memory.byte (Memory.space m) m.backing x

namespace View

variable {m z z' : KernelData} {S : Nat → Prop}

theorem of_eq (hs : z.currentSpace? = m.currentSpace?) (hb : z.backing = m.backing) : View m z S :=
  have e : Memory.space z = Memory.space m := by unfold Memory.space; rw [hs]
  ⟨MapsOn.of_space e, fun _ _ => by rw [e, hb]⟩

theorem trans (h : View m z S) (h' : View z z' S) : View m z' S :=
  ⟨h.maps.trans h'.maps, fun x hx => (h'.bytes x hx).trans (h.bytes x hx)⟩

theorem load (h : View m z S) {a : BitVec 64} {n : Nat} (low : a.toNat + n / 8 ≤ Memory.userLimit)
    (covered : Covers S a (n / 8)) : memLoad z a n = memLoad m a n := by
  apply memLoad_congr
  intro i hi
  have atByte := toNat_add_ofNat low hi
  have lim : (a + BitVec.ofNat 64 i).toNat < Memory.userLimit := by omega
  rw [memByte_kernel _ _ lim, memByte_kernel _ _ lim, atByte]
  exact h.bytes _ (covered i hi)

end View

/-- **An anonymous `mmap` effect keeps the bytes it keeps**: mapped, outside a `MAP_FIXED` range,
on allocated backing pages. -/
theorem effect_view {y : KernelData} {task : Task} {sp : AddressSpace} (ht : y.currentTask? = some task)
    (hs : y.currentSpace? = some sp) (valid : Basic.Space.RegionsOk sp)
    (alloc : ∀ x p off, Memory.location (Memory.space y) x = some (p, off) → p < y.backing.nextPage)
    (a : Mmap.Arguments) (flags : a.flags = 0x22 ∨ a.flags = 0x32)
    (choice : Mmap.Choice sp y.placementFloor a (.ofAnonymous a)) (T : Nat → Prop) (hT : ∀ x, T x → (∃ mp, sp.mappingAt? x = some mp) ∧
      (a.flags = 0x32 → Basic.Space.Outside (a.addressHint.toNat / BackingStore.pageSize)
        (Range.pageCount a.length) x)) :
    View y (Mmap.effect y task.space sp a choice).kernel T ∧
      ∃ sp', (Mmap.effect y task.space sp a choice).kernel.space? task.space = some sp' := by
  have found : y.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?, ht, Option.bind_some] using hs
  obtain ⟨maps, back, sp', hsp'⟩ := mmap_effect_maps ht found valid a flags choice
  have mp : MapsOn y (Mmap.effect y task.space sp a choice).kernel T :=
    fun x hx => maps x (hT x hx).1 (hT x hx).2
  refine ⟨⟨mp, fun x hx => ?_⟩, sp', hsp'⟩
  unfold Memory.byte
  rw [mp.location hx]
  cases hl : Memory.location (Memory.space y) x with
  | none => rfl
  | some cell =>
    obtain ⟨p, off⟩ := cell
    exact back p (alloc x p off hl) off (LinuxUserProofs.Memory.location_offset _ _ _ _ hl)

/-- At a pending call, the Img.code is in the caller's address space (`Agrees`' `SpaceOk`). -/
theorem codeIn_of_pending {K : Knows} {L : Lifting image K} {y : VM.State image} {tid : Tid}
    {f : Sym} {site cont : Nat} {s : List (Frame KernelData)} {regs : Regs} (agree : Agrees L y)
    (hp : PendingCall y tid f site cont s regs) {task : Task}
    (ht : y.machine.external.task? tid = some task) : CodeInSpace image y.machine.external task.space := by
  obtain ⟨sid, code, shared⟩ := (agree.machine ⟨tid, _, hp.position⟩).1
  obtain ⟨task', ht', hsp⟩ := shared tid _ hp.position
  rw [ht] at ht'; cases ht'
  rw [hsp]; exact code

theorem off_le {a : BitVec 64} {n x : Nat} (lo : a.toNat ≤ x) (hi : x < a.toNat + n) :
    ∃ i, i < n ∧ x = a.toNat + i := ⟨x - a.toNat, by omega, by omega⟩

/-- The bytes `__mmap` must keep are kept: mapped at the entry (the Img.code too, at a pending call),
outside a `MAP_FIXED` range (`fixed`; a call without `MAP_FIXED` has it vacuously). -/
theorem keeps_of {c : Call} (w₀ : Musl.WrapperEntry image.code c.args c.mem mmapDepth)
    (fixed : (mmapArgs c.args).flags = 0x32 → ∀ x, MmapKept c.args c.mem x →
      Basic.Space.Outside ((word c.args 7).toNat / BackingStore.pageSize) (Range.pageCount (word c.args 6)) x)
    (code : ∀ b ∈ image.code, ∃ mp, (Memory.space c.mem).mappingAt? b.1.toNat = some mp) :
    ∀ x, MmapKept c.args c.mem x → MmapKeeps c x := by
  have w := w₀
  have t := top64 w
  intro x hx
  refine ⟨?_, fun h32 => fixed h32 x hx⟩
  rcases hx with ⟨b, hb, rfl⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact code b hb
  · have b : word c.args 4 - BitVec.ofNat 64 mmapDepth = fbase c.args := rfl
    rw [b] at lo
    by_cases hf : x < (fbase c.args).toNat + 64
    · obtain ⟨i, hi', rfl⟩ := off_le lo hf
      obtain ⟨mp, hmp, -⟩ := w.frame.2.2 i hi'
      exact ⟨mp, hmp⟩
    · obtain ⟨i, hi', rfl⟩ := off_le (a := word c.args 4) (n := 8) (by omega) hi
      obtain ⟨mp, hmp, -⟩ := w.ret.2 i hi'
      exact ⟨mp, hmp⟩
  · obtain ⟨i, hi', rfl⟩ := off_le lo hi
    obtain ⟨mp, hmp, -⟩ := w.fs.2 i hi'
    exact ⟨mp, hmp⟩
  · obtain ⟨i, hi', rfl⟩ := off_le lo hi
    obtain ⟨mp, hmp, -⟩ := w.errno.2.1 i hi'
    exact ⟨mp, hmp⟩

theorem sub16 (x : BitVec 64) : x + 64 - 16 = x + BitVec.ofNat 64 48 := by bv_omega
theorem sub32 (x : BitVec 64) : x + 64 - 32 = x + BitVec.ofNat 64 32 := by bv_omega
theorem add64 (x : BitVec 64) : x + 64 = x + BitVec.ofNat 64 64 := rfl

/-- **`__syscall_ret`'s error path, tail-called at the entry's RSP**, at kernel data `k` that maps
the kept bytes as the entry's did. -/
theorem errorOk64 {c : Call} (w : Musl.WrapperEntry image.code c.args c.mem mmapDepth)
    {S : Nat → Prop} (cover : ∀ x, MmapKept c.args c.mem x → S x) {k : KernelData}
    (hmap : MapsOn c.mem k S) {u : Regs} (u4 : word u 4 = c.rsp) (u53 : word u 53 = word c.args 53)
    (slot : Musl.errnoSlot k (word c.args 53) = Musl.errnoSlotOf c.args c.mem) :
    Musl.SyscallRetErrorOk image.code (u, k) := by
  have text := coverText64 w cover
  have top : c.rsp = fbase c.args + 64 := (BitVec.sub_add_cancel _ _).symm
  have lo := fbase_low w
  have W {a} (h : a + 8 ≤ 64) := hmap.writable text (coverFrame w cover (a := a) (n := 8) (by omega))
    (frameWR w (a := a) (n := 8) h).1
  have R {a} (h : a + 8 ≤ 64) := hmap.readable (coverFrame w cover (a := a) (n := 8) (by omega))
    (frameWR w (a := a) (n := 8) h).2
  have lowAt {a} (h : a + 8 ≤ 72) : (fbase c.args + BitVec.ofNat 64 a).toNat + 8 ≤ Memory.userLimit := by
    have := fbase_add w (a := a) (by omega)
    have r : (word c.args 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
    have := top64 w; omega
  have Sa {a b} (ha : a + 8 ≤ 72) (hb : b + 8 ≤ 72) (sep : a + 8 ≤ b ∨ b + 8 ≤ a) :=
    hmap.apart (lowAt ha) (lowAt hb) (coverFrame w cover ha) (coverFrame w cover hb)
      (frameApart w (n := 8) (n' := 8) ha hb sep)
  have fa := w.fsApart
  change Apart c.mem (word c.args 53) 8 (fbase c.args) 72 at fa
  have ea := w.errnoApart
  change Apart c.mem (Musl.errnoSlotOf c.args c.mem) 4 (fbase c.args) 72 at ea
  have F {a} (h : a + 8 ≤ 72) : Apart k (word c.args 53) 8 (fbase c.args + BitVec.ofNat 64 a) 8 := by
    have e := fbase_add w (a := a) (by omega)
    have r : (word c.args 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
    have := top64 w
    exact hmap.apart w.fs.1 (lowAt h) (coverFs64 cover) (coverFrame w cover h)
      (fa.sub (by omega) (by omega) (by omega))
  have E {a} (h : a + 8 ≤ 72) : Apart k (Musl.errnoSlotOf c.args c.mem) 4 (fbase c.args + BitVec.ofNat 64 a) 8 := by
    have e := fbase_add w (a := a) (by omega)
    have r : (word c.args 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
    have := top64 w
    exact hmap.apart w.errno.1 (lowAt h) (coverSlot64 cover) (coverFrame w cover h)
      (ea.sub (by omega) (by omega) (by omega))
  have r16 : word u 4 - 16 = fbase c.args + BitVec.ofNat 64 48 := by rw [u4, top, sub16]
  have r32 : word u 4 - 32 = fbase c.args + BitVec.ofNat 64 32 := by rw [u4, top, sub32]
  have r0 : word u 4 = fbase c.args + BitVec.ofNat 64 64 := by rw [u4, top, add64]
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
    rw [r16, u53]
    intro x hx y hy; obtain rfl := List.mem_singleton.mp hy
    rcases List.mem_cons.mp hx with rfl | h
    · exact F (by decide)
    · obtain rfl := List.mem_singleton.mp h; rw [r0]; exact Sa (by decide) (by decide) (by decide)
  · change Musl.ApartAll k [word u 53, word u 4 - 16, word u 4] [(word u 4 - 32, 8)]
    rw [r32, r16, u53]
    intro x hx y hy; obtain rfl := List.mem_singleton.mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact F (by decide)
    · exact Sa (by decide) (by decide) (by decide)
    · rw [r0]; exact Sa (by decide) (by decide) (by decide)
  · change Musl.ApartAll k [word u 4] [(Musl.errnoSlot k (word u 53), 4)]
    rw [u53, slot, r0]
    intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy
    exact (E (by decide)).symm

/-- **The continuation's needs, after the call**, from the frame written before it and the view
the call leaves of the kept bytes. -/
theorem mreplyReady_of {c : Call} (w₀ : Musl.WrapperEntry image.code c.args c.mem mmapDepth)
    (fixed : (mmapArgs c.args).flags = 0x32 → ∀ x, MmapKept c.args c.mem x →
      Basic.Space.Outside ((word c.args 7).toNat / BackingStore.pageSize) (Range.pageCount (word c.args 6)) x)
    (code : ∀ b ∈ image.code, ∃ mp, (Memory.space c.mem).mappingAt? b.1.toNat = some mp)
    {m₄ z : KernelData} (kept : KeptBytes c.mem m₄ [(fbase c.args, 64)])
    (p56 : memLoad m₄ (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 12)
    (p48 : memLoad m₄ (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3)
    (view : View m₄ z (MmapKeeps c)) {v : Regs} (sp : word v 4 = fbase c.args + 8)
    (r12 : word v 12 = word c.args 7) (r3 : (word v 3).setWidth 32 = (word c.args 1).setWidth 32)
    (rest : KeepRest c.args v) :
    MReplyReady c v z ∧ Musl.errnoSlot z (word c.args 53) = Musl.errnoSlotOf c.args c.mem := by
  have w := w₀
  have cover := keeps_of w₀ fixed code
  have hmap : MapsOn c.mem z (MmapKeeps c) := (MapsOn.of_space kept.space).trans view.maps
  have top : c.rsp = fbase c.args + BitVec.ofNat 64 64 := (BitVec.sub_add_cancel _ _).symm
  have t := top64 w
  have r : (word c.args 4).toNat + 8 ≤ Memory.userLimit := w.ret.1
  have lo := fbase_low w
  have e0 : fbase c.args + BitVec.ofNat 64 0 = fbase c.args := BitVec.add_zero _
  have far {a : BitVec 64} {n : Nat} (h : Apart c.mem a n (fbase c.args) 64) :
      ∀ w' ∈ [(fbase c.args, 64)], Apart c.mem a n w'.1 w'.2 := by
    intro w' hw'; obtain rfl := List.mem_singleton.mp hw'; exact h
  have fa := w.fsApart
  change Apart c.mem (word c.args 53) 8 (fbase c.args) 72 at fa
  have fa64 : Apart c.mem (word c.args 53) 8 (fbase c.args) 64 :=
    fa.sub (by omega) (Nat.le_refl _) (by omega)
  have slot : Musl.errnoSlot z (word c.args 53) = Musl.errnoSlotOf c.args c.mem := by
    unfold Musl.errnoSlot Musl.errnoSlotOf Musl.errnoSlot
    rw [view.load w.fs.1 (coverFs64 cover), kept.load w.fs.1 (far fa64)]; rfl
  have retAp : Apart c.mem c.rsp 8 (fbase c.args) 64 := by
    have h := frameApart w (a := 64) (b := 0) (n := 8) (n' := 64) (by decide) (by decide) (by decide)
    rw [e0] at h; rw [top]; exact h
  refine ⟨⟨sp, r12, r3, rest,
    hmap.readable (coverFrame w cover (by decide)) (frameWR w (a := 48) (n := 8) (by decide)).2,
    hmap.readable (coverFrame w cover (by decide)) (frameWR w (a := 56) (n := 8) (by decide)).2,
    ?_, ?_, ?_, ?_, w.retLow, (BitVec.sub_add_cancel _ _).symm, ?_⟩, slot⟩
  · rw [view.load (frameWR w (a := 48) (n := 8) (by decide)).2.1 (coverFrame w cover (by decide)), p48]
  · rw [view.load (frameWR w (a := 56) (n := 8) (by decide)).2.1 (coverFrame w cover (by decide)), p56]
  · have cv : Covers (MmapKeeps c) c.rsp 8 := by rw [top]; exact coverFrame w cover (by decide)
    exact hmap.readable cv w.ret
  · have cv : Covers (MmapKeeps c) c.rsp 8 := by rw [top]; exact coverFrame w cover (by decide)
    rw [view.load w.ret.1 cv, kept.load w.ret.1 (far retAp)]; rfl
  · intro u _ u4 u53
    exact errorOk64 w cover hmap u4 u53 slot

/-! ## The contract -/

set_option maxRecDepth 8192 in
theorem msite : SysCall image "__mmap" (Fn.__mmap.ir place___mmap) 4 5 :=
  ⟨func___mmap, ⟨rfl, _, rfl, rfl⟩, 0x408342, Image.blockAddr_of_entry entry___mmap 4,
    Image.blockAddr_of_entry entry___mmap 5⟩

theorem mpost_kept {c : Call} {rs : List (KernelState × Decision)}
    (out : CFG.Output Value KernelData Reg.count) :
    ExpiryKeeps (fun k => mmapSpec.post c {out with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd
    (⟨t, s, d, value, k', cur, hrs, before, call, outc, ret, rax, errno, after, pushed, ⟨task, ph, W,
      found, inW, stored⟩, cmap⟩ | ⟨hrs, len, ret, rax, err, W, inW, stored⟩)
  · exact .inl ⟨t, s, d, value, k', cur, hrs, before, call, outc, ret, rax,
      fun h => (memLoad_expiredKernel ..).trans (errno h),
      Musl.CallsKeptApart.expiredKernel after file opened state deadline time hf ht hd, pushed,
      ⟨task, ph, W, found, inW, stored.expiredKernel time hf ht hd⟩, cmap⟩
  · exact .inr ⟨hrs, len, ret, rax, (memLoad_expiredKernel ..).trans err, W, inW,
      stored.expiredKernel time hf ht hd⟩

/-- **A returned anonymous `mmap` changes only the caller's address space**, keeping the Img.code in it
(the Img.code is mapped, outside a `MAP_FIXED` range), and the armed timers. -/
theorem moutcome_spaceReturn {y k' : KernelData} {tid : Tid} {raw : RawArguments} {value : BitVec 64}
    (out : MmapOutcome y raw value k') (cur : y.current = some tid)
    (valid : ∀ sp, y.currentSpace? = some sp → Basic.Space.RegionsOk sp)
    (alloc : ∀ x p off, Memory.location (Memory.space y) x = some (p, off) → p < y.backing.nextPage)
    (flags : (Mmap.Arguments.decode raw).flags = 0x22 ∨ (Mmap.Arguments.decode raw).flags = 0x32)
    (fixedCode : (Mmap.Arguments.decode raw).flags = 0x32 → ∀ b ∈ image.code, Basic.Space.Outside
      ((Mmap.Arguments.decode raw).addressHint.toNat / BackingStore.pageSize)
      (Range.pageCount (Mmap.Arguments.decode raw).length) b.1.toNat) :
    SpaceReturn image y k' tid ∧ armedCount k' = armedCount y := by
  obtain ⟨task, sp, ht, hs, choice, rfl, rfl⟩ := out
  obtain ⟨o, -, ct, cu, tk, pr⟩ := mmap_effect_keep y task.space sp (.decode raw) choice
  refine ⟨⟨cu, tk, pr, ?_⟩, by unfold armedCount armedTimers; rw [o]⟩
  rintro task' htask' ⟨space, hspace, hcode⟩
  have same : task' = task := by
    have h : y.currentTask? = some task' := by
      simp only [KernelData.currentTask?, cur, Option.bind_some, htask']
    rw [ht] at h; exact (Option.some.inj h).symm
  subst same
  have found : y.space? task'.space = some sp := by
    simpa only [KernelData.currentSpace?, ht, Option.bind_some] using hs
  rw [found] at hspace; cases hspace
  let T := fun x => ∃ b ∈ image.code, b.1.toNat = x
  obtain ⟨view, sp', hsp'⟩ := effect_view ht hs (valid sp hs) alloc _ flags choice T
    (fun x ⟨b, hb, hx⟩ => by
      subst hx
      obtain ⟨-, mp, hmp, -, -⟩ := hcode b hb
      exact ⟨⟨mp, hmp⟩, fun h32 => fixedCode h32 b hb⟩)
  have cur' : (Mmap.effect y task'.space sp (.decode raw) choice).kernel.currentSpace? = some sp' := by
    simp only [KernelData.currentSpace?, ct, ht, Option.bind_some, hsp']
  have ms : Memory.space (Mmap.effect y task'.space sp (.decode raw) choice).kernel = sp' := by
    simp only [Memory.space, cur', Option.getD_some]
  have my : Memory.space y = sp := by simp only [Memory.space, hs, Option.getD_some]
  refine ⟨sp', hsp', fun x hx => ?_⟩
  obtain ⟨low, mp, hmp, hexec, hbyte⟩ := hcode x hx
  have hm := view.maps x.1.toNat ⟨x, hx, rfl⟩
  rw [ms, my] at hm
  refine ⟨low, mp, hm ▸ hmp, hexec, ?_⟩
  have hb := view.bytes x.1.toNat ⟨x, hx, rfl⟩
  rw [ms, my] at hb
  exact hb.trans hbyte

set_option maxHeartbeats 800000 in
/-- **Every reply to the pending `mmap`**: some reply goes on, and every accepted reply runs the
continuation to `__mmap`'s return (through `__syscall_ret`), where the postcondition holds. -/
theorem mpending_df {flagAt : Call → Value} {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α} {c : Call} {s : List (Frame KernelData)}
    (pre : MmapPre c c.args c.mem) (cur : c.mem.current = some tid) {v raw : Regs} {m₄ : KernelData}
    (kept : KeptBytes c.mem m₄ [(fbase c.args, 64)])
    (p56 : memLoad m₄ (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 12)
    (p48 : memLoad m₄ (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3)
    (h0 : word v 0 = 9) (h7 : word v 7 = word c.args 7) (h6 : word v 6 = word c.args 6)
    (h2 : word v 2 = ((word c.args 2).setWidth 32).signExtend 64)
    (h10 : word v 10 = ((word c.args 1).setWidth 32).signExtend 64)
    (h8 : word v 8 = ((word c.args 8).setWidth 32).signExtend 64) (h9 : word v 9 = word c.args 9)
    (h3 : word v 3 = ((word c.args 1).setWidth 32).setWidth 64) (h12 : word v 12 = word c.args 7)
    (h4 : word v 4 = fbase c.args + 8) (rest : KeepRest c.args v)
    (flag : v[22] = flagAt c)
    (hraw : ∀ i (hi : i < Reg.count), Live (Fn.__mmap.live 4) i → raw[i] = v[i])
    {y : VM.State image} {regs : Regs} {k₀ : KernelData}
    (atCall : CallAt L tid raw (Fn.__mmap.ir place___mmap) "__mmap" 4 5 s
      (TimersExpired m₄) y regs k₀) :
    ReplyEvery K tid y ∧ ∀ answers z u, (linuxUserVM image K).step y (.reply answers) = .next z [] →
      Running z tid u → CallsSegment L tid obs (CallsEnd image (withDirection mmapSpec flagAt) c s tid obs acc) 30
        (acc ++ obs y.machine (.reply answers)) u := by
  have same (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__mmap.live 4) i) : regs[i] = v[i] :=
    (atCall.live i hi h).trans (hraw i hi h)
  have sw (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__mmap.live 4) i) : word regs i hi = word v i hi :=
    congrArg (Value.get 64) (same i hi h)
  have num : callNumber regs = Mmap.number := by
    change word regs 0 &&& 0xffffffff = 9
    rw [sw 0 (by decide) (by decide), h0]; rfl
  have rawOk : MmapRaw c.args (callArguments regs) := by
    change (⟨word regs 7, word regs 6, word regs 2, word regs 10, word regs 8, word regs 9⟩ :
      Mmap.Arguments) = mmapArgs c.args
    rw [sw 7 (by decide) (by decide), sw 6 (by decide) (by decide), sw 2 (by decide) (by decide),
      sw 10 (by decide) (by decide), sw 8 (by decide) (by decide), sw 9 (by decide) (by decide),
      h7, h6, h2, h10, h8, h9]
    rfl
  obtain ⟨bk, hbk⟩ := kept.1
  have cur₄ : m₄.current = some tid := by rw [hbk]; exact cur
  have ready₄ : Musl.CallsReady m₄ := by
    have r := pre.entry.ready
    rw [hbk]; exact ⟨r.quiet, ⟨r.kvm.files, r.kvm.vms⟩, r.noHandler⟩
  obtain ⟨ycur, yspace, yback, yready, task, ytask, ycurTask⟩ :=
    callFacts atCall.ready atCall.phase cur₄ ready₄
  have sp₄ : m₄.currentSpace? = c.mem.currentSpace? := by rw [hbk]; rfl
  obtain ⟨sp, hsp⟩ := pre.space
  have ys : y.machine.external.currentSpace? = some sp := yspace.trans (sp₄.trans hsp)
  have yms : Memory.space y.machine.external = Memory.space c.mem := by
    unfold Memory.space; rw [yspace, sp₄]
  have yvalid : ∀ sp', y.machine.external.currentSpace? = some sp' → Basic.Space.RegionsOk sp' :=
    fun sp' h => pre.valid sp' (sp₄.symm.trans (yspace.symm.trans h))
  have yalloc : ∀ x p off, Memory.location (Memory.space y.machine.external) x = some (p, off) →
      p < y.machine.external.backing.nextPage := by
    intro x p off hl
    rw [yms] at hl
    rw [yback, kept.nextPage]
    exact pre.alloc x p off hl
  have flags : (Mmap.Arguments.decode (callArguments regs)).flags = 0x22 ∨
      (Mmap.Arguments.decode (callArguments regs)).flags = 0x32 := by rw [rawOk]; exact pre.flags
  have anon : AnonFlags (callArguments regs).arg4 := flags
  have hint : (Mmap.Arguments.decode (callArguments regs)).flags = 0x32 →
      Errno.restartCode? (Mmap.Arguments.decode (callArguments regs)).addressHint = none := by
    rw [rawOk]; exact pre.fixedHint
  have codeY := codeIn_of_pending atCall.agrees atCall.pending ytask
  have codeMapped : ∀ b ∈ image.code, ∃ mp, (Memory.space c.mem).mappingAt? b.1.toNat = some mp := by
    obtain ⟨space, hspace, hcode⟩ := codeY
    have e : Memory.space y.machine.external = space := by
      simp only [Memory.space, KernelData.currentSpace?, ycurTask, Option.bind_some, hspace,
        Option.getD_some]
    intro b hb
    obtain ⟨-, mp, hmp, -, -⟩ := hcode b hb
    rw [← yms, e]; exact ⟨mp, hmp⟩
  have fixedCode : (Mmap.Arguments.decode (callArguments regs)).flags = 0x32 → ∀ b ∈ image.code,
      Basic.Space.Outside ((Mmap.Arguments.decode (callArguments regs)).addressHint.toNat / BackingStore.pageSize)
        (Range.pageCount (Mmap.Arguments.decode (callArguments regs)).length) b.1.toNat := by
    rw [rawOk]; exact fun h32 b hb => pre.fixedOutside h32 _ (.inl ⟨b, hb, rfl⟩)
  let R := fun value k' => MmapOutcome y.machine.external (callArguments regs) value k'
  have hexec : ∀ answers, (∃ err, Syscalls.execute y.machine.external Mmap.number
      (callArguments regs) answers profileCpu = .error (.input err)) ∨ ∃ value k', R value k' ∧
      Syscalls.execute y.machine.external Mmap.number (callArguments regs) answers profileCpu =
        .ok ⟨.returns value, k', []⟩ := by
    intro answers
    rcases mmapAnon_every y.machine.external task sp (callArguments regs) answers profileCpu
      ycurTask ys yready.kvm anon with err | ⟨choice, hok⟩
    · exact .inl err
    · exact .inr ⟨_, _, ⟨task, sp, ycurTask, ys, choice, rfl, rfl⟩, hok⟩
  have facts (value : BitVec 64) (k' : KernelData) (hR : R value k') :=
    moutcome_spaceReturn hR ycur yvalid yalloc flags fixedCode
  have hb : (Fn.__mmap.ir place___mmap).blocks 5 = some (Fn.__mmap.b5 place___mmap) := rfl
  have haddr : image.blockAddr "__mmap" 5 = some 0x408344 := Image.blockAddr_of_entry entry___mmap 5
  have enomem : (Mmap.Form.ofAnonymous (.decode (callArguments regs))).mayFailWith
      (.decode (callArguments regs)) .ENOMEM = true := by
    apply Bool.or_eq_true_iff.mpr
    left
    unfold Mmap.Form.ofAnonymous
    split <;> rfl
  have hhandler := yready.noHandler tid 0x408344
  refine ⟨replyEvery_space atCall.agrees atCall.pending atCall.alone R yready.quiet num hexec
    (fun value k' hR => (facts value k' hR).1) (fun _ _ hR => hR.noRestart flags hint)
    (fun value k' hR => Nat.le_of_eq (facts value k' hR).2)
    ⟨_, _, _, ⟨task, sp, ycurTask, ys, .failed .ENOMEM enomem, rfl, rfl⟩,
      mmapAnon_some y.machine.external task sp (callArguments regs) profileCpu ycurTask ys yready.kvm
        anon .ENOMEM enomem⟩ func___mmap hb haddr hhandler, ?_⟩
  intro answers z u step running
  rcases hexec answers with ⟨err, hrej⟩ | ⟨value, k', hR, hok⟩
  · rw [atCall.pending.reply_input yready.quiet (by rw [num]; exact hrej)] at step
    cases step
  obtain ⟨scope, z', regsRet, returned⟩ := reply_space_ok atCall.agrees atCall.pending yready.quiet
    num hok (hR.noRestart flags hint) (facts value k' hR).1 func___mmap hb haddr hhandler
  rw [returned.step] at step
  cases step
  rw [← returned.running.thread_eq running]
  have sc (i : Nat) (hi : i < Reg.count) (h : Live (Fn.__mmap.live 4) i) (n0 : i ≠ 0)
      (n1 : i ≠ 1) (n11 : i ≠ 11) : word scope i hi = word v i hi :=
    (congrArg (Value.get 64) (regsRet.2 i hi n0 n1 n11)).trans (sw i hi h)
  have s4 : word scope 4 = fbase c.args + 8 :=
    (sc 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4
  have s12 : word scope 12 = word c.args 7 :=
    (sc 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12
  have s3 : (word scope 3).setWidth 32 = (word c.args 1).setWidth 32 := by
    rw [sc 3 (by decide) (by decide) (by decide) (by decide) (by decide), h3]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have srest : KeepRest c.args scope := rest.trans
    ⟨sc 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      sc 13 (by decide) (by decide) (by decide) (by decide) (by decide),
      sc 14 (by decide) (by decide) (by decide) (by decide) (by decide),
      sc 15 (by decide) (by decide) (by decide) (by decide) (by decide),
      savedControls_of_eq (sc 53 (by decide) (by decide) (by decide) (by decide) (by decide))
        (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32))
          ((regsRet.2 39 (by decide) (by decide) (by decide) (by decide)).trans
            (same 39 (by decide) (by decide))))⟩
  have s0 : word scope 0 = value := congrArg (Value.get 64) regsRet.1
  obtain ⟨sret, -⟩ := facts value k' hR
  have kcur : k'.current = some tid := sret.current.trans ycur
  obtain ⟨zspace, zback⟩ := PhaseChanged.memory returned.store kcur
  obtain ⟨task', sp', ht', hs', choice, hv, hk⟩ := hR
  have view : View m₄ z.machine.external (MmapKeeps c) := by
    have v1 : View m₄ y.machine.external (MmapKeeps c) := View.of_eq yspace yback
    have v2 := (effect_view ht' hs' (yvalid sp' hs') yalloc _ flags choice (MmapKeeps c) (by
      intro x ⟨⟨mp, hmp⟩, hfx⟩
      have e : Memory.space y.machine.external = sp' := by
        simp only [Memory.space, hs', Option.getD_some]
      refine ⟨⟨mp, by rw [← e, yms]; exact hmp⟩, ?_⟩
      rw [rawOk]; exact hfx)).1
    rw [← hk] at v2
    exact (v1.trans v2).trans (View.of_eq zspace zback)
  obtain ⟨ready, slot⟩ := mreplyReady_of pre.entry pre.fixedOutside codeMapped kept p56 p48 view s4 s12 s3 srest
  obtain ⟨o, path, ret, rax, footprint, errno, good⟩ := mreply c scope z.machine.external ready
  have entry : Thread.enter image "__mmap" 5 scope z.machine.external [] =
      some (mBlock 5 Fn.__mmap.b5 scope z.machine.external []) := by
    rw [Thread.enter_of_func func___mmap]; rfl
  have dir := Stdio.Direction.exec path.exec (show Stdio.Direction.Start scope[22] _ from
    ⟨"__mmap", 5, scope, z.machine.external, [], by decide, trivial, rfl, entry⟩)
  have fromReply := (regsRet.2 22 (by decide) (by decide) (by decide) (by decide)).trans
    (same 22 (by decide) (by decide))
  have outputDF := dir.trans (fromReply.trans flag)
  have obsEq : acc ++ obs y.machine (.reply answers) =
      acc ++ callsObserved obs [(y.machine, .reply answers)] := by simp [callsObserved]
  rw [obsEq]
  refine tail_returned (t := mBlock 5 Fn.__mmap.b5 scope z.machine.external []) path rfl
    (fun loc => loc "__mmap" _ 5 _ func___mmap hb) ?_ (fun out k file opened st deadline time hf ht hd h =>
      ⟨mpost_kept out k file opened st deadline time hf ht hd h.1, h.2⟩)
  refine ⟨?_, outputDF⟩
  have w := pre.entry
  have top : c.rsp = fbase c.args + 64 := (BitVec.sub_add_cancel _ _).symm
  have lo := fbase_low w
  refine .inl ⟨tid, y.machine, .reply answers, value, k', cur, rfl, ?_,
    ⟨callArguments regs, rawOk, ?_, answers, rfl, hok⟩,
    ⟨callArguments regs, rawOk, ⟨task', sp', ht', hs', choice, hv, hk⟩⟩, ret, ?_, ?_, ?_,
    ⟨m₄, k₀, kept, atCall.ready, atCall.phase⟩, ?inR, codeMapped⟩
  case inR =>
    obtain ⟨task'', ph, found, -, -, hz⟩ := returned.store
    refine ⟨task'', ph, _, found, ?_, ⟨o.store, by rw [← hz]; exact footprint, .refl _⟩⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have f48 := fbase_add w (a := 48) (by decide)
    have f32 := fbase_add w (a := 32) (by decide)
    have f64 := fbase_add w (a := 64) (by decide)
    rcases hr with rfl | rfl | rfl
    · refine ⟨_, List.mem_cons_self, ?_⟩
      change (fbase c.args).toNat ≤ (c.rsp - 16).toNat ∧ (c.rsp - 16).toNat + 8 ≤ (fbase c.args).toNat + 64
      rw [top, sub16]; omega
    · refine ⟨_, List.mem_cons_self, ?_⟩
      change (fbase c.args).toNat ≤ (c.rsp - 32).toNat ∧ (c.rsp - 32).toNat + 8 ≤ (fbase c.args).toNat + 64
      rw [top, sub32]; omega
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      rw [slot]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · refine Musl.wrapper_before_call ⟨kept.1, fun a low apart => kept.load low (fun w' hw' => ?_)⟩
      atCall.ready atCall.phase cur₄
    obtain rfl := List.mem_singleton.mp hw'
    exact apart _ List.mem_cons_self
  · rw [← num]; exact atCall.pending.madeCall
  · rw [rax, s0]
  · intro bad; rw [← s0] at bad; have e := errno bad; rw [slot, s0] at e; exact e
  · refine Musl.wrapper_after_call returned.store (.refl _) ⟨footprint.1, fun a alow apart => ?_⟩ kcur
    by_cases bad : Musl.ErrorResult (mmapFix c.args (word scope 0))
    · refine footprint.load alow (fun r hr => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have fr := apart _ List.mem_cons_self
      change Apart z.machine.external a 8 (fbase c.args) 64 at fr
      rcases hr with rfl | rfl | rfl
      · rw [top, sub16]; dsimp only
        have := fbase_add w (a := 48) (by decide)
        exact fr.sub lo (by omega) (by omega)
      · rw [top, sub32]; dsimp only
        have := fbase_add w (a := 32) (by decide)
        exact fr.sub lo (by omega) (by omega)
      · rw [slot]
        rw [s0] at bad
        exact apart _ (List.mem_cons_of_mem _ (by
          simp only [Musl.errnoWrites, bad, ↓reduceIte, List.mem_singleton]))
    · rw [good bad]

/-- **`__mmap` satisfies its contract through the kernel** (anonymous private calls). -/
theorem mpending {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {acc : List α} {c : Call} {s : List (Frame KernelData)}
    (pre : MmapPre c c.args c.mem) (cur : c.mem.current = some tid) {v raw : Regs} {m₄ : KernelData}
    (kept : KeptBytes c.mem m₄ [(fbase c.args, 64)])
    (p56 : memLoad m₄ (fbase c.args + BitVec.ofNat 64 56) 64 = word c.args 12)
    (p48 : memLoad m₄ (fbase c.args + BitVec.ofNat 64 48) 64 = word c.args 3)
    (h0 : word v 0 = 9) (h7 : word v 7 = word c.args 7) (h6 : word v 6 = word c.args 6)
    (h2 : word v 2 = ((word c.args 2).setWidth 32).signExtend 64)
    (h10 : word v 10 = ((word c.args 1).setWidth 32).signExtend 64)
    (h8 : word v 8 = ((word c.args 8).setWidth 32).signExtend 64) (h9 : word v 9 = word c.args 9)
    (h3 : word v 3 = ((word c.args 1).setWidth 32).setWidth 64) (h12 : word v 12 = word c.args 7)
    (h4 : word v 4 = fbase c.args + 8) (rest : KeepRest c.args v)
    (hraw : ∀ i (hi : i < Reg.count), Live (Fn.__mmap.live 4) i → raw[i] = v[i])
    {y : VM.State image} {regs : Regs} {k₀ : KernelData}
    (atCall : CallAt L tid raw (Fn.__mmap.ir place___mmap) "__mmap" 4 5 s
      (TimersExpired m₄) y regs k₀) :
    ReplyEvery K tid y ∧ ∀ answers z u, (linuxUserVM image K).step y (.reply answers) = .next z [] →
      Running z tid u → CallsSegment L tid obs (CallsEnd image mmapSpec c s tid obs acc) 30
        (acc ++ obs y.machine (.reply answers)) u := by
  obtain ⟨every, resume⟩ := mpending_df (flagAt := fun _ => v[22]) pre cur kept p56 p48 h0 h7 h6 h2 h10 h8 h9 h3 h12 h4 rest rfl hraw atCall
  refine ⟨every, fun answers z u step running => ?_⟩
  exact Calls.mapEnd (resume answers z u step running) (fun _ _ final => end_of_withDirection final)

theorem mmap_df_satisfies : SatisfiesCalls image "__mmap" mmapDFSpec := by
  intro limit
  refine ⟨40 + (30 + 2), ?_⟩
  rintro c args m - pre s
  obtain ⟨rfl, rfl⟩ := pre.holds
  have entered : Thread.enterFn image "__mmap" c.args c.mem s =
      some (mBlock 0 Fn.__mmap.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func func___mmap]; rfl
  refine ⟨_, entered, ?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid taskEntry α obs acc
  by_cases hrefuse : 0x7ffffffffffffffe < word c.args 6
  · obtain ⟨o, ex, ret, rax, W, inW, kb, err⟩ := refuse_run c pre.entry pre.offset hrefuse
    have start : Stdio.Direction.Start c.args[22] (mBlock 0 Fn.__mmap.b0 c.args c.mem []) :=
      ⟨"__mmap", 0, c.args, c.mem, [], by decide, trivial, rfl, by rw [Thread.enter_of_func func___mmap]; rfl⟩
    have flag := Stdio.Direction.exec ex.exec start
    have seg := tail_returned (S := mmapDFSpec) (c := c) (s := s) (acc := acc) (rs := []) (L := L) (tid := tid)
      (obs := obs) (t := mBlock 0 Fn.__mmap.b0 c.args c.mem []) ex rfl
      (fun loc => loc "__mmap" _ 0 _ func___mmap rfl)
      ⟨.inr ⟨rfl, hrefuse, ret, rax, err, W, inW, ⟨o.store, kb, .refl _⟩⟩, flag⟩
      (fun out k file opened st deadline time hf ht hd h =>
        ⟨mpost_kept (rs := []) out k file opened st deadline time hf ht hd h.1, h.2⟩)
    simp only [callsObserved, List.flatMap_nil, List.append_nil] at seg
    exact seg.mono (by omega)
  have hlen : word c.args 6 ≤ 0x7ffffffffffffffe := BitVec.not_lt.1 hrefuse
  obtain ⟨n, v, m₄, hn, path, kept, p56, p48, h0, h7, h6, h2, h10, h8, h9, h3, h12, h4, rest⟩ :=
    pre_path c pre.entry pre.offset hlen []
  have entry0 : Thread.enterFn image "__mmap" c.args c.mem [] = some (mBlock 0 Fn.__mmap.b0 c.args c.mem []) := by
    rw [Thread.enterFn_of_func func___mmap]; rfl
  have keptRegs := Stdio.Direction.steps (show StepsLe image 40 _ _ from ⟨n, hn, path⟩)
    (Stdio.Direction.startFn (s := []) (by decide) trivial entry0)
  have flag : v[22] = c.args[22] := keptRegs.2.2.choose_spec.1
  have under : StepsN image n (mBlock 0 Fn.__mmap.b0 c.args c.mem s) (mBlock 4 Fn.__mmap.b4 v m₄ s) := path.append s
  refine (CallsInvariant.steps (b := 30 + 2) (fun loc => loc.enterFn entered) under ?_).mono
    (by omega)
  apply CallsInvariant.inlineSyscall msite
    (fun raw => ∀ i (hi : i < Reg.count), Live (Fn.__mmap.live 4) i → raw[i] = v[i])
  · intro k _
    obtain ⟨raw, step, live⟩ := m4_kernel v k s
    exact ⟨raw, live, step⟩
  · intro raw hraw y regs k atCall
    exact mpending_df (flagAt := fun x => x.args[22]) pre taskEntry.current kept p56 p48 h0 h7 h6 h2 h10 h8 h9 h3 h12 h4 rest flag hraw atCall

theorem mmap_satisfies : SatisfiesCalls image "__mmap" mmapSpec := of_withDirection mmap_df_satisfies

end ProvableZdr.Llama2c.Musl.Mman
