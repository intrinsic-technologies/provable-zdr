import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Delta
import ProvableZdr.Llama2c.Basic.Space
import ProvableZdr.Llama2c.Basic.Common
import LinuxUserProofs.VM.KvmRelease
import LinuxUserProofs.VM.Close

/-!
# Success shapes of the address-space calls (R3)

The `Space` frames say what a call leaves alone, outside its page interval. This module says
what a successful call puts inside it:

- `mapFreshPages` (anonymous `mmap`, the `MAP_FIXED` guard, `brk` growth): every byte of the
  interval is mapped with the requested permissions over a fresh backing page, numbered from the
  old `nextPage`, so apart from every byte mapped before; its bytes read 0; `Allocated` and
  `AllInjective` are kept (`fresh_*`).

All ranges in the mapping lemmas are measured in pages; the byte-range lemmas take addresses.
-/

namespace ProvableZdr.Llama2c.Basic.Space

open LinuxUser LinuxUserProofs X86Proofs X86Proofs.Lift X86.UserProcess
open LinuxUserProofs.Memory.Regions
open ProvableZdr.Llama2c (AllInjective)

/-- The fresh region's view of its page `offset`: private anonymous memory over the fresh backing
page `first + offset`. -/
abbrev freshMapping (count : Nat) (perm : AddressSpace.Permissions) (first offset : Nat) :
    AddressSpace.Mapping :=
  ({ pageCount := count, permissions := perm, kind := .privateAnonymous, growsDown := false } :
    AddressSpace.Region).mapping offset { backing := some (first + offset) }

theorem freshMapping_backing (count : Nat) (perm : AddressSpace.Permissions) (first offset : Nat) :
    (freshMapping count perm first offset).backing = some (first + offset) := rfl

theorem freshMapping_allows (count : Nat) (perm : AddressSpace.Permissions) (first offset : Nat)
    (a : AddressSpace.Access) :
    (freshMapping count perm first offset).pagePermissions.allows a = perm.allows a := rfl

theorem offset_toNat {a : BitVec 64} {n i : Nat} (low : a.toNat + n ≤ Memory.userLimit) (hi : i < n) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  have : Memory.userLimit = 2 ^ 47 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (by omega)]

section Fresh

variable {k : KernelData} {t : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp)
include cur found

/-- The address space after `mapFreshPages`. -/
theorem fresh_space_eq (start count : Nat) (perm : AddressSpace.Permissions) :
    Memory.space (k.mapFreshPages t.space start count perm) =
      sp.mapPages start k.backing.nextPage count perm .privateAnonymous false := by
  have h := (Musl.InitTls.mapFresh_current cur found start count perm).1
  simp only [Memory.space]
  rw [h]
  rfl

omit cur found in
/-- The backing store after `mapFreshPages`. -/
theorem fresh_backing_eq (start count : Nat) (perm : AddressSpace.Permissions) :
    (k.mapFreshPages t.space start count perm).backing =
      ({ k.backing with nextPage := k.backing.nextPage + count } : BackingStore).clearPages
        k.backing.nextPage count := rfl

variable (valid : RegionsOk sp)
include valid

/-- **A byte of the interval is mapped over its fresh page.** -/
theorem fresh_mappingAt (start count : Nat) (perm : AddressSpace.Permissions) {x : Nat}
    (inside : ¬Outside start count x) :
    (Memory.space (k.mapFreshPages t.space start count perm)).mappingAt? x =
      some (freshMapping count perm k.backing.nextPage (x / BackingStore.pageSize - start)) := by
  obtain ⟨pos, ord⟩ := valid
  unfold Outside at inside
  rw [fresh_space_eq cur found, mappingAt?_eq_mappings, mapPages_mapping _ _ _ _ _ _ _ pos ord,
    ite_eq_left (by omega)]

theorem fresh_location (start count : Nat) (perm : AddressSpace.Permissions) {x : Nat}
    (inside : ¬Outside start count x) :
    Memory.location (Memory.space (k.mapFreshPages t.space start count perm)) x =
      some (k.backing.nextPage + (x / BackingStore.pageSize - start), x % BackingStore.pageSize) :=
  LinuxUserProofs.Memory.location_of_mapping _ x _ _
    (fresh_mappingAt cur found valid start count perm inside) rfl

/-- **A byte of the interval reads 0.** -/
theorem fresh_byte (start count : Nat) (perm : AddressSpace.Permissions) {a : BitVec 64}
    (low : a.toNat < Memory.userLimit) (inside : ¬Outside start count a.toNat) :
    memByte (k.mapFreshPages t.space start count perm) a = 0 := by
  rw [memByte_kernel _ _ low]
  unfold Memory.byte
  rw [fresh_location cur found valid start count perm inside, fresh_backing_eq]
  have hin : ¬Outside start count a.toNat := inside
  unfold Outside at hin
  exact LinuxUserProofs.VM.read_clearPages_inside _ _ _ _ _ (Nat.mod_lt _ (by decide)) (by omega)

/-- **The interval allows what its permissions allow.** -/
theorem fresh_accessible (start count : Nat) (perm : AddressSpace.Permissions)
    {access : X86.Helpers.Memory_Access_Type}
    (allows : perm.allows (LinuxUser.Machine.Platform.access access) = true) {a : BitVec 64} {n : Nat}
    (inside : ∀ i < n, ¬Outside start count (a.toNat + i)) :
    Accessible access (k.mapFreshPages t.space start count perm) a n := fun i hi =>
  ⟨_, fresh_mappingAt cur found valid start count perm (inside i hi), allows⟩

theorem fresh_readable (start count : Nat) (perm : AddressSpace.Permissions)
    (rd : perm.read = true) {a : BitVec 64} {n : Nat} (low : a.toNat + n ≤ Memory.userLimit)
    (inside : ∀ i < n, ¬Outside start count (a.toNat + i)) :
    Readable (k.mapFreshPages t.space start count perm) a n :=
  ⟨low, fresh_accessible cur found valid start count perm (access := .Memory_Read)
    (by show perm.read || perm.write || perm.execute = true; rw [rd]; rfl) inside⟩

/-- Bytes whose location is not new are apart from the interval: the fresh pages are numbered
from the old `nextPage`, above every page mapped before. -/
theorem fresh_apart (start count : Nat) (perm : AddressSpace.Permissions) (alloc : Allocated k)
    {a b : BitVec 64} {n m : Nat} (la : a.toNat + n ≤ Memory.userLimit)
    (lb : b.toNat + m ≤ Memory.userLimit)
    (inside : ∀ i < n, ¬Outside start count (a.toNat + i)) (outside : Covers (Outside start count) b m) :
    Apart (k.mapFreshPages t.space start count perm) a n b m := by
  have frame := fresh cur found valid start count perm
  intro i hi j hj cell ha hb
  have ei : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := offset_toNat la hi
  have ej : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := offset_toNat lb hj
  rw [ei, fresh_location cur found valid start count perm (inside i hi)] at ha
  rw [ej, frame.location (outside j hj)] at hb
  have old := alloc.mapped _ _ _ hb
  rw [← Option.some.inj ha] at old
  exact absurd old (Nat.not_lt.mpr (Nat.le_add_right _ _))

/-- Writable for a program whose code bytes lie outside the interval. -/
theorem fresh_writable (start count : Nat) (perm : AddressSpace.Permissions)
    (wr : perm.write = true) (alloc : Allocated k) {code : CodeMap} {a : BitVec 64} {n : Nat}
    (low : a.toNat + n ≤ Memory.userLimit) (inside : ∀ i < n, ¬Outside start count (a.toNat + i))
    (codeOut : ∀ x ∈ code, x.1.toNat < Memory.userLimit ∧ Outside start count x.1.toNat) :
    Writable code (k.mapFreshPages t.space start count perm) a n := by
  refine ⟨low, fresh_accessible cur found valid start count perm (access := .Memory_Write)
    (by show perm.write = true; exact wr) inside, fun x hx => ?_⟩
  obtain ⟨xl, xo⟩ := codeOut x hx
  exact (fresh_apart cur found valid start count perm alloc low (by omega) inside
    (fun i hi => by have : i = 0 := by omega
                    subst this; simpa using xo)).symm

/-- **`Allocated` is kept**: the new mapped pages lie below the new `nextPage`. -/
theorem fresh_allocated (start count : Nat) (perm : AddressSpace.Permissions) (alloc : Allocated k) :
    Allocated (k.mapFreshPages t.space start count perm) := by
  have frame := fresh cur found valid start count perm
  have next : (k.mapFreshPages t.space start count perm).backing.nextPage =
      k.backing.nextPage + count := rfl
  refine ⟨fun p hp => ?_, fun x p off loc => ?_⟩
  · rw [frame.tree] at hp; rw [next]; exact Nat.lt_of_lt_of_le (alloc.files p hp) (Nat.le_add_right _ _)
  · rw [next]
    by_cases o : Outside start count x
    · rw [frame.location o] at loc
      exact Nat.lt_of_lt_of_le (alloc.mapped _ _ _ loc) (Nat.le_add_right _ _)
    · rw [fresh_location cur found valid start count perm o] at loc
      have hin := o
      unfold Outside at hin
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj loc).symm
      exact Nat.add_lt_add_left (by omega) _

/-- **`AllInjective` is kept.** -/
theorem fresh_allInjective (start count : Nat) (perm : AddressSpace.Permissions) (alloc : Allocated k)
    (inj : AllInjective k) : AllInjective (k.mapFreshPages t.space start count perm) := by
  have h := fresh_injective cur found valid start count perm (fun _ => True) alloc inj
  intro x y _ _ ne cell lx ly
  exact h x y (Or.inl trivial) (Or.inl trivial) ne cell lx ly

end Fresh

/-! ## Anonymous `mmap` -/

section Mmap

open Syscalls Syscalls.Memory LinuxUserProofs.VM

theorem apicOverlaps_noKvm {k : KernelData} (hk : NoKvm k) (space : AddressSpaceId) (a n : Nat) :
    k.kvm.apicOverlaps space a n = false := by
  simp [Kvm.State.apicOverlaps, hk.vms]

/-- The private anonymous `mmap` flag words the runtime uses: `MAP_PRIVATE|MAP_ANONYMOUS`, and with
`MAP_FIXED`. -/
def AnonFlags (flags : BitVec 64) : Prop := flags = 0x22 ∨ flags = 0x32

theorem anon_flags {raw : RawArguments} (h : AnonFlags raw.arg4) :
    (Mmap.Arguments.decode raw).hasFlag Mmap.Arguments.MAP_ANONYMOUS = true ∧
      Mmap.supported (Mmap.Arguments.decode raw) = true ∧
      ((Mmap.Arguments.decode raw).mappingType == Mmap.Arguments.MAP_SHARED) = false ∧
      (Mmap.Arguments.decode raw).hasFlag Mmap.Arguments.MAP_GROWSDOWN = false := by
  rcases h with h | h <;>
    simp only [Mmap.Arguments.decode, Mmap.Arguments.hasFlag, Mmap.supported, Mmap.Arguments.mappingType, h] <;>
    decide

/-- **A successful anonymous `mmap`** returns the chosen address and installs fresh pages there
with the requested permissions. -/
theorem mmapAnon_execute_allocated (k : KernelData) (task : Task) (sp : AddressSpace)
    (raw : RawArguments) (addr : Nat) (cpu : CpuInfo) (ht : k.currentTask? = some task)
    (hs : k.currentSpace? = some sp) (hk : NoKvm k) (flags : AnonFlags raw.arg4)
    (off : raw.arg6.toNat % BackingStore.pageSize = 0)
    (candidate : (Mmap.Arguments.decode raw).Candidate sp k.placementFloor addr)
    (valid : Mmap.validate sp k.capMmapFloor (.decode raw) addr = none) :
    Syscalls.execute k Mmap.number raw [.value addr] cpu =
      .ok ⟨.returns (BitVec.ofNat 64 addr), k.mapFreshPages task.space (addr / BackingStore.pageSize)
        (Range.pageCount raw.arg2) (protectionPermissions raw.arg3) .privateAnonymous false, []⟩ := by
  let a := Mmap.Arguments.decode raw
  let mapped := k.mapFreshPages task.space (addr / BackingStore.pageSize)
    (Range.pageCount raw.arg2) (protectionPermissions raw.arg3) .privateAnonymous false
  obtain ⟨fa, fs, fm, fg⟩ := anon_flags flags
  replace fa : a.hasFlag Mmap.Arguments.MAP_ANONYMOUS = true := fa
  replace fs : Mmap.supported a = true := fs
  replace fm : (a.mappingType == Mmap.Arguments.MAP_SHARED) = false := fm
  replace fg : a.hasFlag Mmap.Arguments.MAP_GROWSDOWN = false := fg
  replace valid : Mmap.validate sp k.capMmapFloor a addr = none := valid
  replace candidate : a.Candidate sp k.placementFloor addr := candidate
  have effect : Mmap.effect k task.space sp a (.allocated ⟨addr, candidate⟩) =
      .returning (BitVec.ofNat 64 addr) mapped := by
    have hoff : (a.offset.toNat % BackingStore.pageSize != 0) = false := by
      simp only [a, Mmap.Arguments.decode, off]; rfl
    simp only [Mmap.effect, hoff, Bool.false_eq_true, ↓reduceIte, Mmap.Choice.resolve]
    rw [valid]
    simp only [Mmap.install, fm, fg, Bool.false_eq_true, ↓reduceIte]
    rfl
  change runOutcome k [.value addr] (withDriverReleaseOnReturn
    (Outcome.returns <$> Mmap.execute a)) cpu = _
  have noKvm : NoKvm mapped := ⟨hk.files, hk.vms⟩
  refine runOutcome_release_returns (cpu' := cpu) (growths := none) _ _ _ _ _ ?_
    noKvm.allKvmReferenced (show k.currentTask?.isSome from by simp [ht])
  have body : (Mmap.execute a).run ⟨k, [.value addr], [], none, cpu⟩ =
      .ok (BitVec.ofNat 64 addr, ⟨mapped, [], [], none, cpu⟩) := by
    have apic := apicOverlaps_noKvm hk task.space a.addressHint.toNat (Range.byteLength a.length)
    simp [Mmap.execute, KernelData.driverProtects, fa, fs, apic, getCurrentTask, getAddressSpace,
      Mmap.Choice.read, readAnswer, applyEffect, setKernel, ht, hs, candidate,
      StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet, set, MonadStateOf.set,
      StateT.set, StateT.modifyGet, Except.bind, Except.pure, effect, Effect.returning]
  simp only [StateT.run_map, body]
  rfl

/-- Reading `mmap`'s reply consumes answers and nothing else; it fails only on bad input. -/
theorem mmap_choice_read (sp : AddressSpace) (a : Mmap.Arguments) (form : Mmap.Form) (k : KernelData)
    (answers : List Answer) (cpu : CpuInfo) :
    (∃ e, (Mmap.Choice.read sp k.placementFloor a form).run ⟨k, answers, [], none, cpu⟩ = .error (.input e)) ∨
      ∃ choice rest, (Mmap.Choice.read sp k.placementFloor a form).run ⟨k, answers, [], none, cpu⟩ =
        .ok (choice, ⟨k, rest, [], none, cpu⟩) := by
  cases answers with
  | nil => exact .inl ⟨.missing, rfl⟩
  | cons first rest =>
    cases first with
    | value addr =>
      by_cases valid : a.Candidate sp k.placementFloor addr <;>
        simp [Mmap.Choice.read, readAnswer, valid] <;> first | exact .inr ⟨_, _, rfl⟩ | exact .inl ⟨_, rfl⟩
    | error e =>
      by_cases fixed : a.replaces = true
      · cases rest with
        | nil => simp [Mmap.Choice.read, readAnswer, fixed]; exact .inl ⟨_, rfl⟩
        | cons next tail =>
          cases next with
          | flag late =>
            cases late with
            | false =>
              by_cases allowed : form.mayFailWith a e = true <;>
                simp [Mmap.Choice.read, readAnswer, fixed, allowed] <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, rfl⟩
            | true =>
              by_cases allowed : form.mayFailAfterUnmapWith sp a e = true <;>
                simp [Mmap.Choice.read, readAnswer, fixed, allowed] <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, rfl⟩
          | _ => simp [Mmap.Choice.read, readAnswer, fixed]; exact .inl ⟨_, rfl⟩
      · by_cases allowed : form.mayFailWith a e = true <;>
          simp [Mmap.Choice.read, readAnswer, fixed, allowed] <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, rfl⟩
    | _ => exact .inl ⟨.invalid, rfl⟩

/-- An anonymous `mmap`'s handler: the reply read, then the effect of the choice. -/
theorem mmapAnon_exec (k : KernelData) (task : Task) (sp : AddressSpace) (a : Mmap.Arguments)
    (ht : k.currentTask? = some task) (hs : k.currentSpace? = some sp) (hk : NoKvm k)
    (fa : a.hasFlag Mmap.Arguments.MAP_ANONYMOUS = true) (fs : Mmap.supported a = true)
    (ctx : Context) (hctx : ctx.kernel = k) :
    (Outcome.returns <$> Mmap.execute a).run ctx =
      (do let (choice, c) ← (Mmap.Choice.read sp k.placementFloor a (.ofAnonymous a)).run ctx
          pure (Outcome.returns (Mmap.effect k task.space sp a choice).value,
            { c with kernel := (Mmap.effect k task.space sp a choice).kernel })) := by
  have apic := apicOverlaps_noKvm hk task.space a.addressHint.toNat (Range.byteLength a.length)
  subst hctx
  simp [Mmap.execute, KernelData.driverProtects, fa, fs, apic, getCurrentTask, getAddressSpace, applyEffect, setKernel,
    ht, hs, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, Except.bind, Except.pure, Functor.map, StateT.map]
  cases Mmap.Choice.read sp ctx.kernel.placementFloor a (.ofAnonymous a) ctx <;> rfl

/-- An `mmap` effect keeps the open files, the KVM state, the current task, the tasks and the
processes. -/
theorem mmap_effect_keep (k : KernelData) (space : AddressSpaceId) (sp : AddressSpace)
    (a : Mmap.Arguments) (choice : Mmap.Choice sp k.placementFloor a (.ofAnonymous a)) :
    (Mmap.effect k space sp a choice).kernel.openFiles = k.openFiles ∧
      (Mmap.effect k space sp a choice).kernel.kvm = k.kvm ∧
      (Mmap.effect k space sp a choice).kernel.currentTask? = k.currentTask? ∧
      (Mmap.effect k space sp a choice).kernel.current = k.current ∧
      (Mmap.effect k space sp a choice).kernel.tasks = k.tasks ∧
      (Mmap.effect k space sp a choice).kernel.processes = k.processes := by
  unfold Mmap.effect Mmap.Choice.resolve Mmap.install
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases choice with
    | failed e => dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | allocated x => dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | failedAfterUnmap e h => dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Every reply to an anonymous `mmap`**: a rejected reply, or the effect of some choice. -/
theorem mmapAnon_every (k : KernelData) (task : Task) (sp : AddressSpace) (raw : RawArguments)
    (answers : List Answer) (cpu : CpuInfo) (ht : k.currentTask? = some task)
    (hs : k.currentSpace? = some sp) (hk : NoKvm k) (flags : AnonFlags raw.arg4) :
    (∃ e, Syscalls.execute k Mmap.number raw answers cpu = .error (.input e)) ∨
      ∃ choice : Mmap.Choice sp k.placementFloor (Mmap.Arguments.decode raw) (.ofAnonymous (.decode raw)),
        Syscalls.execute k Mmap.number raw answers cpu =
          .ok ⟨.returns (Mmap.effect k task.space sp (.decode raw) choice).value,
            (Mmap.effect k task.space sp (.decode raw) choice).kernel, []⟩ := by
  let a := Mmap.Arguments.decode raw
  change (∃ e, runOutcome k answers (withDriverReleaseOnReturn
      (Outcome.returns <$> Mmap.execute a)) cpu = .error (.input e)) ∨
    ∃ choice : Mmap.Choice sp k.placementFloor a (.ofAnonymous a), runOutcome k answers (withDriverReleaseOnReturn
      (Outcome.returns <$> Mmap.execute a)) cpu =
        .ok ⟨.returns (Mmap.effect k task.space sp a choice).value,
          (Mmap.effect k task.space sp a choice).kernel, []⟩
  have exec := mmapAnon_exec k task sp a ht hs hk (anon_flags flags).1 (anon_flags flags).2.1
  have noKvm : ∀ choice : Mmap.Choice sp k.placementFloor a (.ofAnonymous a), NoKvm (Mmap.effect k task.space sp a choice).kernel ∧
      (Mmap.effect k task.space sp a choice).kernel.currentTask?.isSome = true := by
    intro choice
    obtain ⟨o, v, c, -⟩ := mmap_effect_keep k task.space sp a choice
    refine ⟨⟨fun id file h => hk.files id file (o ▸ h), (congrArg (fun s => s.vms.toList) v).trans hk.vms⟩, by rw [c, ht]; rfl⟩
  rcases mmap_choice_read sp a (.ofAnonymous a) k answers cpu with ⟨e, he⟩ | ⟨choice, rest, hc⟩
  · left
    refine ⟨e, runOutcome_release_error k answers _ _ ?_⟩
    rw [exec _ rfl]
    simp only [StateT.run] at he ⊢
    rw [he]; rfl
  · have ran : (Outcome.returns <$> Mmap.execute a).run ⟨k, answers, [], none, cpu⟩ =
        .ok (.returns (Mmap.effect k task.space sp a choice).value,
          ⟨(Mmap.effect k task.space sp a choice).kernel, rest, [], none, cpu⟩) := by
      rw [exec _ rfl]
      simp only [StateT.run] at hc ⊢
      rw [hc]; rfl
    rcases runOutcome_release_every (fun v k' => v = (Mmap.effect k task.space sp a choice).value ∧
        k' = (Mmap.effect k task.space sp a choice).kernel) ⟨rfl, rfl⟩ ran
        (noKvm choice).1.allKvmReferenced (noKvm choice).2 with h | ⟨v, k', ⟨rfl, rfl⟩, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨choice, h⟩

/-- The answers of a failed `mmap` with error `e`: the error, and for `MAP_FIXED` that nothing was
unmapped. -/
def mmapFailAnswers (a : Mmap.Arguments) (e : Errno) : List Answer :=
  if a.replaces = true then [.error e, .flag false] else [.error e]

/-- **Some reply to an anonymous `mmap` returns**: a failure with nothing unmapped. -/
theorem mmapAnon_some (k : KernelData) (task : Task) (sp : AddressSpace) (raw : RawArguments)
    (cpu : CpuInfo) (ht : k.currentTask? = some task)
    (hs : k.currentSpace? = some sp) (hk : NoKvm k) (flags : AnonFlags raw.arg4) (e : Errno)
    (allowed : (Mmap.Form.ofAnonymous (.decode raw)).mayFailWith (.decode raw) e = true) :
    Syscalls.execute k Mmap.number raw (mmapFailAnswers (.decode raw) e) cpu =
      .ok ⟨.returns (Mmap.effect k task.space sp (.decode raw) (.failed e allowed : Mmap.Choice sp k.placementFloor _ (.ofAnonymous (.decode raw)))).value,
        (Mmap.effect k task.space sp (.decode raw) (.failed e allowed : Mmap.Choice sp k.placementFloor _ (.ofAnonymous (.decode raw)))).kernel, []⟩ := by
  let a := Mmap.Arguments.decode raw
  change runOutcome k (mmapFailAnswers a e) (withDriverReleaseOnReturn
      (Outcome.returns <$> Mmap.execute a)) cpu = _
  obtain ⟨o, v, c, -⟩ := mmap_effect_keep k task.space sp a (.failed e allowed : Mmap.Choice sp k.placementFloor _ (.ofAnonymous (.decode raw)))
  have nk : NoKvm (Mmap.effect k task.space sp a (.failed e allowed : Mmap.Choice sp k.placementFloor _ (.ofAnonymous (.decode raw)))).kernel :=
    ⟨fun id file h => hk.files id file (o ▸ h), (congrArg (fun s => s.vms.toList) v).trans hk.vms⟩
  refine runOutcome_release_returns (cpu' := cpu) (growths := none) _ _ _ _ _ ?_
    nk.allKvmReferenced (by rw [c, ht]; rfl)
  rw [mmapAnon_exec k task sp a ht hs hk (anon_flags flags).1 (anon_flags flags).2.1 _ rfl]
  have rd : (Mmap.Choice.read sp k.placementFloor a (.ofAnonymous a)).run ⟨k, mmapFailAnswers a e, [], none, cpu⟩ =
      .ok (.failed e allowed, ⟨k, [], [], none, cpu⟩) := by
    change (Mmap.Form.ofAnonymous a).mayFailWith a e = true at allowed
    by_cases fixed : a.replaces = true <;>
      simp [mmapFailAnswers, Mmap.Choice.read, readAnswer, fixed, allowed] <;> rfl
  simp only [StateT.run] at rd ⊢
  rw [rd]; rfl

end Mmap

/-! ## `mprotect` -/

section Protect

open Regions

private def atChange' (s : AddressSpace) (cut : Nat) (p : AddressSpace.Permissions) :=
  if (s.region? cut).any (fun (_,r) => ({r with permissions := p} : AddressSpace.Region) != r)
  then s.splitAt cut else s

private theorem atChange'_spec (s : AddressSpace) (cut : Nat) (p : AddressSpace.Permissions)
    (ord : Ordered s) :
    let after := atChange' s cut p
    Ordered after ∧ (∀ q, after.mapping? q = s.mapping? q) ∧
      ∀ e ∈ after.regions.toList, e.1 < cut → cut < e.1 + e.2.pageCount → e.2.permissions = p := by
  unfold atChange'
  split
  · have h := splitAt s cut ord
    exact ⟨h.1, h.2.2, fun e em l r => False.elim (h.2.1 e em l r)⟩
  · rename_i same
    refine ⟨ord, fun _ => rfl, ?_⟩
    intro e em l r
    rw [region?_of_mem _ ord e em cut ⟨by omega, r⟩] at same
    simp only [Option.any_some, bne_iff_ne] at same
    exact (congrArg AddressSpace.Region.permissions (Classical.byContradiction same)).symm

private theorem map_regions' (s : AddressSpace) (f : Nat → AddressSpace.Region → AddressSpace.Region)
    (size : ∀ a r, (f a r).pageCount = r.pageCount) (q : Nat) :
    ({s with regions := s.regions.map f} : AddressSpace).region? q =
      (s.region? q).map (fun (a,r) => (a, f a r)) := by
  unfold AddressSpace.region?
  simp only [getEntryLE?_eq_findRev?, Std.TreeMap.toList_map, List.findRev?_eq_find?_reverse,
    ← List.map_reverse, List.find?_map, Function.comp_def]
  cases h : s.regions.toList.reverse.find? (fun e => decide (e.1 ≤ q)) with
  | none => rfl
  | some e =>
    simp only [Option.map_some, Option.filter_some, size]
    split <;> rfl

/-- The regions after `atChange'`: the old ones, or the two slices of the region straddling the cut
(each with that region's permissions). -/
private theorem splitAt_member (s : AddressSpace) (cut : Nat) (p : AddressSpace.Permissions)
    (e : Nat × AddressSpace.Region) (he : e ∈ (atChange' s cut p).regions.toList) :
    e ∈ s.regions.toList ∨ ∃ f0 r0, (f0, r0) ∈ s.regions.toList ∧ f0 < cut ∧ cut < f0 + r0.pageCount ∧
      (e = (f0, { r0.slice 0 (cut - f0) with permissions := r0.permissions }) ∨ e.1 = cut ∧ True) := by
  unfold atChange' at he
  split at he
  · unfold AddressSpace.splitAt at he
    cases atCut : s.region? cut with
    | none => rw [atCut] at he; exact Or.inl he
    | some pair =>
      obtain ⟨f0, r0⟩ := pair
      rw [atCut] at he
      obtain ⟨mem, lo, hi⟩ := region?_eq_some _ _ _ atCut
      dsimp only at lo hi
      by_cases eq : cut = f0
      · subst eq; simp only [beq_self_eq_true, ↓reduceIte] at he; exact Or.inl he
      · simp only [beq_iff_eq, eq, ↓reduceIte] at he
        rw [insert_regions_member, insert_regions_member] at he
        rcases he with h | ⟨-, h | ⟨-, h⟩⟩
        · exact Or.inr ⟨f0, r0, mem, by omega, hi, Or.inr ⟨h ▸ rfl, trivial⟩⟩
        · exact Or.inr ⟨f0, r0, mem, by omega, hi, Or.inl h.symm⟩
        · exact Or.inl h
  · exact Or.inl he

/-- A region's page view carries the region's permissions. -/
private theorem mapping_perm (r : AddressSpace.Region) (o : Nat) (d : AddressSpace.Page)
    (p : AddressSpace.Permissions) (hp : r.permissions = p) :
    ({ r.mapping o d with permissions := p } : AddressSpace.Mapping) = r.mapping o d := by
  unfold AddressSpace.Region.mapping; rw [hp]

/-- **Inside the interval, `protectPages` gives every mapped page the new permissions.** -/
theorem protectPages_inside (s : AddressSpace) (start count : Nat) (p : AddressSpace.Permissions)
    (ord : Ordered s) {q : Nat} (lo : start ≤ q) (hi : q < start + count) :
    (s.protectPages start count p).mapping? q = (s.mapping? q).map fun m => { m with permissions := p } := by
  unfold AddressSpace.protectPages AddressSpace.modifyRegions
  dsimp only
  split
  · next hsame =>
    have hc : (count == 0) = false := by simp; omega
    rw [hc, Bool.false_or, Bool.not_eq_true', List.any_eq_false] at hsame
    unfold AddressSpace.mapping?
    cases data : s.pages.get? q with
    | none => rfl
    | some d =>
      cases h : s.region? q with
      | none => rfl
      | some e =>
        obtain ⟨first, r⟩ := e
        obtain ⟨em, l, u⟩ := region?_eq_some s q _ h
        dsimp only at l u
        have same := hsame (first, r) em
        have hp : r.permissions = p := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and,
            Decidable.not_not] at same
          exact (congrArg AddressSpace.Region.permissions (same ⟨by omega, by omega⟩)).symm
        simp only [Option.bind_some, Option.map_some]
        exact congrArg some (mapping_perm r _ d p hp).symm
  · let a := atChange' s start p
    let b := atChange' a (start + count) p
    let f := fun (first : Nat) (r : AddressSpace.Region) =>
      if start ≤ first && first < start + count then {r with permissions := p} else r
    have ha := atChange'_spec s start p ord
    have hb := atChange'_spec a (start + count) p ha.1
    have before : b.mapping? q = s.mapping? q := (hb.2.1 q).trans (ha.2.1 q)
    change ({b with regions := b.regions.map f} : AddressSpace).mapping? q = _
    rw [← before]
    have size (i r) : (f i r).pageCount = r.pageCount := by dsimp only [f]; split <;> rfl
    have mr := map_regions' b f size q
    unfold AddressSpace.mapping?
    dsimp only
    rw [mr]
    cases data : b.pages.get? q with
    | none => rfl
    | some d =>
      cases h : b.region? q with
      | none => rfl
      | some e =>
        obtain ⟨first, r⟩ := e
        obtain ⟨em, l, u⟩ := region?_eq_some b q _ h
        dsimp only at l u
        simp only [Option.bind_some, Option.map_some]
        by_cases inside : start ≤ first ∧ first < start + count
        · have changeR : f first r = {r with permissions := p} := by simp [f, inside.1, inside.2]
          change some ((f first r).mapping (q - first) d) = some _
          rw [changeR]; rfl
        · -- a region straddling the start: atChange left it, so it already has `p`
          have unchanged : f first r = r := by simp [f, Bool.and_eq_true, inside]
          have hstr : first < start := by omega
          have hr : r.permissions = p := by
            rcases splitAt_member a (start + count) p (first, r) em with hm | ⟨f0, r0, hm0, l0, u0, he⟩
            · exact ha.2.2 _ hm hstr (by dsimp only; omega)
            · rcases he with he | he
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
                exact ha.2.2 _ hm0 hstr (by dsimp only at l0 u0 ⊢; omega)
              · have h1 := he.1
                dsimp only at h1
                omega
          change some ((f first r).mapping (q - first) d) = some _
          rw [unchanged]
          exact congrArg some (mapping_perm r _ d p hr).symm

end Protect

section ProtectCall

open Syscalls Syscalls.Memory LinuxUserProofs.VM

/-- Reading a range call's reply consumes answers and nothing else; it fails only on bad input. -/
theorem rangeChoice_read (limit : Nat) (mayFail : Errno → Bool) (k : KernelData)
    (answers : List Answer) (cpu : CpuInfo) :
    (∃ e, (RangeChoice.read limit mayFail).run ⟨k, answers, [], none, cpu⟩ = .error (.input e)) ∨
      ∃ choice rest, (RangeChoice.read limit mayFail).run ⟨k, answers, [], none, cpu⟩ =
        .ok (choice, ⟨k, rest, [], none, cpu⟩) := by
  cases answers with
  | nil => exact .inl ⟨.missing, rfl⟩
  | cons first rest =>
    cases first with
    | value n => cases n <;> first | exact .inr ⟨.complete, rest, rfl⟩ | exact .inl ⟨.invalid, rfl⟩
    | error e =>
      cases rest with
      | nil => exact .inl ⟨.missing, rfl⟩
      | cons next tail =>
        cases next with
        | value pages =>
          by_cases within : pages ≤ limit <;> by_cases allowed : mayFail e = true <;>
            simp [RangeChoice.read, readAnswer, within, allowed] <;>
            first | exact .inr ⟨_, _, rfl⟩ | exact .inl ⟨_, rfl⟩
        | _ => exact .inl ⟨.invalid, rfl⟩
    | _ => exact .inl ⟨.invalid, rfl⟩

/-- `mprotect`'s handler, on pages it supports and adding no execute permission: the reply read,
then the effect of the admitted choice. -/
theorem mprotect_exec (k : KernelData) (task : Task) (sp : AddressSpace) (a : Mprotect.Arguments)
    (ht : k.currentTask? = some task) (hs : k.currentSpace? = some sp) (hk : NoKvm k)
    (hx : a.permissions.execute = false)
    (hsup : Mprotect.supported sp a = true) (ctx : Context) (hctx : ctx.kernel = k) :
    (Outcome.returns <$> Mprotect.execute a).run ctx =
      (do let (choice, c) ← (RangeChoice.read (Mprotect.availablePages sp a) (Mprotect.mayFailWith a)).run ctx
          let eff := Mprotect.effect k task.space sp a choice
          pure (Outcome.returns eff.value, { c with kernel := eff.kernel })) := by
  have apic := apicOverlaps_noKvm hk task.space a.address.toNat (Range.byteLength a.length)
  subst hctx
  simp [Mprotect.execute, KernelData.driverProtects, hx, hsup, apic, getCurrentTask, getAddressSpace, applyEffect, setKernel,
    ht, hs, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, Except.bind, Except.pure, Functor.map, StateT.map]
  cases RangeChoice.read (Mprotect.availablePages sp a) (Mprotect.mayFailWith a) ctx <;> rfl

/-- An `mprotect` effect keeps the open files, the KVM state and the current task. -/
theorem mprotect_effect_keep {k : KernelData} {space : AddressSpaceId} {sp : AddressSpace}
    {a : Mprotect.Arguments} {choice : RangeChoice (Mprotect.availablePages sp a) (Mprotect.mayFailWith a)} {eff : Syscalls.Effect}
    (he : Mprotect.effect k space sp a choice = eff) :
    eff.kernel.openFiles = k.openFiles ∧ eff.kernel.kvm = k.kvm ∧
      eff.kernel.currentTask? = k.currentTask? ∧ eff.kernel.current = k.current ∧
      eff.kernel.tasks = k.tasks ∧ eff.kernel.processes = k.processes ∧ eff.kernel.backing = k.backing := by
  unfold Mprotect.effect at he
  split at he
  · cases he; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  split at he
  · cases he; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases choice with
  | complete => cases he; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | failed err processed =>
    cases he
    dsimp only [Effect.returning]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Every reply to an `mprotect`** that adds no execute permission, on pages it supports: a
rejected reply, or the effect of some choice. -/
theorem mprotect_every (k : KernelData) (task : Task) (sp : AddressSpace) (raw : RawArguments)
    (answers : List Answer) (cpu : CpuInfo) (ht : k.currentTask? = some task)
    (hs : k.currentSpace? = some sp) (hk : NoKvm k)
    (hx : (Mprotect.Arguments.decode raw).permissions.execute = false)
    (hsup : Mprotect.supported sp (.decode raw) = true) :
    (∃ e, Syscalls.execute k Mprotect.number raw answers cpu = .error (.input e)) ∨
      ∃ choice eff, Mprotect.effect k task.space sp (.decode raw) choice = eff ∧
        Syscalls.execute k Mprotect.number raw answers cpu = .ok ⟨.returns eff.value, eff.kernel, []⟩ := by
  let a := Mprotect.Arguments.decode raw
  change (∃ e, runOutcome k answers (withDriverReleaseOnReturn
      (Outcome.returns <$> Mprotect.execute a)) cpu = .error (.input e)) ∨
    ∃ choice eff, Mprotect.effect k task.space sp a choice = eff ∧
      runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Mprotect.execute a)) cpu =
        .ok ⟨.returns eff.value, eff.kernel, []⟩
  have exec := mprotect_exec k task sp a ht hs hk hx hsup
  have keep : ∀ choice eff, Mprotect.effect k task.space sp a choice = eff →
      NoKvm eff.kernel ∧ eff.kernel.currentTask?.isSome = true := by
    intro choice eff he
    obtain ⟨o, v, c, -⟩ := mprotect_effect_keep he
    exact ⟨⟨fun id file h => hk.files id file (o ▸ h), (congrArg (fun s => s.vms.toList) v).trans hk.vms⟩, by rw [c, ht]; rfl⟩
  rcases rangeChoice_read (Mprotect.availablePages sp a) (Mprotect.mayFailWith a) k answers cpu with ⟨e, he⟩ | ⟨choice, rest, hc⟩
  · left
    refine ⟨e, runOutcome_release_error k answers _ _ ?_⟩
    rw [exec _ rfl]
    simp only [StateT.run] at he ⊢
    rw [he]; rfl
  · let eff := Mprotect.effect k task.space sp a choice
    have ran : (Outcome.returns <$> Mprotect.execute a).run ⟨k, answers, [], none, cpu⟩ =
        .ok (.returns eff.value, ⟨eff.kernel, rest, [], none, cpu⟩) := by
      rw [exec _ rfl, hc]; rfl
    obtain ⟨nk, pr⟩ := keep choice eff rfl
    rcases runOutcome_release_every (fun v k' => v = eff.value ∧ k' = eff.kernel) ⟨rfl, rfl⟩ ran
        nk.allKvmReferenced pr with h | ⟨v, k', ⟨rfl, rfl⟩, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨choice, eff, rfl, h⟩

/-- **Some reply to an `mprotect` returns**: `[.value 0]`, the change attempted over the range. -/
theorem mprotect_some (k : KernelData) (task : Task) (sp : AddressSpace) (raw : RawArguments)
    (cpu : CpuInfo) (ht : k.currentTask? = some task)
    (hs : k.currentSpace? = some sp) (hk : NoKvm k)
    (hx : (Mprotect.Arguments.decode raw).permissions.execute = false)
    (hsup : Mprotect.supported sp (.decode raw) = true) :
    ∃ eff, Mprotect.effect k task.space sp (.decode raw) .complete = eff ∧
      Syscalls.execute k Mprotect.number raw [.value 0] cpu = .ok ⟨.returns eff.value, eff.kernel, []⟩ := by
  let a := Mprotect.Arguments.decode raw
  let eff := Mprotect.effect k task.space sp a .complete
  have heff : Mprotect.effect k task.space sp a .complete = eff := rfl
  refine ⟨eff, heff, ?_⟩
  change runOutcome k [.value 0] (withDriverReleaseOnReturn
      (Outcome.returns <$> Mprotect.execute a)) cpu = _
  obtain ⟨o, v, c, -⟩ := mprotect_effect_keep heff
  have nk : NoKvm eff.kernel := ⟨fun id file h => hk.files id file (o ▸ h), (congrArg (fun s => s.vms.toList) v).trans hk.vms⟩
  refine runOutcome_release_returns (cpu' := cpu) (growths := none) _ _ _ _ _ ?_
    nk.allKvmReferenced (by rw [c, ht]; rfl)
  rw [mprotect_exec k task sp a ht hs hk hx hsup _ rfl]
  have rd : (RangeChoice.read (Mprotect.availablePages sp a) (Mprotect.mayFailWith a)).run ⟨k, [.value 0], [], none, cpu⟩ =
      .ok (.complete, ⟨k, [], [], none, cpu⟩) := rfl
  simp only [StateT.run] at rd ⊢
  rw [rd]; rfl

theorem errno_result_ne_zero (e : Errno) : e.result ≠ 0 := by
  have h1 := e.property.1
  have h2 := e.property.2
  unfold Errno.result
  intro h
  have := congrArg BitVec.toInt h
  rw [BitVec.toInt_ofInt, Int.ofNat_eq_coe] at this
  rw [Int.bmod_eq_of_le (by omega) (by omega)] at this
  simp at this
  omega

/-- **A successful `mprotect`** (it returned 0) changed every page of the range. -/
theorem mprotect_success {k : KernelData} {space : AddressSpaceId} {sp : AddressSpace}
    {a : Mprotect.Arguments} {choice : RangeChoice (Mprotect.availablePages sp a) (Mprotect.mayFailWith a)} {eff : Syscalls.Effect}
    (he : Mprotect.effect k space sp a choice = eff) (h0 : eff.value = 0)
    (hlen : (a.length == 0) = false) :
    eff.kernel = Mprotect.protect k space a (Range.pageCount a.length) ∧
      Mprotect.availablePages sp a = Range.pageCount a.length := by
  unfold Mprotect.effect at he
  split at he
  · next err herr => cases he; exact absurd h0 (errno_result_ne_zero err)
  rw [hlen] at he
  simp only [Bool.false_eq_true, ↓reduceIte] at he
  cases choice with
  | failed err processed =>
    cases he
    exact absurd h0 (errno_result_ne_zero err)
  | complete =>
    cases he
    dsimp only [Effect.returning] at h0 ⊢
    by_cases hp : (Mprotect.availablePages sp a == Range.pageCount a.length) = true
    · have e := beq_iff_eq.1 hp
      rw [e]; exact ⟨rfl, rfl⟩
    · rw [if_neg hp] at h0
      split at h0
      · exact absurd h0 (errno_result_ne_zero _)
      · exact absurd h0 (errno_result_ne_zero _)

section ProtectSpace

variable {k : KernelData} {t : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp) (valid : RegionsOk sp)
include cur found

private theorem modify_space_eq (f : AddressSpace → AddressSpace) :
    Memory.space (k.modifySpace t.space f) = f sp := by
  have cmp (a b : AddressSpaceId) : compare a b = compare a.val b.val := by
    cases a; cases b; simp [compare, instOrdAddressSpaceId.ord]
  letI : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) := {
    eq_swap := by intro a b; rw [cmp, cmp]; exact Std.OrientedCmp.eq_swap
    isLE_trans := by intro a b c; rw [cmp, cmp, cmp]; exact Std.TransCmp.isLE_trans }
  have ct : (k.modifySpace t.space f).currentTask? = some t := cur
  simp only [Memory.space, KernelData.currentSpace?, ct, Option.bind_some]
  change ((k.spaces.modify t.space f)[t.space]?).getD default = f sp
  rw [Std.TreeMap.getElem?_modify_self, show k.spaces[t.space]? = some sp from found]
  rfl

include valid

/-- **After `mprotect`, a mapped page of the changed prefix has the new permissions** (same
backing). -/
theorem protect_mappingAt (a : Mprotect.Arguments) (n : Nat) {x : Nat}
    (inside : ¬Outside (a.address.toNat / BackingStore.pageSize) n x) {m : AddressSpace.Mapping}
    (old : sp.mappingAt? x = some m) :
    (Memory.space (Mprotect.protect k t.space a n)).mappingAt? x =
      some { m with permissions := a.permissions } := by
  unfold Outside at inside
  rw [Mprotect.protect, modify_space_eq cur found]
  change (sp.protectPages _ n a.permissions).mapping? (x / BackingStore.pageSize) = _
  rw [protectPages_inside sp _ n a.permissions (valid).2 (by omega) (by omega)]
  change (sp.mapping? (x / BackingStore.pageSize)).map _ = _
  rw [show sp.mapping? (x / BackingStore.pageSize) = some m from old]
  rfl

/-- An anonymous page made read-write by `mprotect` admits reads and writes. -/
theorem protect_accessible (a : Mprotect.Arguments) (n : Nat)
    {access : X86.Helpers.Memory_Access_Type}
    (allows : a.permissions.allows (LinuxUser.Machine.Platform.access access) = true)
    {b : BitVec 64} {len : Nat}
    (inside : ∀ i < len, ¬Outside (a.address.toNat / BackingStore.pageSize) n (b.toNat + i))
    (anon : ∀ i < len, ∃ m, sp.mappingAt? (b.toNat + i) = some m ∧ (∃ p, m.backing = some p) ∧
      m.kind = .privateAnonymous) :
    Accessible access (Mprotect.protect k t.space a n) b len := by
  intro i hi
  obtain ⟨m, hm, ⟨p, hp⟩, hk⟩ := anon i hi
  refine ⟨_, protect_mappingAt cur found valid a n (inside i hi) hm, ?_⟩
  unfold AddressSpace.Mapping.pagePermissions
  simp only [hp, hk]
  exact allows

/-- The frame of a successful `mprotect` keeps the backing store and the locations. -/
theorem protect_location (a : Mprotect.Arguments) (n x : Nat) :
    Memory.location (Memory.space (Mprotect.protect k t.space a n)) x =
      Memory.location (Memory.space k) x :=
  mprotect_location cur found valid a n x

end ProtectSpace

end ProtectCall

/-! ## `brk` -/

section Brk

open Syscalls Syscalls.Memory LinuxUserProofs.VM

open Lean Meta Elab Tactic in
/-- Expose the two private `brk` data-limit checks used by the growth proof. -/
elab "unfold_brk_data_checks" : tactic => do
  let g ← getMainGoal
  let t ← g.getType
  let t' ← deltaExpand t fun n =>
    [`LinuxUser.Syscalls.Memory.Brk.dataRefusal, `LinuxUser.Syscalls.Memory.Brk.dataVmRefusal].contains (privateToUserName n)
  replaceMainGoal [← g.replaceTargetDefEq t']

/-- **`brk` headroom under `RLIMIT_DATA`**: whatever sharing the model assumes of a writable
mapping, the writable private pages and a growth of `pages` stay within the soft limit, so the
`data_vm` check neither refuses nor stops at its gap. Holds when `RLIMIT_DATA` is not set. -/
def DataHeadroom (sp : AddressSpace) (limits : ResourceLimits) (pages : Nat) : Prop :=
  ∀ limit, limits[RLIMIT_DATA]? = some limit →
    ∀ Q : AddressSpace.Region → Bool,
      ¬ (limit.soft.toNat / BackingStore.pageSize <
        sp.regions.foldl (fun n _ region => if (region.permissions.write = true ∧ region.growsDown = false) ∧
          Q region = false then n + region.pageCount else n) 0 + pages)

theorem dataHeadroom_unset {sp : AddressSpace} {limits : ResourceLimits} (pages : Nat)
    (h : limits[RLIMIT_DATA]? = none) : DataHeadroom sp limits pages := fun limit hl => by
  rw [h] at hl; cases hl

/-- The kernel after `brk` grows the break to `addr`: fresh read-write pages from the old break's
page, then the new break. -/
abbrev brkGrown (k : KernelData) (task : Task) (sp : AddressSpace) (addr : BitVec 64) : KernelData :=
  (k.mapFreshPages task.space (BackingStore.pageCount sp.programBreak.current)
    (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current) ⟨true, true, false⟩).modifySpace
      task.space (fun space => { space with programBreak := { sp.programBreak with current := addr.toNat } })

/-- `brk`'s reply read on an error answer: an unresolved data-limit refusal, an allocation
failure of a change across pages, or a rejected reply. -/
private theorem brkChoice_read_error {α : Type} (r c : Bool) (e : Errno) (k : KernelData)
    (ys : List Answer) (cpu : CpuInfo) (g : Brk.Choice r c → SysM α) :
    StateT.bind (Brk.Choice.read r c) g ⟨k, .error e :: ys, [], none, cpu⟩ =
      if limited : e = Errno.ENOSPC ∧ r = true then g (.dataLimit limited.2) ⟨k, ys, [], none, cpu⟩
      else if failed : e = Errno.ENOMEM ∧ c = true then g (.outOfMemory failed.2) ⟨k, ys, [], none, cpu⟩
      else .error (.input .invalid) := by
  by_cases h1 : e = Errno.ENOSPC ∧ r = true
  · obtain ⟨rfl, rfl⟩ := h1
    rfl
  by_cases h2 : e = Errno.ENOMEM ∧ c = true
  · obtain ⟨rfl, rfl⟩ := h2
    rw [dif_neg h1, dif_pos ⟨rfl, rfl⟩]
    cases r <;> rfl
  rw [dif_neg h1, dif_neg h2]
  simp only [Brk.Choice.read, readAnswer, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    set, MonadStateOf.set, StateT.set, pure, StateT.pure, Except.bind, Except.pure, dif_neg h1, dif_neg h2]
  rfl

set_option maxHeartbeats 800000 in
/-- **A `brk` that grows the break by whole pages**, run on any answers: a rejected reply, the old
break with nothing changed, or the new break with fresh pages over a range that was free. -/
theorem brk_grow_run (k : KernelData) (task : Task) (sp : AddressSpace) (cpu : CpuInfo) (proc : Process)
    (ht : k.currentTask? = some task) (hs : k.currentSpace? = some sp)
    (hp : k.currentProcess? = some proc) (answers : List Answer)
    (addr : BitVec 64) (hst : sp.programBreak.start ≤ sp.programBreak.current)
    (hgt : sp.programBreak.current < addr.toNat) (hle : addr.toNat ≤ Range.taskSize)
    (hpg : BackingStore.pageCount sp.programBreak.current < BackingStore.pageCount addr.toNat)
    (hdata : DataHeadroom sp proc.limits (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current)) :
    (∃ e, (Brk.execute ⟨addr⟩).run ⟨k, answers, [], none, cpu⟩ = .error (.input e)) ∨
    (∃ rest, (Brk.execute ⟨addr⟩).run ⟨k, answers, [], none, cpu⟩ =
      .ok (BitVec.ofNat 64 sp.programBreak.current, ⟨k, rest, [], none, cpu⟩)) ∨
    (∃ rest, (Brk.execute ⟨addr⟩).run ⟨k, answers, [], none, cpu⟩ =
      .ok (addr, ⟨brkGrown k task sp addr, rest, [], none, cpu⟩) ∧
      sp.Unmapped (BackingStore.pageCount sp.programBreak.current)
        (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current + 1)) := by
  suffices H : ∀ r, (Brk.execute ⟨addr⟩).run ⟨k, answers, [], none, cpu⟩ = r →
      (∃ e, r = .error (.input e)) ∨
      (∃ rest, r = .ok (BitVec.ofNat 64 sp.programBreak.current, ⟨k, rest, [], none, cpu⟩)) ∨
      (∃ rest, r = .ok (addr, ⟨brkGrown k task sp addr, rest, [], none, cpu⟩) ∧
        sp.Unmapped (BackingStore.pageCount sp.programBreak.current)
          (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current + 1)) by
    rcases H _ rfl with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  intro r
  unfold Brk.execute
  unfold_brk_data_checks
  have hp' : k.currentProcess? = some proc := hp
  have h1 : ¬ addr.toNat = sp.programBreak.current := Nat.ne_of_gt hgt
  have h2 : ¬ Range.taskSize < addr.toNat := Nat.not_lt.2 hle
  have h3 : ¬ addr.toNat < sp.programBreak.start := Nat.not_lt.2 (Nat.le_trans hst (Nat.le_of_lt hgt))
  have h4 : ¬ BackingStore.pageCount addr.toNat < BackingStore.pageCount sp.programBreak.current := Nat.not_lt.2 (Nat.le_of_lt hpg)
  have h5 : ¬ BackingStore.pageCount addr.toNat = BackingStore.pageCount sp.programBreak.current := Nat.ne_of_gt hpg
  have dataLimit : (proc.limits.limit RLIMIT_DATA).toOption = proc.limits[RLIMIT_DATA]? := rfl
  simp [getCurrentTask, getAddressSpace, getProcess, ht, hs, hp', dataLimit, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure, h1, h2, h3, h4, h5, hpg]
  have rd : ∀ (ys : List Answer) (x : Answer) (g : Answer → SysM (BitVec 64)),
      StateT.bind readAnswer g ⟨k, x :: ys, [], none, cpu⟩ = g x ⟨k, ys, [], none, cpu⟩ :=
    fun _ _ _ => rfl
  have rd0 : ∀ (g : Answer → SysM (BitVec 64)),
      StateT.bind readAnswer g ⟨k, [], [], none, cpu⟩ = .error (.input .missing) := fun _ => rfl
  have hpf : ∀ (f : Bool → SysM (BitVec 64)) (s : Context), StateT.bind (StateT.pure false) f s = f false s :=
    fun _ _ => rfl
  cases hl : proc.limits[RLIMIT_DATA]?
  all_goals
    simp only [Option.bind_none, Option.bind_some]
    try simp only [hdata _ hl, decide_false, Bool.false_and, ↓reduceIte]
    repeat' split
    all_goals first
      | (intro h; subst h; exact Or.inr (Or.inl ⟨_, rfl⟩))
      | skip
    all_goals
      try simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      cases answers with
      | nil =>
        (try simp only [hpf, Bool.false_eq_true, ↓reduceIte])
        (try simp only [rd0]); intro h; subst h; exact Or.inl ⟨_, rfl⟩
      | cons a rest =>
        try simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        try simp only [rd]
        cases a
        all_goals try simp only [brkChoice_read_error]
        all_goals
          try simp only []
          repeat' split
          all_goals first
            | (intro h; subst h; exact Or.inr (Or.inl ⟨_, rfl⟩))
            | (intro h; subst h; exact Or.inl ⟨_, rfl⟩)
            | (intro h; subst h; exact Or.inr (Or.inr ⟨⟨_, rfl⟩, by assumption⟩))

/-- **Every reply to a growing `brk`.** -/
theorem brk_grow_every (k : KernelData) (task : Task) (sp : AddressSpace) (cpu : CpuInfo) (proc : Process)
    (ht : k.currentTask? = some task) (hs : k.currentSpace? = some sp)
    (hp : k.currentProcess? = some proc) (hk : NoKvm k) (answers : List Answer) (raw : RawArguments)
    (hst : sp.programBreak.start ≤ sp.programBreak.current)
    (hgt : sp.programBreak.current < raw.arg1.toNat) (hle : raw.arg1.toNat ≤ Range.taskSize)
    (hpg : BackingStore.pageCount sp.programBreak.current < BackingStore.pageCount raw.arg1.toNat)
    (hdata : DataHeadroom sp proc.limits
      (BackingStore.pageCount raw.arg1.toNat - BackingStore.pageCount sp.programBreak.current)) :
    (∃ e, Syscalls.execute k Brk.number raw answers cpu = .error (.input e)) ∨
      Syscalls.execute k Brk.number raw answers cpu =
        .ok ⟨.returns (BitVec.ofNat 64 sp.programBreak.current), k, []⟩ ∨
      (Syscalls.execute k Brk.number raw answers cpu =
        .ok ⟨.returns raw.arg1, brkGrown k task sp raw.arg1, []⟩ ∧
        sp.Unmapped (BackingStore.pageCount sp.programBreak.current)
          (BackingStore.pageCount raw.arg1.toNat - BackingStore.pageCount sp.programBreak.current + 1)) := by
  change (∃ e, runOutcome k answers (withDriverReleaseOnReturn
      (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩)) cpu = .error (.input e)) ∨
    runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩)) cpu =
        .ok ⟨.returns (BitVec.ofNat 64 sp.programBreak.current), k, []⟩ ∨
    (runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩)) cpu =
        .ok ⟨.returns raw.arg1, brkGrown k task sp raw.arg1, []⟩ ∧ _)
  have present : k.currentTask?.isSome = true := by rw [ht]; rfl
  have nkG : NoKvm (brkGrown k task sp raw.arg1) := ⟨hk.files, hk.vms⟩
  have prG : (brkGrown k task sp raw.arg1).currentTask?.isSome = true := present
  have mapRun : ∀ (x : SysM (BitVec 64)) (c : Context),
      (Outcome.returns <$> x).run c = (x.run c).map fun p => (.returns p.1, p.2) := by
    intro x c
    simp only [StateT.run, Functor.map, StateT.map, bind, Except.bind]
    cases x c <;> rfl
  rcases brk_grow_run k task sp cpu proc ht hs hp answers raw.arg1 hst hgt hle hpg hdata with
    ⟨e, he⟩ | ⟨rest, he⟩ | ⟨rest, he, hU⟩
  · left
    refine ⟨e, runOutcome_release_error k answers _ _ ?_⟩
    rw [mapRun, he]; rfl
  · have ran : (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩).run ⟨k, answers, [], none, cpu⟩ =
        .ok (.returns (BitVec.ofNat 64 sp.programBreak.current), ⟨k, rest, [], none, cpu⟩) := by
      rw [mapRun, he]; rfl
    rcases runOutcome_release_every (fun v k' => v = BitVec.ofNat 64 sp.programBreak.current ∧ k' = k)
        ⟨rfl, rfl⟩ ran hk.allKvmReferenced present with h | ⟨v, k', ⟨rfl, rfl⟩, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have ran : (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩).run ⟨k, answers, [], none, cpu⟩ =
        .ok (.returns raw.arg1, ⟨brkGrown k task sp raw.arg1, rest, [], none, cpu⟩) := by
      rw [mapRun, he]; rfl
    rcases runOutcome_release_every (fun v k' => v = raw.arg1 ∧ k' = brkGrown k task sp raw.arg1)
        ⟨rfl, rfl⟩ ran nkG.allKvmReferenced prG with h | ⟨v, k', ⟨rfl, rfl⟩, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, hU⟩)

/-- **`brk(0)`**, the query (or any address below the heap's start): the break, nothing changed. -/
theorem brk_query_every (k : KernelData) (task : Task) (sp : AddressSpace) (cpu : CpuInfo)
    (ht : k.currentTask? = some task) (hs : k.currentSpace? = some sp) (hk : NoKvm k)
    (answers : List Answer) (raw : RawArguments) (below : raw.arg1.toNat < sp.programBreak.start) :
    (∃ e, Syscalls.execute k Brk.number raw answers cpu = .error (.input e)) ∨
      Syscalls.execute k Brk.number raw answers cpu =
        .ok ⟨.returns (BitVec.ofNat 64 sp.programBreak.current), k, []⟩ := by
  change (∃ e, runOutcome k answers (withDriverReleaseOnReturn
      (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩)) cpu = .error (.input e)) ∨
    runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩)) cpu =
        .ok ⟨.returns (BitVec.ofNat 64 sp.programBreak.current), k, []⟩
  have present : k.currentTask?.isSome = true := by rw [ht]; rfl
  have ran : (Outcome.returns <$> Brk.execute ⟨raw.arg1⟩).run ⟨k, answers, [], none, cpu⟩ =
      .ok (.returns (BitVec.ofNat 64 sp.programBreak.current), ⟨k, answers, [], none, cpu⟩) := by
    simp [Brk.execute, getCurrentTask, getAddressSpace, ht, hs, StateT.run, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure, below, Functor.map,
      StateT.map]
  rcases runOutcome_release_every (fun v k' => v = BitVec.ofNat 64 sp.programBreak.current ∧ k' = k)
      ⟨rfl, rfl⟩ ran hk.allKvmReferenced present with h | ⟨v, k', ⟨rfl, rfl⟩, h⟩
  · exact Or.inl h
  · exact Or.inr h

end Brk

/-! ## Kernels with the same memory view -/

/-- Two kernel data with the same mappings, backing store and file system: every memory fact
transfers (`brkGrown` against the plain fresh mapping, for one). -/
structure SameView (k k' : KernelData) : Prop where
  mappings : ∀ x, (Memory.space k').mappingAt? x = (Memory.space k).mappingAt? x
  backing : k'.backing = k.backing
  tree : k'.fileSystem = k.fileSystem

namespace SameView

variable {k k' : KernelData} (h : SameView k k')
include h

theorem location (x : Nat) : Memory.location (Memory.space k') x = Memory.location (Memory.space k) x := by
  simp only [Memory.location, AddressSpace.resolve, h.mappings x]

theorem accessible {access a n} (ha : Accessible access k a n) : Accessible access k' a n := by
  intro i hi; obtain ⟨m, hm, al⟩ := ha i hi; exact ⟨m, (h.mappings _).trans hm, al⟩

theorem readable {a n} (hr : Readable k a n) : Readable k' a n := ⟨hr.1, h.accessible hr.2⟩

theorem apart {a n b m} (hap : Apart k a n b m) : Apart k' a n b m := by
  intro i hi j hj cell l1 l2
  rw [h.location] at l1 l2
  exact hap i hi j hj cell l1 l2

theorem writable {code a n} (hw : Writable code k a n) : Writable code k' a n :=
  ⟨hw.1, h.accessible hw.2.1, fun x hx => h.apart (hw.2.2 x hx)⟩

theorem memByte {a : BitVec 64} (low : a.toNat < Memory.userLimit) : memByte k' a = memByte k a := by
  rw [memByte_kernel _ _ low, memByte_kernel _ _ low]
  unfold Memory.byte
  rw [h.location, h.backing]

theorem allocated (al : Allocated k) : Allocated k' :=
  ⟨fun p hp => by rw [h.backing]; rw [h.tree] at hp; exact al.files p hp,
    fun x p off loc => by rw [h.backing]; rw [h.location] at loc; exact al.mapped x p off loc⟩

theorem allInjective (inj : AllInjective k) : AllInjective k' := by
  intro x y hx hy ne cell l1 l2
  rw [h.location] at l1 l2
  exact inj x y hx hy ne cell l1 l2

end SameView

/-- `brkGrown` is the fresh mapping with a new break. -/
theorem brkGrown_view {k : KernelData} {t : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some t) (found : k.space? t.space = some sp) (addr : BitVec 64) :
    SameView (k.mapFreshPages t.space (BackingStore.pageCount sp.programBreak.current)
      (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current) ⟨true, true, false⟩)
      (brkGrown k t sp addr) := by
  let mid := k.mapFreshPages t.space (BackingStore.pageCount sp.programBreak.current)
    (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current) ⟨true, true, false⟩
  have post := Musl.InitTls.mapFresh_current cur found (BackingStore.pageCount sp.programBreak.current)
    (BackingStore.pageCount addr.toNat - BackingStore.pageCount sp.programBreak.current) ⟨true, true, false⟩
  have task : mid.currentTask? = some t := cur
  have selected := post.1
  change mid.currentTask?.bind _ = _ at selected
  rw [task, Option.bind_some] at selected
  have frame := brkSet task selected { sp.programBreak with current := addr.toNat } (fun _ => True)
  exact ⟨fun x => frame.mappings x trivial, rfl, rfl⟩

end ProvableZdr.Llama2c.Basic.Space
