import ProvableZdr.Llama2c.Musl.Mman.Mprotect

/-! # The kernel replies to a munmap of the current address space -/

namespace ProvableZdr.Llama2c.Musl.Mman.Unmap

open X86.UserProcess LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs
open LinuxUserProofs.VM ProvableZdr.Llama2c

abbrev eff {sp : AddressSpace} (k : KernelData) (t : Task) (a : Munmap.Arguments) (ch : Munmap.Choice sp a) :=
  Munmap.effect k t.space a ch

theorem effect_keeps {sp : AddressSpace} (k : KernelData) (t : Task) (a : Munmap.Arguments) (ch : Munmap.Choice sp a) :
    let k' := (eff k t a ch).kernel
    k'.openFiles = k.openFiles ∧ k'.kvm = k.kvm ∧ k'.currentTask? = k.currentTask? ∧
    k'.current = k.current ∧ k'.tasks = k.tasks ∧ k'.processes = k.processes ∧ k'.backing = k.backing := by
  cases ch <;> by_cases h : Munmap.valid a = true <;>
    simp only [eff, Munmap.effect, h, if_true, if_false, Effect.returning] <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem decodeReply (sp : AddressSpace) (a : Munmap.Arguments) (k : KernelData) (answers : List Answer) (cpu : CpuInfo) :
    (∃ err, (Munmap.Choice.read sp a).run ⟨k, answers, [], none, cpu⟩ = .error (.input err)) ∨
    ∃ ch rest, (Munmap.Choice.read sp a).run ⟨k, answers, [], none, cpu⟩ =
        .ok (ch, ⟨k, rest, [], none, cpu⟩) := by
  cases answers with
  | nil => exact .inl ⟨.missing, rfl⟩
  | cons x xs =>
    cases x with
    | value n => cases n with
      | zero => exact .inr ⟨.released, xs, rfl⟩
      | succ n => exact .inl ⟨.invalid, rfl⟩
    | error e =>
      by_cases allowed : Munmap.mayFailWith sp a e = true <;>
        simp [Munmap.Choice.read, readAnswer, allowed] <;>
        first | exact .inr ⟨_, _, rfl⟩ | exact .inl ⟨_, rfl⟩
    | _ => exact .inl ⟨.invalid, rfl⟩

private theorem handler (k : KernelData) (t : Task) (sp : AddressSpace) (a : Munmap.Arguments)
    (ht : k.currentTask? = some t) (hs : k.currentSpace? = some sp) (hk : NoKvm k)
    (untagged : Munmap.validOnlyUntagged a = false) (ctx : Context) (hctx : ctx.kernel = k) :
    (Outcome.returns <$> Munmap.execute a).run ctx =
      (do let (ch, c) ← (Munmap.Choice.read sp a).run ctx
          pure (Outcome.returns (eff k t a ch).value, { c with kernel := (eff k t a ch).kernel })) := by
  have apic := Basic.Space.apicOverlaps_noKvm hk t.space a.address.toNat (Range.byteLength a.length)
  subst hctx
  simp [Munmap.execute, untagged, KernelData.driverProtects, apic, getCurrentTask, getAddressSpace, applyEffect,
    setKernel, ht, hs, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, Except.bind, Except.pure, Functor.map, StateT.map]
  cases Munmap.Choice.read sp a ctx <;> rfl

section Replies

variable (k : KernelData) (t : Task) (sp : AddressSpace) (raw : RawArguments) (cpu : CpuInfo)
    (ht : k.currentTask? = some t) (hs : k.currentSpace? = some sp) (hk : NoKvm k)
include ht hs hk

/-- The canonical packet for either choice is accepted, including environmental errors, unless
the address is valid only without its tag bits (`Munmap.validOnlyUntagged`, a gap). -/
theorem execute_choice (untagged : Munmap.validOnlyUntagged (.decode raw) = false)
    (ch : Munmap.Choice sp (.decode raw)) :
    let e := eff k t (.decode raw) ch
    Syscalls.execute k Munmap.number raw ch.toAnswers cpu = .ok ⟨.returns e.value, e.kernel, []⟩ := by
  let a := Munmap.Arguments.decode raw
  obtain ⟨op, kv, ct, -⟩ := effect_keeps k t a ch
  have nk : NoKvm (eff k t a ch).kernel :=
    ⟨fun i f h => hk.files i f (op ▸ h), (congrArg (fun s => s.vms.toList) kv).trans hk.vms⟩
  apply runOutcome_release_returns (body := Outcome.returns <$> Munmap.execute a)
    (cpu' := cpu) (growths := none) _ _ _ _
    _ nk.allKvmReferenced (by rw [ct, ht]; rfl)
  rw [handler k t sp a ht hs hk untagged _ rfl]
  have rd : (Munmap.Choice.read sp a).run ⟨k, ch.toAnswers, [], none, cpu⟩ =
      .ok (ch, ⟨k, [], [], none, cpu⟩) := by
    cases ch with
    | released => rfl
    | failed e allowed =>
      change Munmap.mayFailWith sp a e = true at allowed
      simp [Munmap.Choice.read, Munmap.Choice.toAnswers, readAnswer, allowed]; rfl
  rw [rd]; rfl

/-- Unless the address is valid only without its tag bits, every packet is rejected on input or
returns a modeled effect without a further event. -/
theorem execute_every_untagged (untagged : Munmap.validOnlyUntagged (.decode raw) = false)
    (answers : List Answer) :
    (∃ err, Syscalls.execute k Munmap.number raw answers cpu = .error (.input err)) ∨
    ∃ ch : Munmap.Choice sp (.decode raw), let e := eff k t (.decode raw) ch
          Syscalls.execute k Munmap.number raw answers cpu = .ok ⟨.returns e.value, e.kernel, []⟩ := by
  let a := Munmap.Arguments.decode raw
  let body := Outcome.returns <$> Munmap.execute a
  change (∃ err, runOutcome k answers (withDriverReleaseOnReturn body) cpu = _) ∨ _
  rcases decodeReply sp a k answers cpu with ⟨err, rd⟩ | ⟨ch, rest, rd⟩
  · left
    refine ⟨err, runOutcome_release_error k answers body _ ?_⟩
    rw [show body = _ from rfl, handler k t sp a ht hs hk untagged _ rfl, rd]; rfl
  · obtain ⟨op, kv, ct, -⟩ := effect_keeps k t a ch
    have nk : NoKvm (eff k t a ch).kernel :=
      ⟨fun i f h => hk.files i f (op ▸ h), (congrArg (fun s => s.vms.toList) kv).trans hk.vms⟩
    have ran : body.run ⟨k, answers, [], none, cpu⟩ =
        .ok (.returns (eff k t a ch).value, ⟨(eff k t a ch).kernel, rest, [], none, cpu⟩) := by
      dsimp only [body]; rw [handler k t sp a ht hs hk untagged _ rfl, rd]; rfl
    rcases runOutcome_release_every (fun v k' => v = (eff k t a ch).value ∧ k' = (eff k t a ch).kernel)
      ⟨rfl, rfl⟩ ran nk.allKvmReferenced (by rw [ct, ht]; rfl) with err | ⟨_, _, ⟨rfl, rfl⟩, ok⟩
    · exact .inl err
    · exact .inr ⟨ch, ok⟩

/-- Every packet is rejected (on input, or at the tagged-address gap, `Munmap.validOnlyUntagged`)
or returns a modeled effect without a further event. -/
theorem execute_every (answers : List Answer) :
    (∃ err, Syscalls.execute k Munmap.number raw answers cpu = .error err) ∨
    ∃ ch : Munmap.Choice sp (.decode raw), let e := eff k t (.decode raw) ch
          Syscalls.execute k Munmap.number raw answers cpu = .ok ⟨.returns e.value, e.kernel, []⟩ := by
  cases untagged : Munmap.validOnlyUntagged (.decode raw) with
  | true =>
    left
    let body := Outcome.returns <$> Munmap.execute (.decode raw)
    refine ⟨_, runOutcome_release_error k answers body (.gap Munmap.taggedAddress) ?_⟩
    simp [body, Munmap.execute, untagged, StateT.run, Functor.map, StateT.map, bind, StateT.bind,
      throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind]
  | false =>
    rcases execute_every_untagged k t sp raw cpu ht hs hk untagged answers with ⟨err, h⟩ | h
    · exact .inl ⟨_, h⟩
    · exact .inr h

end Replies

/-- The call keeps the backing store. -/
theorem effect_backing {sp : AddressSpace} (k : KernelData) (t : Task) (a : Munmap.Arguments) (ch : Munmap.Choice sp a) :
    (eff k t a ch).kernel.backing = k.backing := by
  cases ch <;> by_cases h : Munmap.valid a = true <;>
    simp only [eff, Munmap.effect, h, if_true, if_false, Effect.returning] <;> rfl

/-- The current task is the entry's. -/
theorem effect_currentTask {sp : AddressSpace} (k : KernelData) (t : Task) (a : Munmap.Arguments) (ch : Munmap.Choice sp a) :
    (eff k t a ch).kernel.currentTask? = k.currentTask? := (effect_keeps k t a ch).2.2.1

/-- A failed call keeps every mapping (an environmental failure may split region descriptors). -/
theorem effect_failed_mapping {k : KernelData} {t : Task} {sp choiceSpace : AddressSpace}
    (ht : k.currentTask? = some t) (hs : k.space? t.space = some sp) (valid : Basic.Space.RegionsOk sp)
    (a : Munmap.Arguments) (ch : Munmap.Choice choiceSpace a) (bad : (eff k t a ch).value ≠ 0) (x : Nat) :
    (Memory.space (eff k t a ch).kernel).mappingAt? x = (Memory.space k).mappingAt? x := by
  cases ch with
  | failed err =>
    by_cases h : Munmap.valid a = true
    · simp only [eff, Munmap.effect, Effect.returning, h, if_true]
      exact (Basic.Space.splitRange ht hs _ _ valid.2).mappings x trivial
    · simp only [eff, Munmap.effect, Effect.returning, h, Bool.false_eq_true, if_false]
  | released =>
    by_cases h : Munmap.valid a = true
    · simp only [eff, Munmap.effect, h, if_true, Effect.returning] at bad; exact absurd rfl bad
    · simp only [eff, Munmap.effect, h, Bool.false_eq_true, if_false, Effect.returning]

/-- A successful call removes every page of the rounded range. -/
theorem effect_released_mapping {k : KernelData} {t : Task} {sp choiceSpace : AddressSpace}
    (ht : k.currentTask? = some t) (hs : k.space? t.space = some sp) (valid : Basic.Space.RegionsOk sp)
    (a : Munmap.Arguments) (ch : Munmap.Choice choiceSpace a) (ok : (eff k t a ch).value = 0) (x : Nat)
    (inside : ¬Basic.Space.Outside (a.address.toNat / BackingStore.pageSize) (Range.pageCount a.length) x) :
    (Memory.space (eff k t a ch).kernel).mappingAt? x = none := by
  cases ch with
  | failed err =>
    exfalso
    have ne := Basic.Space.errno_result_ne_zero err
    by_cases h : Munmap.valid a = true <;>
      simp only [eff, Munmap.effect, Effect.returning, h, if_true, if_false] at ok
    · exact ne ok
    · exact Basic.Space.errno_result_ne_zero _ ok
  | released =>
    by_cases h : Munmap.valid a = true
    · simp only [eff, Munmap.effect, h, if_true, Effect.returning]
      have found := modify_space_some hs (fun s => s.unmapPages
        (a.address.toNat / BackingStore.pageSize) (Range.pageCount a.length))
      have ct : (k.unmapPages t.space (a.address.toNat / BackingStore.pageSize)
        (Range.pageCount a.length)).currentTask? = some t := ht
      unfold Memory.space KernelData.currentSpace?
      rw [ct, Option.bind_some, show (k.unmapPages _ _ _).space? _ = _ from found, Option.getD_some,
        LinuxUserProofs.Memory.Regions.mappingAt?_eq_mappings,
        LinuxUserProofs.Memory.Regions.unmapPages_mapping _ _ _ _ valid.1 valid.2]
      unfold Basic.Space.Outside at inside
      rw [if_neg inside]
    · exfalso
      simp only [eff, Munmap.effect, h, Bool.false_eq_true, if_false, Effect.returning] at ok
      exact Basic.Space.errno_result_ne_zero _ ok

end ProvableZdr.Llama2c.Musl.Mman.Unmap
