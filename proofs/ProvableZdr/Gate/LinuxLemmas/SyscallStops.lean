import LinuxUserProofs.Step.SyscallChoices

/-! # mmap and munmap: the stops their runs never take

Trial port to the v0.0.4 release branches. lean-x86 v0.0.4 has no `ExampleProofs` library, and
The proofs package copies only part of its `SyscallChoices` file (`LinuxUserProofs.Syscalls`).
This file holds the rest, copied from lean-x86's
`ExampleProofs/LinuxUser/Proofs/SyscallChoices.lean` (the three private helpers, `mmap_answers_cast`,
`mmap_run_present` and lines 426-891), with the removed library's `Memory.space`/`spaceId` (namespace
`LinuxUser`) replaced by the same definitions `LinuxUserProofs.Memory.space`/`spaceId`, as upstream's
copy does. -/

open LinuxUser LinuxUser.Syscalls LinuxUserProofs.Syscalls

namespace ProvableZdr.Gate.LinuxLemmas.SyscallStops

variable {cpu : CpuInfo}

private theorem run_eq (kernel : KernelData) (answers : List Answer)
    (body : SysM (BitVec 64)) :
    run kernel answers body cpu = (do
      let (value, context) ← body.run { kernel, answers, cpu }
      if !context.answers.isEmpty then throw (.input .extra)
      return { outcome := .returns value, kernel := context.kernel, events := context.events }) := by
  unfold run runOutcome
  simp only [Functor.map, StateT.map, StateT.run]
  cases body { kernel, answers, cpu } with
  | error error => rfl
  | ok value => rfl

private theorem mmap_supported_anonymous (arguments : Memory.Mmap.Arguments)
    (supported : Memory.Mmap.supported arguments = true) :
    arguments.hasFlag Memory.Mmap.Arguments.MAP_ANONYMOUS = true := by
  simp only [Memory.Mmap.supported, Bool.and_eq_true] at supported
  exact supported.1.1

private theorem and_eq_false_not_both {first second : Bool}
    (false : (first && second) = false) :
    ¬ (first = true ∧ second = true) := by
  cases first <;> cases second <;> simp_all

theorem mmap_answers_cast {first second : AddressSpace} {floor : Nat} {arguments : Memory.Mmap.Arguments}
    {form : Memory.Mmap.Form} (same : first = second)
    (choice : Memory.Mmap.Choice first floor arguments form) :
    (same ▸ choice).toAnswers = choice.toAnswers := by
  cases same
  rfl


theorem mmap_run_present (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (packet : List Answer) (supported : Memory.Mmap.supported arguments = true)
    (apic : (arguments.replaces && kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false)
    (result : Result) (success : run kernel packet (Memory.Mmap.execute arguments) cpu = .ok result) :
    kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel) := by
  have anonymous := mmap_supported_anonymous arguments supported
  cases spaceFound : kernel.currentSpace? with
  | none =>
    cases taskFound : kernel.currentTask? with
    | none => simp [run_eq, Memory.Mmap.execute, supported, anonymous, getCurrentTask,
        getAddressSpace, taskFound] at success <;> cases success
    | some task =>
      replace apic : (arguments.replaces && kernel.driverProtects task.space
          arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false := by
        simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
          Option.map_some, Option.getD_some] using apic
      have apicSafe := and_eq_false_not_both apic
      simp [run_eq, Memory.Mmap.execute, supported, anonymous, getCurrentTask,
        apicSafe, getAddressSpace, taskFound, spaceFound] at success <;> cases success
  | some space => simp [LinuxUserProofs.Memory.space, spaceFound]


theorem mmap_read_rejects (kernel : KernelData) (space : AddressSpace) (floor : Nat)
    (arguments : Memory.Mmap.Arguments) (form : Memory.Mmap.Form) (answers : List Answer)
    {stop : Stop}
    (failed : (Memory.Mmap.Choice.read space floor arguments form).run
      { kernel, answers := answers, cpu } = .error stop) :
    stop = .input .missing ∨ stop = .input .invalid := by
  cases answers with
  | nil =>
    simp [Memory.Mmap.Choice.read, readAnswer] at failed <;> cases failed <;> exact .inl rfl
  | cons answer rest =>
    cases answer with
    | value address =>
      by_cases candidate : arguments.Candidate space floor address <;>
        simp [Memory.Mmap.Choice.read, readAnswer, candidate] at failed <;> cases failed <;>
        exact .inr rfl
    | flag value | bytes value | yield | ok | interrupt =>
      simp [Memory.Mmap.Choice.read, readAnswer] at failed <;> cases failed <;> exact .inr rfl
    | error error =>
      cases replaces : arguments.replaces with
      | false =>
        simp [Memory.Mmap.Choice.read, readAnswer, replaces] at failed <;> split at failed <;>
          cases failed <;> exact .inr rfl
      | true =>
        cases rest with
        | nil =>
          simp [Memory.Mmap.Choice.read, readAnswer, replaces] at failed <;> cases failed <;>
            exact .inl rfl
        | cons second rest =>
          cases second with
          | flag late =>
            cases late <;> simp [Memory.Mmap.Choice.read, readAnswer, replaces] at failed <;>
              split at failed <;> cases failed <;> exact .inr rfl
          | value value | error error | bytes value | yield | ok | interrupt =>
            simp [Memory.Mmap.Choice.read, readAnswer, replaces] at failed <;> cases failed <;>
              exact .inr rfl

theorem mmap_read_not_unsupported (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (answers : List Answer) :
    (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments)).run { kernel, answers := answers, cpu } ≠
      .error .unsupported := fun failed => by
  rcases mmap_read_rejects kernel _ _ arguments _ answers failed with stop | stop <;> cases stop

theorem mmap_read_not_gap (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (answers : List Answer) (reason : String) :
    (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments)).run { kernel, answers := answers, cpu } ≠
      .error (.gap reason) := fun failed => by
  rcases mmap_read_rejects kernel _ _ arguments _ answers failed with stop | stop <;> cases stop

theorem mmap_read_not_environment (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (answers : List Answer) (reason : String) :
    (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments)).run { kernel, answers := answers, cpu } ≠
      .error (.environment reason) := fun failed => by
  rcases mmap_read_rejects kernel _ _ arguments _ answers failed with stop | stop <;> cases stop

theorem mmap_read_not_invariant (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (answers : List Answer) (what : String) :
    (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments)).run { kernel, answers := answers, cpu } ≠
      .error (.invariant what) := fun failed => by
  rcases mmap_read_rejects kernel _ _ arguments _ answers failed with stop | stop <;> cases stop

/-- `Memory.Munmap.Choice.read` fails only on a reply that is too short or invalid, as
`mmap_read_rejects` says of mmap's reader. -/
theorem munmap_read_rejects (kernel : KernelData) (space : AddressSpace)
    (arguments : Memory.Munmap.Arguments) (answers : List Answer) {stop : Stop}
    (failed : (Memory.Munmap.Choice.read space arguments).run
      { kernel, answers := answers, cpu } = .error stop) :
    stop = .input .missing ∨ stop = .input .invalid := by
  cases answers with
  | nil =>
    simp [Memory.Munmap.Choice.read, readAnswer] at failed <;> cases failed <;> exact .inl rfl
  | cons answer rest =>
    cases answer with
    | value value =>
      cases value <;> simp [Memory.Munmap.Choice.read, readAnswer] at failed <;> cases failed <;>
        exact .inr rfl
    | error error =>
      by_cases allowed : Memory.Munmap.mayFailWith space arguments error = true <;>
        simp [Memory.Munmap.Choice.read, readAnswer, allowed] at failed <;> cases failed <;>
        exact .inr rfl
    | flag value | bytes value | yield | ok | interrupt =>
      simp [Memory.Munmap.Choice.read, readAnswer] at failed <;> cases failed <;> exact .inr rfl

theorem munmap_read_not_unsupported (kernel : KernelData) (space : AddressSpace)
    (arguments : Memory.Munmap.Arguments) (answers : List Answer) :
    (Memory.Munmap.Choice.read space arguments).run { kernel, answers := answers, cpu } ≠ .error .unsupported :=
  fun failed => by
    rcases munmap_read_rejects kernel space arguments answers failed with stop | stop <;>
      cases stop

theorem munmap_read_not_gap (kernel : KernelData) (space : AddressSpace)
    (arguments : Memory.Munmap.Arguments) (answers : List Answer) (reason : String) :
    (Memory.Munmap.Choice.read space arguments).run { kernel, answers := answers, cpu } ≠ .error (.gap reason) :=
  fun failed => by
    rcases munmap_read_rejects kernel space arguments answers failed with stop | stop <;>
      cases stop

theorem munmap_read_not_environment (kernel : KernelData) (space : AddressSpace)
    (arguments : Memory.Munmap.Arguments) (answers : List Answer) (reason : String) :
    (Memory.Munmap.Choice.read space arguments).run { kernel, answers := answers, cpu } ≠ .error (.environment reason) :=
  fun failed => by
    rcases munmap_read_rejects kernel space arguments answers failed with stop | stop <;>
      cases stop

theorem munmap_read_not_invariant (kernel : KernelData) (space : AddressSpace)
    (arguments : Memory.Munmap.Arguments) (answers : List Answer) (what : String) :
    (Memory.Munmap.Choice.read space arguments).run { kernel, answers := answers, cpu } ≠ .error (.invariant what) :=
  fun failed => by
    rcases munmap_read_rejects kernel space arguments answers failed with stop | stop <;>
      cases stop

theorem mmap_run_not_unsupported (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (answers : List Answer) (supported : Memory.Mmap.supported arguments = true)
    (apic : (arguments.replaces && kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false) :
    run kernel answers (Memory.Mmap.execute arguments) cpu ≠ .error .unsupported := by
  have anonymous := mmap_supported_anonymous arguments supported
  cases taskFound : kernel.currentTask? with
  | none => simp [run_eq, Memory.Mmap.execute, getCurrentTask, getAddressSpace, taskFound,
      supported, anonymous] <;> intro impossible <;> cases impossible
  | some task =>
    replace apic : (arguments.replaces && kernel.driverProtects task.space
        arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    have apicSafe := and_eq_false_not_both apic
    cases spaceFound : kernel.currentSpace? with
    | none => simp [run_eq, Memory.Mmap.execute, getCurrentTask, getAddressSpace, taskFound,
        supported, anonymous, apicSafe, spaceFound] <;> intro impossible <;>
        cases impossible
    | some space =>
      have resolved : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel) := by
        simp [LinuxUserProofs.Memory.space, spaceFound]
      cases decoded : (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments)).run { kernel, answers := answers, cpu } with
      | error error =>
        cases error with
        | unsupported => exact False.elim (mmap_read_not_unsupported kernel arguments answers decoded)
        | gap reason =>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Mmap.execute,
            supported, anonymous, apicSafe, decoded] <;>
            intro impossible <;> cases impossible
        | environment reason =>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Mmap.execute,
            supported, anonymous, apicSafe, decoded] <;>
            intro impossible <;> cases impossible
        | invariant what =>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Mmap.execute,
            supported, anonymous, apicSafe, decoded] <;>
            intro impossible <;> cases impossible
        | input error =>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Mmap.execute,
            supported, anonymous, apicSafe, decoded] <;>
            intro impossible <;> cases impossible
      | ok pair =>
        obtain ⟨choice, next⟩ := pair
        obtain ⟨nextKernel, rest⟩ := next
        cases rest <;>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Mmap.execute,
            supported, anonymous, apicSafe, decoded,
            applyEffect] <;>
          intro impossible <;> cases impossible
theorem mmap_run_not_gap (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (answers : List Answer) (supported : Memory.Mmap.supported arguments = true)
    (apic : (arguments.replaces && kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false)
    (reason : String) :
    run kernel answers (Memory.Mmap.execute arguments) cpu ≠ .error (.gap reason) := by
  have anonymous := mmap_supported_anonymous arguments supported
  cases taskFound : kernel.currentTask? with
  | none => simp [run_eq, Memory.Mmap.execute, getCurrentTask, getAddressSpace, taskFound,
      supported, anonymous] <;> intro impossible <;> cases impossible
  | some task =>
    replace apic : (arguments.replaces && kernel.driverProtects task.space
        arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    have apicSafe := and_eq_false_not_both apic
    cases spaceFound : kernel.currentSpace? with
    | none => simp [run_eq, Memory.Mmap.execute, getCurrentTask, getAddressSpace, taskFound,
        supported, anonymous, apicSafe, spaceFound] <;> intro impossible <;>
        cases impossible
    | some space =>
      have resolved : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel) := by
        simp [LinuxUserProofs.Memory.space, spaceFound]
      cases decoded : (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments)).run { kernel, answers := answers, cpu } with
      | error error =>
        cases error with
        | unsupported =>
          exact False.elim (mmap_read_not_unsupported kernel arguments answers decoded)
        | gap reason => exact False.elim (mmap_read_not_gap kernel arguments answers reason decoded)
        | environment reason =>
          exact False.elim (mmap_read_not_environment kernel arguments answers reason decoded)
        | invariant what =>
          exact False.elim (mmap_read_not_invariant kernel arguments answers what decoded)
        | input error =>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Mmap.execute,
            supported, anonymous, apicSafe, decoded] <;>
            intro impossible <;> cases impossible
      | ok pair =>
        obtain ⟨choice, next⟩ := pair
        obtain ⟨nextKernel, rest⟩ := next
        cases rest <;>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Mmap.execute,
            supported, anonymous, apicSafe, decoded,
            applyEffect] <;>
          intro impossible <;> cases impossible

/-- Unlike its siblings, this needs the caller's address space to resolve: a missing task or
space is itself an invariant violation. -/
theorem mmap_run_not_invariant (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (answers : List Answer) (supported : Memory.Mmap.supported arguments = true)
    (apic : (arguments.replaces && kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false)
    (resolved : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel))
    (what : String) :
    run kernel answers (Memory.Mmap.execute arguments) cpu ≠ .error (.invariant what) := by
  have anonymous := mmap_supported_anonymous arguments supported
  cases taskFound : kernel.currentTask? with
  | none => simp [KernelData.currentSpace?, taskFound] at resolved
  | some task =>
    replace apic : (arguments.replaces && kernel.driverProtects task.space
        arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    have apicSafe := and_eq_false_not_both apic
    cases spaceFound : kernel.currentSpace? with
    | none => simp [spaceFound] at resolved
    | some space =>
      cases decoded : (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments)).run { kernel, answers := answers, cpu } with
      | error error =>
        cases error with
        | unsupported =>
          exact False.elim (mmap_read_not_unsupported kernel arguments answers decoded)
        | gap reason => exact False.elim (mmap_read_not_gap kernel arguments answers reason decoded)
        | environment reason =>
          exact False.elim (mmap_read_not_environment kernel arguments answers reason decoded)
        | invariant what =>
          exact False.elim (mmap_read_not_invariant kernel arguments answers what decoded)
        | input error =>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Mmap.execute,
            supported, anonymous, apicSafe, decoded] <;>
            intro impossible <;> cases impossible
      | ok pair =>
        obtain ⟨choice, next⟩ := pair
        obtain ⟨nextKernel, rest⟩ := next
        cases rest <;>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Mmap.execute,
            supported, anonymous, apicSafe, decoded,
            applyEffect] <;>
          intro impossible <;> cases impossible

theorem mmap_run_not_environment (kernel : KernelData) (arguments : Memory.Mmap.Arguments)
    (answers : List Answer) (supported : Memory.Mmap.supported arguments = true)
    (apic : (arguments.replaces && kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false)
    (reason : String) :
    run kernel answers (Memory.Mmap.execute arguments) cpu ≠ .error (.environment reason) := by
  have anonymous := mmap_supported_anonymous arguments supported
  cases taskFound : kernel.currentTask? with
  | none => simp [run_eq, Memory.Mmap.execute, getCurrentTask, getAddressSpace, taskFound,
      supported, anonymous] <;> intro impossible <;> cases impossible
  | some task =>
    replace apic : (arguments.replaces && kernel.driverProtects task.space
        arguments.addressHint.toNat (Memory.Range.byteLength arguments.length)) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    have apicSafe := and_eq_false_not_both apic
    cases spaceFound : kernel.currentSpace? with
    | none => simp [run_eq, Memory.Mmap.execute, getCurrentTask, getAddressSpace, taskFound,
        supported, anonymous, apicSafe, spaceFound] <;> intro impossible <;>
        cases impossible
    | some space =>
      have resolved : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel) := by
        simp [LinuxUserProofs.Memory.space, spaceFound]
      cases decoded : (Memory.Mmap.Choice.read (LinuxUserProofs.Memory.space kernel) kernel.placementFloor arguments
        (Memory.Mmap.Form.ofAnonymous arguments)).run { kernel, answers := answers, cpu } with
      | error error =>
        cases error with
        | unsupported =>
          exact False.elim (mmap_read_not_unsupported kernel arguments answers decoded)
        | gap reason => exact False.elim (mmap_read_not_gap kernel arguments answers reason decoded)
        | environment reason =>
          exact False.elim (mmap_read_not_environment kernel arguments answers reason decoded)
        | invariant what =>
          exact False.elim (mmap_read_not_invariant kernel arguments answers what decoded)
        | input error =>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Mmap.execute,
            supported, anonymous, apicSafe, decoded] <;>
            intro impossible <;> cases impossible
      | ok pair =>
        obtain ⟨choice, next⟩ := pair
        obtain ⟨nextKernel, rest⟩ := next
        cases rest <;>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Mmap.execute,
            supported, anonymous, apicSafe, decoded,
            applyEffect] <;>
          intro impossible <;> cases impossible

theorem munmap_run_not_unsupported (kernel : KernelData) (arguments : Memory.Munmap.Arguments)
    (answers : List Answer)
    (apic : kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.address.toNat (Memory.Range.byteLength arguments.length) = false)
    (untagged : Memory.Munmap.validOnlyUntagged arguments = false) :
    run kernel answers (Memory.Munmap.execute arguments) cpu ≠ .error .unsupported := by
  intro failure
  cases taskFound : kernel.currentTask? with
  | none =>
    simp [run_eq, Memory.Munmap.execute, untagged, getCurrentTask, getAddressSpace, taskFound] at failure
    cases failure
  | some task =>
    have apicTask : kernel.driverProtects task.space arguments.address.toNat
        (Memory.Range.byteLength arguments.length) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    cases spaceFound : kernel.currentSpace? with
    | none =>
      simp [run_eq, Memory.Munmap.execute, untagged, getCurrentTask, getAddressSpace, taskFound,
        spaceFound] at failure
      cases failure
    | some space =>
      have present : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel) := by
        simp [LinuxUserProofs.Memory.space, spaceFound]
      cases decoded : (Memory.Munmap.Choice.read (LinuxUserProofs.Memory.space kernel) arguments).run { kernel, answers := answers, cpu } with
      | error error =>
        simp [getCurrentTask, getAddressSpace, taskFound, present, run_eq, Memory.Munmap.execute, untagged,
          apicTask, decoded] at failure
        cases failure
        exact munmap_read_not_unsupported kernel _ _ answers decoded
      | ok pair =>
        obtain ⟨choice, next⟩ := pair
        obtain ⟨nextKernel, rest⟩ := next
        cases rest <;>
          simp [getCurrentTask, getAddressSpace, taskFound, present, run_eq, Memory.Munmap.execute, untagged,
            apicTask, decoded, applyEffect] at failure <;>
          cases failure
theorem munmap_run_not_gap (kernel : KernelData) (arguments : Memory.Munmap.Arguments)
    (answers : List Answer)
    (apic : kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.address.toNat (Memory.Range.byteLength arguments.length) = false)
    (untagged : Memory.Munmap.validOnlyUntagged arguments = false)
    (reason : String) :
    run kernel answers (Memory.Munmap.execute arguments) cpu ≠ .error (.gap reason) := by
  cases taskFound : kernel.currentTask? with
  | none => simp [run_eq, Memory.Munmap.execute, untagged, getCurrentTask, getAddressSpace, taskFound] <;>
      (intro impossible; cases impossible)
  | some task =>
    replace apic : kernel.driverProtects task.space arguments.address.toNat
        (Memory.Range.byteLength arguments.length) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    cases spaceFound : kernel.currentSpace? with
    | none => simp [run_eq, Memory.Munmap.execute, untagged, getCurrentTask, getAddressSpace, taskFound,
        spaceFound] <;> intro impossible <;> cases impossible
    | some space =>
      have resolved : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel) := by
        simp [LinuxUserProofs.Memory.space, spaceFound]
      cases decoded : (Memory.Munmap.Choice.read (LinuxUserProofs.Memory.space kernel) arguments).run { kernel, answers := answers, cpu } with
      | error error =>
        cases error with
        | unsupported => exact False.elim (munmap_read_not_unsupported kernel _ _ answers decoded)
        | gap reason => exact False.elim (munmap_read_not_gap kernel _ _ answers reason decoded)
        | environment reason =>
          exact False.elim (munmap_read_not_environment kernel _ _ answers reason decoded)
        | invariant what =>
          exact False.elim (munmap_read_not_invariant kernel _ _ answers what decoded)
        | input error =>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Munmap.execute, untagged,
            apic, decoded] <;>
            intro impossible <;> cases impossible
      | ok pair =>
        obtain ⟨choice, next⟩ := pair
        obtain ⟨nextKernel, rest⟩ := next
        cases rest <;>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Munmap.execute, untagged,
            apic, decoded, applyEffect] <;>
          intro impossible <;> cases impossible

/-- Unlike its siblings, this needs the caller's address space to resolve: a missing task or
space is itself an invariant violation. -/
theorem munmap_run_not_invariant (kernel : KernelData) (arguments : Memory.Munmap.Arguments)
    (answers : List Answer)
    (apic : kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.address.toNat (Memory.Range.byteLength arguments.length) = false)
    (untagged : Memory.Munmap.validOnlyUntagged arguments = false)
    (resolved : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel))
    (what : String) :
    run kernel answers (Memory.Munmap.execute arguments) cpu ≠ .error (.invariant what) := by
  cases taskFound : kernel.currentTask? with
  | none => simp [KernelData.currentSpace?, taskFound] at resolved
  | some task =>
    replace apic : kernel.driverProtects task.space arguments.address.toNat
        (Memory.Range.byteLength arguments.length) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    cases spaceFound : kernel.currentSpace? with
    | none => simp [spaceFound] at resolved
    | some space =>
      cases decoded : (Memory.Munmap.Choice.read (LinuxUserProofs.Memory.space kernel) arguments).run { kernel, answers := answers, cpu } with
      | error error =>
        cases error with
        | unsupported => exact False.elim (munmap_read_not_unsupported kernel _ _ answers decoded)
        | gap reason => exact False.elim (munmap_read_not_gap kernel _ _ answers reason decoded)
        | environment reason =>
          exact False.elim (munmap_read_not_environment kernel _ _ answers reason decoded)
        | invariant what =>
          exact False.elim (munmap_read_not_invariant kernel _ _ answers what decoded)
        | input error =>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Munmap.execute, untagged,
            apic, decoded] <;>
            intro impossible <;> cases impossible
      | ok pair =>
        obtain ⟨choice, next⟩ := pair
        obtain ⟨nextKernel, rest⟩ := next
        cases rest <;>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Munmap.execute, untagged,
            apic, decoded, applyEffect] <;>
          intro impossible <;> cases impossible

theorem munmap_run_not_environment (kernel : KernelData) (arguments : Memory.Munmap.Arguments)
    (answers : List Answer)
    (apic : kernel.kvm.apicOverlaps (LinuxUserProofs.Memory.spaceId kernel)
      arguments.address.toNat (Memory.Range.byteLength arguments.length) = false)
    (untagged : Memory.Munmap.validOnlyUntagged arguments = false)
    (reason : String) :
    run kernel answers (Memory.Munmap.execute arguments) cpu ≠ .error (.environment reason) := by
  cases taskFound : kernel.currentTask? with
  | none => simp [run_eq, Memory.Munmap.execute, untagged, getCurrentTask, getAddressSpace, taskFound] <;>
      (intro impossible; cases impossible)
  | some task =>
    replace apic : kernel.driverProtects task.space arguments.address.toNat
        (Memory.Range.byteLength arguments.length) = false := by
      simpa only [KernelData.driverProtects, LinuxUserProofs.Memory.spaceId, taskFound,
        Option.map_some, Option.getD_some] using apic
    cases spaceFound : kernel.currentSpace? with
    | none => simp [run_eq, Memory.Munmap.execute, untagged, getCurrentTask, getAddressSpace, taskFound,
        spaceFound] <;> intro impossible <;> cases impossible
    | some space =>
      have resolved : kernel.currentSpace? = some (LinuxUserProofs.Memory.space kernel) := by
        simp [LinuxUserProofs.Memory.space, spaceFound]
      cases decoded : (Memory.Munmap.Choice.read (LinuxUserProofs.Memory.space kernel) arguments).run { kernel, answers := answers, cpu } with
      | error error =>
        cases error with
        | unsupported => exact False.elim (munmap_read_not_unsupported kernel _ _ answers decoded)
        | gap reason => exact False.elim (munmap_read_not_gap kernel _ _ answers reason decoded)
        | environment reason =>
          exact False.elim (munmap_read_not_environment kernel _ _ answers reason decoded)
        | invariant what =>
          exact False.elim (munmap_read_not_invariant kernel _ _ answers what decoded)
        | input error =>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Munmap.execute, untagged,
            apic, decoded] <;>
            intro impossible <;> cases impossible
      | ok pair =>
        obtain ⟨choice, next⟩ := pair
        obtain ⟨nextKernel, rest⟩ := next
        cases rest <;>
          simp [getCurrentTask, getAddressSpace, taskFound, resolved, run_eq, Memory.Munmap.execute, untagged,
            apic, decoded, applyEffect] <;>
          intro impossible <;> cases impossible


end ProvableZdr.Gate.LinuxLemmas.SyscallStops
