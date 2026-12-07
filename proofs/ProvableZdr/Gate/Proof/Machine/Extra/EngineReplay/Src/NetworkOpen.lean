import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkOpenRun
import ProvableZdr.Gate.Proof.Machine.ChildOpen
import ProvableZdr.Gate.Proof.Machine.ProcessOpen

/-! N1, `open` (2): the engine opens read-only (`O_RDONLY`, flags `0x8000`). A network step
changes only the socket table (`NetworkWrite.networkSockets`), which neither the handler nor its
stack retries read (`execute_agree`, `growing_agree`): a reply the successor accepts leaves no
answer there, and the source runs it to the same return value with no answer left. The source's
kernel then keeps the caller and holds no unreferenced KVM object. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkOpen
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private abbrev rounds {α : Type} :=
  (privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.growingStacksFrom) (α := α)

private theorem rounds_succ {α : Type} (body : SysM α) (ctx : Context) (fuel : Nat)
    (k : KernelData) (answers : List Answer) :
    rounds body ctx (fuel + 1) k answers =
      match body.run {ctx with kernel := k,answers,failedGrowths := some []} with
      | .error (.input (.grewStack space start count remaining)) =>
        let id : AddressSpaceId := ⟨space⟩
        match k.mappingAt? id ((start + count) * BackingStore.pageSize) with
        | some stack => rounds body ctx fuel (StackGrowth.grow k id start count stack.permissions stack.kind)
            (answers.eraseIdx (answers.length - remaining - 1))
        | none => .error (.gap "a stack growth under a copy that the call's own effects moved")
      | .ok (value,after) => .ok (value,{after with failedGrowths := ctx.failedGrowths})
      | .error stop => .error stop := rfl

theorem grow_net (k : KernelData) (S : SocketTable) (sid : AddressSpaceId) (start count : Nat) (p kind) :
    StackGrowth.grow (withSockets k S) sid start count p kind =
      withSockets (StackGrowth.grow k sid start count p kind) S := by
  unfold StackGrowth.grow
  split <;> rfl

variable {S : SocketTable}

/-- The stack retries of a body that agrees with itself across the socket table agree too. -/
theorem growing_agree {α : Type} {body : SysM α} (agree : ∀ c, AgreeAt S c body body) (c : Context)
    {a : α} {c₁ : Context} (ran : (growingStacks body).run (lift S c) = .ok (a, c₁)) :
    ∃ c₂, (growingStacks body).run c = .ok (a, c₂) ∧ c₁.answers = c₂.answers := by
  have go : ∀ n (k : KernelData) (answers : List Answer) (a : α) (c₁ : Context),
      rounds body (lift S c) n (withSockets k S) answers = .ok (a, c₁) →
      ∃ c₂, rounds body c n k answers = .ok (a, c₂) ∧ c₁.answers = c₂.answers := by
    intro n
    induction n with
    | zero => intro k answers a c₁ ran; cases ran
    | succ n ih =>
      intro k answers a c₁ ran
      rw [rounds_succ] at ran
      rw [rounds_succ]
      obtain ⟨ok, grew⟩ := agree {c with kernel := k, answers, failedGrowths := some []}
      have same : ({lift S c with kernel := withSockets k S, answers, failedGrowths := some []} : Context) =
          lift S {c with kernel := k, answers, failedGrowths := some []} := rfl
      rw [same] at ran
      cases hj : body.run (lift S {c with kernel := k, answers, failedGrowths := some []}) with
      | ok p =>
        rw [hj] at ran
        obtain ⟨v, after⟩ := p
        cases ran
        obtain ⟨c₂, hs, ans⟩ := ok _ _ hj
        rw [hs]
        exact ⟨_, rfl, ans⟩
      | error e =>
        rw [hj] at ran
        split at ran
        · rename_i space start count remaining heq
          cases heq
          rw [grew _ ⟨space, start, count, remaining, rfl⟩ hj]
          dsimp only at ran ⊢
          have mapped : (withSockets k S).mappingAt? ⟨space⟩ ((start + count) * BackingStore.pageSize) =
              k.mappingAt? ⟨space⟩ ((start + count) * BackingStore.pageSize) := rfl
          rw [mapped] at ran
          cases hmap : k.mappingAt? ⟨space⟩ ((start + count) * BackingStore.pageSize) with
          | none => rw [hmap] at ran; cases ran
          | some stack =>
            rw [hmap] at ran
            dsimp only at ran ⊢
            rw [grow_net] at ran
            exact ih _ _ _ _ ran
        · rename_i heq; cases heq
        · cases ran
  unfold growingStacks at ran ⊢
  exact go _ _ _ _ _ ran

/-- `Files.dispatch_return`, with no answer left after the return-time driver release. -/
theorem dispatch_answers {k : KernelData} {nr raw answers cpu result body}
    (which : catalog.lookup nr = some (Handler.returning body))
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    ∃ v last space post, (body raw).run ⟨k, answers, [], none, cpu⟩ = .ok (v, last) ∧
      result.outcome = .returns v ∧ (Driver.releaseUnheld space).run last = .ok ((), post) ∧
      post.answers = [] := by
  unfold Syscalls.execute at done
  rw [which] at done
  unfold runOutcome at done
  dsimp only [bind, Except.bind] at done
  split at done <;> try contradiction
  rename_i returned eq
  obtain ⟨out, ctx⟩ := returned
  split at done <;> try contradiction
  rename_i empty
  cases done
  unfold withDriverReleaseOnReturn Handler.returning at eq
  obtain ⟨middle, mid, bodyRan, rest⟩ := Files.sysm_bind_ok eq
  rw [StateT.run_map] at bodyRan
  cases handler : (body raw).run ⟨k, answers, [], none, cpu⟩ with
  | error stop => rw [handler] at bodyRan; contradiction
  | ok pair =>
    obtain ⟨v, last⟩ := pair
    rw [handler] at bodyRan
    cases bodyRan
    obtain ⟨task, pre, taskRan, releaseThen⟩ := Files.sysm_bind_ok rest
    unfold getCurrentTask at taskRan
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at taskRan
    split at taskRan <;> try contradiction
    cases taskRan
    obtain ⟨⟨⟩, post, actual, h⟩ := Files.sysm_bind_ok releaseThen
    cases h
    exact ⟨v, last, _, _, rfl, rfl, actual, by simpa using empty⟩

/-- An accepted `open` keeps the selected task and the task table. -/
theorem open_kernel_kept {raw : RawArguments} {ctx last : Context} {v : BitVec 64}
    (ran : (growingStacks (Open.execute (Open.Arguments.decode raw))).run ctx = .ok (v, last)) :
    last.kernel.current = ctx.kernel.current ∧ last.kernel.tasks = ctx.kernel.tasks := by
  refine Installs.retry_fields
    (P := fun g => g.current = ctx.kernel.current ∧ g.tasks = ctx.kernel.tasks)
    (Q := fun g => g.current = ctx.kernel.current ∧ g.tasks = ctx.kernel.tasks)
    (fun g id first count permissions kind held => ?_) (fun {c l w} held ran' => ?_) ⟨rfl, rfl⟩ ran
  · have grown := Quiet.grow g id first count permissions kind
    exact ⟨grown.current.trans held.1, grown.tasks.trans held.2⟩
  · obtain ⟨rs, choice, _, actual, _⟩ :=
      Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) ran'
    rw [actual]
    rcases Opens.effect_shape choice with quiet | ⟨between, fd, target, quiet, eq⟩
    · exact ⟨quiet.current.trans held.1, quiet.tasks.trans held.2⟩
    · rw [eq]
      exact ⟨quiet.current.trans held.1, quiet.tasks.trans held.2⟩

/-- `runOutcome` of a handler that returns with no answer left, no unreferenced KVM object and a
current task. -/
theorem runOutcome_returns {k : KernelData} {answers : List Answer} {body : SysM Outcome} {cpu : CpuInfo}
    {value : BitVec 64} {last : Context}
    (ran : body.run ⟨k, answers, [], none, cpu⟩ = .ok (.returns value, last)) (empty : last.answers = [])
    (referenced : last.kernel.allKvmReferenced = true) (present : last.kernel.currentTask?.isSome = true) :
    runOutcome k answers (withDriverReleaseOnReturn body) cpu =
      .ok {outcome := .returns value, kernel := last.kernel, events := last.events} := by
  have released := LinuxUserProofs.VM.withDriverReleaseOnReturn_run_returns body _ last value ran
    referenced present
  unfold runOutcome
  rw [released]
  dsimp only [bind, Except.bind]
  rw [empty]
  rfl

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkOpen

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM

theorem networkOpenProof : NetworkFilesAt fun e => (Engine.syscallNumber e.context).toNat = 2 := by
  intro h s w id event u log tid t entry inv src engine selected row phase quiet rule nr seek occupied step
    answers next events reply
  have site := networkSite src engine selected row phase quiet step
  have number : entry.context.get .rax &&& 0xffffffff = 2 :=
    (maskedSyscallNumber entry).trans (BitVec.eq_of_toNat_eq nr)
  have ro : (Open.Arguments.decode (Engine.syscallArguments entry.context)).toRequest.flags = 0x8000 := by
    have args := rule.args
    rw [nr] at args
    change ((Engine.syscallArguments entry.context).arg2 == Llama2c.openFlagsRO) = true at args
    have flags := beq_iff_eq.mp args
    change (Open.Request.build At.AT_FDCWD (Engine.syscallArguments entry.context).arg1
      (Engine.syscallArguments entry.context).arg2 (Engine.syscallArguments entry.context).arg3).flags = 0x8000
    rw [flags]
    rfl
  let pending : PendingEntry u tid t entry :=
    ⟨site.after.current, site.after.found, site.after.phase, site.after.filters⟩
  obtain ⟨result, accepted, _⟩ := pending.accepted reply
  have ran := accepted
  rw [number] at ran
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨v, last, space, post, bodyU, out, sweep, empty⟩ := NetworkOpen.dispatch_answers which ran
  obtain ⟨S, hu⟩ : ∃ S, u.external = NetworkOpen.withSockets s.external S :=
    ⟨_, congrArg (·.external) (NetworkWrite.networkSockets src step)⟩
  rw [hu] at bodyU
  obtain ⟨_, facts⟩ := src.machine.procs
  have handlerU : Procs.HandlerState _ (NetworkOpen.withSockets s.external S) :=
    (Procs.HandlerState.of_machine src.machine facts).withIO (sockets := S)
  have referencedU := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessOpen
    ProvableZdr.Gate.Proof.Procs.OpenCall.Result.sweep) ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessOpen
    ProvableZdr.Gate.Proof.Procs.OpenCall.run_body) handlerU bodyU)
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [releaseUnheld_run_of_allKvmReferenced _ _ referencedU] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  obtain ⟨c₂, bodyS, sameAnswers⟩ := NetworkOpen.growing_agree (S := S)
    (fun c => NetworkOpen.execute_agree ro c) ⟨s.external, answers, [], none, Engine.cpuInfo P⟩ bodyU
  replace bodyS : (growingStacks (Open.execute (Open.Arguments.decode (Engine.syscallArguments entry.context)))).run
      ⟨s.external, answers, [], none, Engine.cpuInfo P⟩ = .ok (v, c₂) := bodyS
  have answersS : c₂.answers = [] := sameAnswers ▸ empty
  obtain ⟨cur, tasks⟩ := NetworkOpen.open_kernel_kept (raw := Engine.syscallArguments entry.context) bodyS
  have referenced := Procs.OpenCall.body_referenced (raw := Engine.syscallArguments entry.context)
    src.machine bodyS
  have rowS : c₂.kernel.task? tid = some t := by
    simp only [KernelData.task?, tasks]
    exact row
  have curS : c₂.kernel.current = some tid := cur.trans selected
  have present : c₂.kernel.currentTask?.isSome = true := by
    simp [KernelData.currentTask?, curS, rowS]
  have execS : Syscalls.execute s.external 2 (Engine.syscallArguments entry.context) answers (Engine.cpuInfo P) =
      .ok {outcome := .returns v, kernel := c₂.kernel, events := c₂.events} := by
    show runOutcome s.external answers (withDriverReleaseOnReturn (Outcome.returns <$>
      growingStacks (Open.execute (Open.Arguments.decode (Engine.syscallArguments entry.context)))))
      (Engine.cpuInfo P) = _
    refine NetworkOpen.runOutcome_returns ?_ answersS referenced present
    rw [StateT.run_map, bodyS]
    rfl
  have normal : Errno.restartCode? v = none := by
    rcases result with ⟨o, k, ev⟩
    cases out
    exact accepted_return_normal pending accepted reply
  exact ⟨_, _, engine_reply_returns _ _ _ _ _ _ _ _ _ site.before.current site.before.found site.before.phase
    site.before.filters (by rw [number]; exact execS) rfl normal curS rowS site.before.phase site.before.quiet
    site.before.refresh (Quiet.areasKept_of_source src.machine.childCalls.rseq _)⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
