import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel
import ProvableZdr.Gate.Contracts.Receive.LoadEmission
import ProvableZdr.Gate.Proof.Files.CreateDispatch
import ProvableZdr.Gate.Proof.Files.OpenTables

/-! # `CreateReplyKernel`: kernel transport for LOAD's creating open reply

Closes the `CreateReplyKernel` obligation of `load_emission` (`LoadControlSite`): at a completed PID-1
creating open (`open("/m", 0x800c1, 0o444)` issued at `0x4003c6`), the reply:
1. emits no events (`es = []`, hence no vsock output and no exit events),
2. leaves `nsmRequests`, `spaces`, `backing`, `processes`, `sockets`, and `tasks` (except PID 1's
   phase `.syscall → .user`) unchanged,
3. reads `"/m\0"` from the measured ELF `.rodata` at `0x4070ef`,
4. carries `MachineCuts` (`CutArrival`) and `Refinement` (`wire`, `attempts`, `machine`, `kill`,
   `lifetime`) to the post-reply state at `u.RIP = 0x4003c8`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open X86 X86Proofs X86.UserProcess CallSetup

/-- A syscall monad program that never appends to `context.events`. -/
private def KeepsEvents {α : Type} (m : SysM α) : Prop :=
  ∀ {ctx v next}, m.run ctx = .ok (v, next) → next.events = ctx.events

private theorem KeepsEvents.pure {α} (x : α) : KeepsEvents (Pure.pure x) := by
  intro ctx v next h; cases h; rfl

private theorem KeepsEvents.get : KeepsEvents (MonadStateOf.get : SysM Context) := by
  intro ctx v next h; cases h; rfl

private theorem KeepsEvents.bind {α β} {m : SysM α} {f : α → SysM β}
    (hm : KeepsEvents m) (hf : ∀ v, KeepsEvents (f v)) : KeepsEvents (m >>= f) := by
  intro ctx v next h
  obtain ⟨a, mid, h1, h2⟩ := Files.sysm_bind_ok h
  exact (hf a h2).trans (hm h1)

private theorem KeepsEvents.throw {α} (stop : Stop) : KeepsEvents (throw stop : SysM α) := by
  intro ctx v next h; cases h

private theorem KeepsEvents.answer : KeepsEvents readAnswer := by
  rintro ⟨k, answers, events, pages, cpu⟩ v next h
  cases answers <;> cases h; rfl

private theorem KeepsEvents.branch {α} {c : Prop} [Decidable c] {l r : SysM α}
    (hl : KeepsEvents l) (hr : KeepsEvents r) : KeepsEvents (if c then l else r) := by
  split <;> assumption

private theorem KeepsEvents.dependent {α} {c : Prop} [Decidable c] {l : c → SysM α} {r : ¬ c → SysM α}
    (hl : ∀ h, KeepsEvents (l h)) (hr : ∀ h, KeepsEvents (r h)) : KeepsEvents (dite c l r) := by
  split <;> first | apply hl | apply hr

local macro "events_step" : tactic => `(tactic|
  (try dsimp only) <;> first
  | exact KeepsEvents.answer
  | exact KeepsEvents.get
  | apply KeepsEvents.pure
  | apply KeepsEvents.throw
  | apply KeepsEvents.branch
  | refine KeepsEvents.dependent (fun _ => ?_) (fun _ => ?_)
  | refine KeepsEvents.bind ?_ (fun _ => ?_)
  | (split))

private theorem tag_keeps_events : KeepsEvents Open.FailurePacketTag.read := by
  unfold Open.FailurePacketTag.read
  repeat' events_step

local macro "decodeTruncation" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeTruncationFailure))
local macro "decodeLookup" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup))

private theorem trunc_keeps_events (k rs req reservation path prepared id md lookup err st) :
    KeepsEvents (decodeTruncation k rs req reservation path prepared id md lookup err st) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeTruncationFailure))))
  repeat' events_step

set_option maxHeartbeats 2400000 in
private theorem lookup_keeps_events (k rs req reservation path prepared failure) :
    KeepsEvents (decodeLookup k rs req reservation path prepared failure) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup))))
  repeat' first | apply trunc_keeps_events | events_step

set_option maxHeartbeats 2400000 in
private theorem open_choice_keeps_events (k rs req) : KeepsEvents (Open.Choice.read k rs req) := by
  unfold Open.Choice.read
  repeat' first | apply lookup_keeps_events | exact tag_keeps_events | events_step

private theorem apply_effect_keeps_events (eff : Syscalls.Effect) :
    KeepsEvents (applyEffect eff) := by
  intro ctx v next h
  unfold applyEffect setKernel at h
  simp only [StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind] at h
  cases h; rfl

private theorem create_choice_nsm_current (k : KernelData) (rs : Open.Resources)
    (choice : Open.Choice k rs Files.createRequest) :
    let after := (Open.effect k rs Files.createRequest choice).kernel
    after.drivers.nsmRequests = k.drivers.nsmRequests ∧ after.current = k.current := by
  have notExisting : ∀ {path file md},
      Open.lookup k rs Files.createRequest path = .existing file md → False := by
    intro path file md found
    unfold Open.lookup at found
    simp only [show Files.createRequest.pathOnly = false by decide +kernel,
      show Files.createRequest.creates = true by decide +kernel,
      show Files.createRequest.exclusive = true by decide +kernel, Bool.false_eq_true,
      Bool.and_self, ↓reduceIte] at found
    repeat first | contradiction | split at found
  cases choice with
  | openedExisting _ _ _ _ _ target => exact (notExisting target).elim
  | created => exact ⟨rfl, rfl⟩
  | failed _ why =>
    cases why <;> first | exact ⟨rfl, rfl⟩ | exact (notExisting ‹_›).elim

private theorem fact_no_growth {α : Type} (fact : MissingFact) :
    Files.NoGrowth (throw fact.stop : SysM α) := by
  intro ctx sid start count rest h
  cases fact <;> cases h

private theorem resources_no_growth : Files.NoGrowth Open.Resources.read := by
  unfold Open.Resources.read getCurrentTask getProcess getAddressSpace getFileTable getFsContext
    Recorded.require liftRequire
  repeat' first
    | apply fact_no_growth
    | exact Files.NoGrowth.get
    | apply Files.NoGrowth.pure
    | apply Files.NoGrowth.invariant
    | apply Files.NoGrowth.gap
    | (intro ctx sid start count rest h; cases h)
    | refine Files.NoGrowth.bind ?_ (fun _ => ?_)
    | (split)

private theorem create_request_no_growth {h s} (layout : Control.ImageLayout h s) {t sp}
    (active : s.external.currentTask? = some t) (space : t.space = ⟨0⟩)
    (vm : s.external.space? ⟨0⟩ = some sp) {ctx : Context} (kEq : ctx.kernel = s.external)
    (sid start count rem) :
    Files.createRequest.execute.run ctx ≠ .error (.input (.grewStack sid start count rem)) := by
  intro grow
  simp only [Open.Request.execute, StateT.run_bind, StateT.run_get, pure_bind] at grow
  cases hRes : Open.Resources.read.run ctx with
  | error stop =>
    rw [hRes] at grow; cases grow
    exact resources_no_growth _ _ _ _ _ hRes
  | ok pairRes =>
    obtain ⟨rs', midRes⟩ := pairRes
    have resEq := (Files.open_resources_of_ok hRes).1
    subst midRes
    rw [hRes] at grow
    dsimp only [bind, Except.bind] at grow
    have flagsOk : (Files.createRequest.flagsValid && !Files.createRequest.hasUnmodeledFlags) = true := by
      decide
    simp only [flagsOk, ↓reduceIte] at grow
    have pathOk := Files.check_create_path layout kEq active space vm
    change (checkUserString Files.createRequest.pathAddress pathMax).run ctx = .ok ((), ctx) at pathOk
    simp only [StateT.run, StateT.bind] at grow
    change checkUserString Files.createRequest.pathAddress pathMax ctx = .ok ((), ctx) at pathOk
    rw [pathOk] at grow
    dsimp only [bind, Except.bind] at grow
    cases hCh : (Open.Choice.read ctx.kernel rs' Files.createRequest).run ctx with
    | error stop =>
      change Open.Choice.read ctx.kernel rs' Files.createRequest ctx = .error stop at hCh
      rw [hCh] at grow; cases grow
      exact Files.open_choice_no_growth _ _ _ _ _ _ _ _ hCh
    | ok nextCh =>
      change Open.Choice.read ctx.kernel rs' Files.createRequest ctx = .ok nextCh at hCh
      rw [hCh] at grow; cases nextCh; contradiction

/-- Complete kernel-field summary of dispatching `open("/m", 0x800c1, 0o444)` (nr = 2). -/
theorem create_open_dispatch_facts {h s} (layout : Control.ImageLayout h s) {t sp}
    (noKvm : VM.NoKvm s.external) (active : s.external.currentTask? = some t)
    (space : t.space = ⟨0⟩) (vm : s.external.space? ⟨0⟩ = some sp)
    {raw : RawArguments} (ptr : raw.arg1 = 0x4070ef) (flags : raw.arg2 = 0x800c1)
    (mode : raw.arg3 = 0o444) {answers cpu result}
    (done : Syscalls.execute s.external 2 raw answers cpu = .ok result) :
    ∃ v, result.outcome = .returns v ∧ result.events = [] ∧
      result.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
      result.kernel.current = s.external.current ∧
      result.kernel.tasks = s.external.tasks ∧
      result.kernel.processes = s.external.processes ∧
      result.kernel.sockets = s.external.sockets ∧
      result.kernel.spaces = s.external.spaces ∧
      result.kernel.backing = s.external.backing ∧
      ∀ p ∈ result.kernel.fileSystem.pages, p ∈ s.external.fileSystem.pages := by
  obtain ⟨rs, choice, _, _, _, _, _, kernEq, outEq⟩ :=
    Files.create_dispatch_tables layout noKvm active space vm ptr flags mode done
  obtain ⟨tasksEq, socketsEq, _, procsEq, _⟩ := Files.open_dispatch_process_tables done
  obtain ⟨backEq, _⟩ := Files.create_choice_files s.external rs choice
  obtain ⟨spacesEq, pagesSub⟩ := Files.create_choice_pages s.external rs choice
  obtain ⟨nsmEq, curEq⟩ := create_choice_nsm_current s.external rs choice
  -- Extract `result.events = []` directly from `Syscalls.execute`.
  have evEq : result.events = [] := by
    have which : catalog.lookup 2 = some (Handler.returning fun raw =>
        growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
    unfold Syscalls.execute at done
    rw [which] at done
    unfold runOutcome at done
    dsimp only [bind, Except.bind] at done
    split at done <;> try contradiction
    rename_i returned eq
    obtain ⟨out, ctx⟩ := returned
    split at done <;> try contradiction
    cases done
    unfold withDriverReleaseOnReturn Handler.returning at eq
    obtain ⟨middle, mid, bodyRan, rest⟩ := Files.sysm_bind_ok eq
    rw [StateT.run_map] at bodyRan
    cases handler : (growingStacks (Open.execute (Open.Arguments.decode raw))).run
        ⟨s.external, answers, [], none, cpu⟩ with
    | error stop => rw [handler] at bodyRan; contradiction
    | ok pair =>
      obtain ⟨v', last⟩ := pair
      rw [handler] at bodyRan
      cases bodyRan
      have req : (Open.Arguments.decode raw).toRequest = Files.createRequest := by
        simp only [Open.Arguments.decode, ptr, flags, mode]; rfl
      change (growingStacks (Open.Arguments.decode raw).toRequest.execute).run _ = _ at handler
      rw [req] at handler
      have noGrow := create_request_no_growth layout active space vm (ctx := ⟨s.external, answers, [], some [], cpu⟩) rfl
      have lastEv : last.events = [] := by
        unfold growingStacks at handler
        conv at handler => lhs; whnf
        split at handler
        · rename_i sid start count rem grow
          exact (noGrow sid start count rem grow).elim
        · rename_i v0 next0 body0
          cases handler
          simp only [Open.Request.execute, StateT.run_bind, StateT.run_get, pure_bind] at body0
          cases hRes : Open.Resources.read.run ⟨s.external, answers, [], some [], cpu⟩ with
          | error stop => rw [hRes] at body0; contradiction
          | ok pairRes =>
            obtain ⟨rs', midRes⟩ := pairRes
            have resEq := (Files.open_resources_of_ok hRes).1
            subst midRes
            rw [hRes] at body0
            dsimp only [bind, Except.bind] at body0
            have flagsOk : (Files.createRequest.flagsValid && !Files.createRequest.hasUnmodeledFlags) = true := by
              decide
            simp only [flagsOk, ↓reduceIte] at body0
            have pathOk := Files.check_create_path layout (ctx := ⟨s.external, answers, [], some [], cpu⟩)
              rfl active space vm
            change (checkUserString Files.createRequest.pathAddress pathMax).run _ = _ at pathOk
            simp only [StateT.run, StateT.bind] at body0
            change checkUserString Files.createRequest.pathAddress pathMax _ = .ok ((), _) at pathOk
            rw [pathOk] at body0
            dsimp only [bind, Except.bind] at body0
            cases hCh : (Open.Choice.read s.external rs' Files.createRequest).run
                ⟨s.external, answers, [], some [], cpu⟩ with
            | error stop =>
              change Open.Choice.read s.external rs' Files.createRequest _ = .error stop at hCh
              rw [hCh] at body0; contradiction
            | ok pairCh =>
              obtain ⟨ch', midCh⟩ := pairCh
              change Open.Choice.read s.external rs' Files.createRequest _ = .ok (ch', midCh) at hCh
              rw [hCh] at body0
              have hEff : (applyEffect (Open.effect s.external rs' Files.createRequest ch')).run midCh =
                  .ok (v', next0) := body0
              exact (apply_effect_keeps_events _ hEff).trans (open_choice_keeps_events _ _ _ hCh)
        · contradiction
      obtain ⟨task', pre', taskRan, releaseThen⟩ := Files.sysm_bind_ok rest
      unfold getCurrentTask at taskRan
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at taskRan
      cases hCur : last.kernel.currentTask? with
      | none =>
        simp only [hCur] at taskRan
        contradiction
      | some tk =>
        simp only [hCur, StateT.run_pure] at taskRan
        obtain ⟨hTk, hPre⟩ := Prod.mk.inj (Except.ok.inj taskRan)
        subst hPre
        rw [← hTk] at releaseThen
        obtain ⟨⟨⟩, post, actual, hFin⟩ := Files.sysm_bind_ok releaseThen
        cases hFin
        have lastNoKvm : VM.NoKvm last.kernel := by
          obtain ⟨after0, body0, same0⟩ := Files.body_at_first_attempt _ noGrow handler
          obtain ⟨rs0, ch0, _, eff0, _⟩ := Files.open_run_effect body0
          rw [← same0, eff0]
          exact Files.create_choice_no_kvm noKvm rs0 ch0
        have skipped := VM.releaseUnheld_run_of_allKvmReferenced tk.space last lastNoKvm.allKvmReferenced
        change Kvm.releaseUnheld tk.space last = .ok ((), ctx) at actual
        rw [skipped] at actual
        cases actual
        exact lastEv
  exact ⟨_, outEq, evEq, (congrArg (fun k : KernelData => k.drivers.nsmRequests) kernEq).trans nsmEq,
    (congrArg KernelData.current kernEq).trans curEq, tasksEq, procsEq, socketsEq,
    (congrArg KernelData.spaces kernEq).trans spacesEq,
    (congrArg KernelData.backing kernEq).trans backEq, fun p hp => pagesSub p (kernEq ▸ hp)⟩

/-- `memory s pid1 0x4070ef 3 = some ("/m".toUTF8.push 0)` from the measured ELF image. -/
theorem create_open_literal {h s d u es c} (layout : Control.ImageLayout h s)
    (task : (s.external.task? pid1).isSome) (call : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 2) (path : c.args.arg1 = 0x4070ef)
    (flags : c.args.arg2 = 0x800c1) :
    memory s pid1 0x4070ef 3 = some ("/m".toUTF8.push 0) := by
  obtain ⟨c', call', _, openCase | writeCase⟩ :=
    Files.create_model_writer layout task call pid nr path flags
  · obtain rfl := Option.some.inj (call.symm.trans call')
    have h := openCase.2.2
    rw [path] at h
    exact h
  · obtain rfl := Option.some.inj (call.symm.trans call')
    omega

end ProvableZdr.Gate.Proof.Receive
