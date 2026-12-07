import ProvableZdr.Gate.Contracts.Sink

/-!
# Top-level skeleton for `Spec.Gate.faithful`

A copy of `ProvableZdr/Gate/Proof/Faithful.lean` whose consumed contracts are the
fields of `FaithfulObligations`; `faithful_of_obligations` uses no `sorry`.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Every contract the release `faithful` proof consumes, typed exactly as the
suppliers' current lemmas (`type_of%`). -/
structure FaithfulObligations : Prop where
  productive : type_of% GateContract.qemuFirstInstruction
  monitor_valid : type_of% @GateContract.monitor_valid
  reply_prefix : type_of% @GateContract.reply_prefix
  complete_reply : type_of% @GateContract.complete_reply
  /-- Crypto call sites included: the reply's inputs are authenticated. -/
  authenticated_inputs : ∀ {model : Model} {b : BootInput} {tr : Trace} {i : Nat} {q : Attempt} {f : Frame}
    {bytes : ByteArray}, FromBoot model b tr → Emission model tr i q f bytes →
    ∃ a, Authenticated (received model tr) i a
  /-- Seal call site included: the emitted frame is the sealed reply. -/
  reply_seal_call : ∀ {model : Model} {b : BootInput} {tr : Trace} {i : Nat} {q : Attempt} {f : Frame}
    {bytes : ByteArray}, FromBoot model b tr → Emission model tr i q f bytes →
    ∀ {a : Inputs}, Authenticated (received model tr) i a →
      i < 2^64 ∧ ∃ ct, Hpke.gcmSeal a.keys.rep (nonce 0 i) repAAD (frameOf (replyEnding q) q.output) = some ct ∧
        f = ⟨0x82, Hpke.be 8 i ++ ct⟩
  parent_failure : type_of% @GateContract.parent_failure
  wait_and_marker : type_of% @GateContract.wait_and_marker
  pre_exec_failure : type_of% @GateContract.pre_exec_failure
  engine_collection : type_of% @GateContract.engine_collection
  natural_wait : type_of% @GateContract.natural_wait
  deadline_kill : type_of% @GateContract.deadline_kill
  launch_inputs : type_of% @GateContract.launch_inputs
  exec_launch : type_of% @GateContract.exec_launch
  output_drain : type_of% @Contracts.Sink.output_drain
  childProjection_solo : type_of% @Frame.childProjection_solo
  /-- The engine's prefix safety (the one premise allowed to stay a premise). -/
  prefixSafe : type_of% @Engine.prefixConfined
  /-- The machine invariant on every reached state, consumed by
  `exec_launch` and `pre_exec_failure` as `rmi`. -/
  machine : ∀ {h : List Edge} {s : KernelState}, Reached installed h s → MachineInv s


variable {model : Model} {b : BootInput} {tr : Trace} {i : Nat} {q : Attempt} {f : Frame}
  {bytes : ByteArray} {a : Inputs} {run : ChildRun} {st : UInt32}

private theorem empty_projection (h : childProjection tr q = some run) (early : run.jointStart = none) :
    run.steps = [] := by
  unfold childProjection at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨tid, _, source, _, sink, _, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
  · cases h
    contradiction

private theorem launchForProjection (o : FaithfulObligations) (h : FromBoot model b tr) (ceil : b.nrOpen = linuxNrOpen)
    (e : Emission model tr i q f bytes) (auth : Authenticated (received model tr) i a)
    (col : Collected tr q run st) : ∃ s, runqLaunch gateElf b a.req a.weights run s := by
  cases initial : run.jointStart with
  | some joint =>
    exact o.exec_launch h e auth col (by simp [initial]) o.machine
      (fun _ _ _ _ proj named => projectStart_pipeBytes proj named)
  | none =>
    have v := o.launch_inputs h e auth col
    obtain ⟨s, launched⟩ := Engine.launchOk b.limits b.minor _ _ _ run.tid
      v.complete (LinuxLemmas.bootOk_cpuUnlimited h.installed h.boot) v.body v.sys v.user v.child v.pidMax
      v.minor.1 v.minor.2
    refine ⟨s, v.header, ?_, ?_⟩
    · change Llama2c.LaunchFor _ _ _ (Llama2c.deployment _ _ _ _ b.nrOpen) _ _ _ _ _
      rw [ceil]
      exact launched
    · simpa only [initial] using empty_projection col.projection initial

private theorem emitted_exit {edges : List Edge} {tid : Tid} {status : ExitStatus}
    (h : status ∈ edges.flatMap (childExits tid)) : Event.exit tid.toProcessId status ∈ edges.flatMap Edge.events := by
  obtain ⟨e, mem, h⟩ := List.mem_flatMap.mp h
  obtain ⟨ev, hev, found⟩ := List.mem_filterMap.mp h
  refine List.mem_flatMap.mpr ⟨e, mem, ?_⟩
  cases ev <;> simp_all [childExits]

private theorem solo_signal {s : KernelState} {tid : Tid} {ds : List Decision} {sig : Nat} {core : Bool}
    (safe : Llama2c.PrefixSafe s tid soloPorts)
    (exit : Event.exit tid.toProcessId (.killed sig core) ∈ (Ladder.trace P s ds).events) :
    sig = Signal.SIGSEGV := by
  rcases (ProvableZdr.Gate.LinuxLemmas.prefix_events safe ds) with empty | ⟨_, _, traps⟩ | ⟨task, status, traps, _, outcome, onlyTraps, evs⟩
  · simp [empty] at exit
  · obtain ⟨_, impossible⟩ := traps _ exit
    contradiction
  · rw [evs] at exit
    rcases List.mem_append.mp exit with trap | last
    · obtain ⟨_, bad⟩ := onlyTraps _ trap
      contradiction
    · simp only [List.mem_singleton, Event.exit.injEq] at last
      rcases last with ⟨_, rfl⟩
      simpa [Llama2c.Outcome, Llama2c.faultSignals] using outcome

/-- Factors out the common fields of IsRunOf. The last field is supplied separately
for exits, natural signals, and SIGKILL delivery. -/
private theorem assemble_run {s final : KernelState} {ending : Ending}
    (col : Collected tr q run st) (decode : ending = observedEnding st none)
    (replay : Replay run.tid run.sink soloPorts.sink s run.steps final (ending == .signaled 9))
    (out : q.output = (if run.jointStart.isNone then .empty else octets (Llama2c.pipeBytes final soloPorts.sink)))
    (ended : match (generalizing := false) ending with
      | .signaled 9 => DeadlineKilled tr q run.tid
      | .exited code => run.jointStart.isSome = true ∧ .exited code.toNat ∈ run.steps.flatMap (childExits run.tid)
      | .signaled sig => sig = Signal.SIGSEGV ∧ run.jointStart.isSome = true ∧
        ∃ core, .killed sig core ∈ run.steps.flatMap (childExits run.tid)
      | .notStarted => False) : IsRunOf tr q run s ending q.output := by
  obtain ⟨k, hk⟩ := col.kill
  refine ⟨col.inputClosed, col.release, col.killSleep, col.drained, col.marker, st, k, final,
    col.waited, hk, decode, replay, rfl, out, ?_⟩
  exact ended

private theorem collected_ending (col : Collected tr q run st) :
    replyEnding q = observedEnding st none := by simp [replyEnding, col.waited, col.marker]

private theorem classifyReply (o : FaithfulObligations) (h : FromBoot model b tr) (e : Emission model tr i q f bytes) :
    Outcome tr q := by
  cases child : q.child with
  | none =>
    obtain ⟨release, failed, waited⟩ := o.parent_failure h e child
    exact .parent release failed child waited
  | some tid =>
    obtain ⟨st, waited, release, drained, eof | ⟨byte, marker⟩⟩ := o.wait_and_marker h e child
    · by_cases death : LoaderDeathFor tr q
      · have obs := death
        simp [LoaderDeathFor, loaderDeathObserved, child, waited, release, drained, eof,
          Bool.and_eq_true, beq_iff_eq] at obs
        obtain ⟨empty, segv⟩ := obs.1.1.1.1
        exact .loader st waited eof segv (ByteArray.size_eq_zero_iff.mp (beq_iff_eq.mp empty)) death
      · obtain ⟨run, col⟩ := o.engine_collection h e child waited eof death
        by_cases killed : st.toNat % 128 = Signal.SIGKILL
        · exact .deadline run st col killed (o.deadline_kill h e col killed)
        · obtain ⟨started, exit⟩ := o.natural_wait h e col death killed
          by_cases normal : st.toNat % 128 = 0
          · exact .exited run st col normal started (by simpa [normal] using exit)
          · exact .signal run st col normal killed started (by simpa [normal] using exit)
    · obtain ⟨neverExec, exited⟩ := o.pre_exec_failure h e child marker o.machine
      exact .setup tid byte st release child marker waited drained neverExec exited

private theorem faithfulReply (o : FaithfulObligations) (h : FromBoot model b tr) (ceil : b.nrOpen = linuxNrOpen)
    (e : Emission model tr i q f bytes) : FaithfulReply gateElf b tr (received model tr) i q f := by
  obtain ⟨a, auth⟩ := o.authenticated_inputs h e
  obtain ⟨bound, ct, call, wire⟩ := o.reply_seal_call h e auth
  let m := frameOf (replyEnding q) q.output
  have sealed : sealRep a.keys i m = some f := by
    simp [m, sealRep, bound, frameOf_size, call, wire, guard]
  refine ⟨m, a.kw, a.keys, a.rest, a.weights, a.reqs, a.req,
    auth.load, sealed, auth.weights, ?_, ?_⟩
  · have path := auth.request
    generalize a.reqs = fs at path ⊢
    generalize a.req = req at path ⊢
    generalize (0 : Nat) = next at path ⊢
    induction path <;>
      (change (if !_ || _ then none else match openReq _ _ _ with
        | none => _ | some b => if _ == i then some b else _) = some _)
    all_goals simp_all
  cases classifyReply o h e with
  | parent release failed child waited =>
    exact .inl ⟨by simp [m, replyEnding, waited]; rfl, release, .inl ⟨failed, child⟩⟩
  | setup tid byte st release child marker waited drained neverExec exited =>
    refine .inl ⟨?_, release, .inr ⟨tid, byte, child, marker, by simp [waited], drained, neverExec, exited⟩⟩
    have first : (octets [byte])[0]? = some byte := rfl
    simpa only [m, replyEnding, waited, marker, Option.bind_some, first] using frameOf_marker st byte q.output
  | loader st waited marker segv empty death =>
    exact .inr (.inl ⟨by simp [m, replyEnding, waited, marker, empty, observedEnding, segv, Signal.SIGSEGV], death⟩)
  | exited run st col zero started exit =>
    obtain ⟨s, launch⟩ := launchForProjection o h ceil e auth col
    have safe := o.prefixSafe _ _ _ _ _ _ _ _ launch.2.1
    obtain ⟨final, replay, stdout, _⟩ := o.childProjection_solo h e auth col started launch safe false
      (by simp [zero, Signal.SIGKILL])
    have decode := decode_exit st zero
    refine .inr (.inr ⟨_, q.output, run, s, col.projection, launch,
      assemble_run col decode.symm replay ((o.output_drain h e col).trans stdout) ⟨started, exit⟩, ?_⟩)
    simp only [m, collected_ending col, decode]
  | signal run st col nz natural started exit =>
    obtain ⟨s, launch⟩ := launchForProjection o h ceil e auth col
    have safe := o.prefixSafe _ _ _ _ _ _ _ _ launch.2.1
    obtain ⟨final, replay, stdout, full⟩ := o.childProjection_solo h e auth col started launch safe false natural
    obtain ⟨core, seen⟩ := exit
    obtain ⟨ds, events⟩ := full rfl
    have segv := solo_signal safe (ds := ds) (events ▸ emitted_exit seen)
    have decode := (decode_signal st nz).trans (congrArg Ending.signaled segv)
    refine .inr (.inr ⟨_, q.output, run, s, col.projection, launch,
      assemble_run col decode.symm replay ((o.output_drain h e col).trans stdout)
        ⟨rfl, started, core, segv ▸ seen⟩, ?_⟩)
    simp only [m, collected_ending col, decode]
  | deadline run st col killed deadline =>
    obtain ⟨s, launch⟩ := launchForProjection o h ceil e auth col
    have safe := o.prefixSafe _ _ _ _ _ _ _ _ launch.2.1
    obtain ⟨pre, cut⟩ := Option.isSome_iff_exists.mp deadline.2.2.2.2.1
    obtain ⟨final, replay, stdout⟩ : ∃ final, Replay run.tid run.sink soloPorts.sink s run.steps final true ∧
        jointOutput run = (if run.jointStart.isNone then .empty else octets (Llama2c.pipeBytes final soloPorts.sink)) := by
      cases init : run.jointStart with
      | some joint =>
        obtain ⟨final, replay, stdout, _⟩ := o.childProjection_solo h e auth col (by simp [init]) launch safe true
          ⟨pre, cut, deadlinePrefix_cut cut⟩
        exact ⟨final, replay, by simpa only [init] using stdout⟩
      | none =>
        rw [empty_projection col.projection init]
        exact ⟨s, ⟨[], rfl, .done [] [], rfl⟩, by simp [jointOutput, init]⟩
    have decode : observedEnding st none = .signaled 9 := by simp [observedEnding, killed, Signal.SIGKILL]
    refine .inr (.inr ⟨_, q.output, run, s, col.projection, launch,
      assemble_run col decode.symm replay ((o.output_drain h e col).trans stdout) deadline, ?_⟩)
    simp only [m, collected_ending col, decode]

theorem faithfulRun_of_obligations (o : FaithfulObligations) (h : FromBoot model b tr) (ceil : b.nrOpen = linuxNrOpen) :
    FaithfulRun model gateElf b tr := by
  refine ⟨o.monitor_valid h, ?_, ?_⟩
  · intro i q f bytes index emitted
    have e : Emission model tr i q f bytes := ⟨index, emitted⟩
    have emittedPrefix := o.reply_prefix h e
    exact ⟨emittedPrefix.1, emittedPrefix.2, faithfulReply o h ceil e⟩
  · intro f mem tag
    obtain ⟨i, q, e⟩ := o.complete_reply h mem tag
    exact ⟨i, q, e.index, e.emitted⟩

/-- Faithfulness of the released gate, using the shared boot proof, release step
preservation, crypto contracts, child replay and engine contracts. -/
theorem faithful_of_obligations (o : FaithfulObligations) : Spec.Gate.faithful := by
  refine ⟨installed, installed_eq, o.productive, ?_⟩
  intro b ok
  obtain ⟨s, boot⟩ := Option.isSome_iff_exists.mp ok.1
  exact ⟨s, boot, fun ds => faithfulRun_of_obligations o ⟨installed_eq, ok, s, ds, boot, rfl⟩ ok.2.2.1⟩

end ProvableZdr.Gate.Proof
