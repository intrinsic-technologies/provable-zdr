import ProvableZdr.Gate.Proof.EngineProjection.ProtectStops

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory Extra.EngineReplay LinuxUserProofs.VM

/-- At a live solo cut, an error from the selected handler can only reject the
packet. Prefix safety supplies the empty seccomp chain and rules out all stops. -/
theorem soloInputError {loaded solo tid ports past answers err}
    (safe : Llama2c.PrefixSafe loaded tid ports) (history : AdmittedEdges loaded past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (call : KernelData.PendingSyscall solo.external tid) (pending : solo.external.pendingSyscall? tid = some call)
    (raw : Syscalls.execute solo.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers profileCpu = .error err) : ∃ e, err = .input e := by
  have cut := (extend_solo_prefix history live []).1
  simp only [List.append_nil,Ladder.trace] at cut
  have clean : NoHiddenCompletions solo := cut ▸ (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).completions
  obtain ⟨cur,row,_⟩ := pendingSyscall_lookup call
  have step : Engine.step P solo (.reply answers) =
      .ofStop (.syscall (Engine.syscallNumber call.entry.context).toNat) err := by
    simp only [Engine.step,cur,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
      Engine.replySyscall,Engine.seccompVerdict,(clean _ _ row).1]
    exact congrArg (fun result => match result with
      | .error stop => Step.Result.ofStop (.syscall (Engine.syscallNumber call.entry.context).toNat) stop
      | .ok r => Engine.completeSyscall P solo tid r) raw
  have no := no_stop_after_prefix safe history live (.reply answers)
  cases err with
  | input e => exact ⟨e,rfl⟩
  | invariant why => exact (no.2 why step).elim
  | unsupported | gap _ | environment _ => exact (no.1 _ step).elim

/-- No packet on an unsupported mprotect range reaches the parser. An APIC
overlap or noexec mapping can only replace that stop with another gap. -/
private theorem unsupportedProtect {k : KernelData} {t sp raw answers}
    (curr : k.currentTask? = some t) (vm : k.currentSpace? = some sp)
    (unsupported : Mprotect.supported sp (Mprotect.Arguments.decode raw) = false) :
    ∃ err, (∀ code, err ≠ .input code) ∧
      Syscalls.execute k Mprotect.number raw answers profileCpu = .error err := by
  let args := Mprotect.Arguments.decode raw
  let body := Outcome.returns <$> Mprotect.execute args
  have fail {err} (ran : body.run ⟨k,answers,[],none,profileCpu⟩ = .error err) :
      Syscalls.execute k Mprotect.number raw answers profileCpu = .error err :=
    runOutcome_release_error _ _ _ _ ran
  change Mprotect.supported sp args = false at unsupported
  cases apic : (Mprotect.validate args).isNone && args.length != 0 &&
      k.driverProtects t.space args.address.toNat (Range.byteLength args.length) with
  | true =>
    refine ⟨.gap "mprotect of a KVM APIC-access page",fun _ => nofun,fail ?_⟩
    simp only [body,Functor.map,StateT.map,StateT.run,Mprotect.execute,getCurrentTask,getAddressSpace,
      bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,Except.pure,Except.bind,curr,vm,apic,↓reduceIte]
    rfl
  | false =>
    cases nx : (Mprotect.validate args).isNone && args.length != 0 && args.permissions.execute &&
        Mprotect.reachesNoExecFile k sp args with
    | true =>
      refine ⟨.gap "mprotect PROT_EXEC of a file on a noexec mount",fun _ => nofun,fail ?_⟩
      simp only [body,Functor.map,StateT.map,StateT.run,Mprotect.execute,getCurrentTask,getAddressSpace,
        bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,Except.pure,Except.bind,curr,vm,apic,nx,Bool.false_eq_true,↓reduceIte]
      rfl
    | false =>
      refine ⟨.unsupported,fun _ => nofun,fail ?_⟩
      simp only [body,Functor.map,StateT.map,StateT.run,Mprotect.execute,getCurrentTask,getAddressSpace,
        bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,Except.pure,Except.bind,curr,vm,
        apic,nx,unsupported,Bool.not_false,Bool.false_eq_true,↓reduceIte]
      rfl

/-- Matching page kinds transfers mprotect support from the standalone child.
Its saved call would otherwise gap before reading even the empty packet. -/
theorem matchedProtectSupported {s run loaded solo past}
    (image : EngineAt s run.tid)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (call : KernelData.PendingSyscall s.external run.tid) (other : KernelData.PendingSyscall solo.external run.tid)
    (pending : solo.external.pendingSyscall? run.tid = some other) (entry : other.entry = call.entry)
    (number : Engine.syscallNumber call.entry.context = Mprotect.number) :
    Mprotect.supported (LinuxUserProofs.Memory.space s.external) (Mprotect.Arguments.decode (Engine.syscallArguments call.entry.context)) = true := by
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have mode := source.context call.task row (.inr (.inr ⟨_,phase⟩))
  obtain ⟨_,rel,_⟩ := ChildMode.syscall_rel (saved := call.entry) mode (by simp [row,phase])
  obtain ⟨a,b,rho,vmA,vmB,space⟩ := rel.ext.pages
  obtain rfl := Option.some.inj (vmA.symm.trans (pendingSpace image call))
  rw [space.mprotect_supported]
  cases sup : Mprotect.supported b (Mprotect.Arguments.decode (Engine.syscallArguments call.entry.context)) with
  | true => rfl
  | false =>
    obtain ⟨sel,found,_⟩ := pendingSyscall_lookup other
    have curr : solo.external.currentTask? = some other.task := by simp [KernelData.currentTask?,sel,found]
    obtain ⟨err,bad,raw⟩ := unsupportedProtect (answers := []) curr vmB sup
    rw [← number,← entry] at raw
    obtain ⟨e,eq⟩ := soloInputError safe hist live other pending raw
    exact (bad e eq).elim

end ProvableZdr.Gate.Proof.EngineProjectionCases
