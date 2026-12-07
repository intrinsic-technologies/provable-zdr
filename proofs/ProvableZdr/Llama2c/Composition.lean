import ProvableZdr.Llama2c.MapWeights.WeightsField
import ProvableZdr.Llama2c.Main.Cleanup.TransformerFree
import ProvableZdr.Llama2c.Main.StartupLegs.LaunchResources
import ProvableZdr.Llama2c.Main.StartupLegs.Argv
import ProvableZdr.Llama2c.Main.StartupLegs.Crt
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Row
import ProvableZdr.Llama2c.Main.Exit.Finish
import ProvableZdr.Llama2c.CallLegs.Contract
import ProvableZdr.Llama2c.CallLegs.LinkedReentry
import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerLeg
import ProvableZdr.Llama2c.Main.BuildTransformer.CheckpointLeg
import ProvableZdr.Llama2c.Main.BuildTransformer.StateLeg
import ProvableZdr.Llama2c.RunState.Machine.RunState
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerMalloc
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ModeLeg
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerLeg
import ProvableZdr.Llama2c.Main.Cleanup.SamplerFree
import ProvableZdr.Llama2c.Main.Cleanup.MainReturn
import ProvableZdr.Llama2c.Main.Cleanup.ExitEnter
import ProvableZdr.Llama2c.Main.Cleanup.DestructorEnter
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerLeg
import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Pipe.Device
import ProvableZdr.Llama2c.Deploy.Admitted
import ProvableZdr.Spec.Gate.Trace

namespace ProvableZdr.Llama2c.Composition

open LinuxUser ProvableZdr.Spec ProvableZdr.Spec.Llama2c

open LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM X86Proofs.VM

theorem LaunchResources.start (h : LaunchResources) (l : Launch) :
    Concrete.carry l .elf l.initial ∧ CutCharge l l.initial := Concrete.start (h.facts l)

/-- The launch field supplies the
    physical initial facts used by every named handoff. -/
structure Parts where
  launch : LaunchResources := launchResources
  heapRoom : ∀ l, HeapRoom Concrete.accounts l
  shutdownWords : ∀ l, ShutdownWords l
  device : ∀ l, PipeDevice l := ProvableZdr.Llama2c.Pipe.device
  crt : ∀ l, Leg Concrete.carry l .elf .main := Startup.crt
  argv : ∀ l, Leg Concrete.carry l .main .parsed := Startup.argv
  transformerEnter : ∀ l, Leg Concrete.carry l .parsed .checkpoint := TransformerEnter.leg
  checkpointRead : ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l → Leg Concrete.carry l .checkpoint .weights
  weights : ∀ l, HeapRoom Concrete.accounts l → NativeCallAt Concrete.carry l .weights :=
    ProvableZdr.Llama2c.MapWeights.weightsField
  checkpointReturn : ∀ l, Leg Concrete.carry l .weightsBack .checkpointBack := CheckpointReturn.leg
  stateEnter : ∀ l, Leg Concrete.carry l .checkpointBack .state := StateEnter.leg
  runState : ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l → NativeCallAt Concrete.carry l .state :=
    ProvableZdr.Llama2c.RunState.Machine.runState
  tokenizerEnter : ∀ l, Leg Concrete.carry l .transformerBack .tokenizer := ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Legs.tokenizerEnter
  tokenizer : ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l → SatisfiesCallsAt Concrete.carry l .tokenizer
  samplerEnter : ∀ l, Leg Concrete.carry l .tokenizerBack .sampler := ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Legs.samplerEnter
  samplerMalloc : ∀ l, HeapRoom Concrete.accounts l → NativeCallAt Concrete.carry l .sampler := ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Legs.samplerMallocField
  mode : ∀ l, Leg Concrete.carry l .samplerBack .chat := ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Legs.mode
  chat : ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l → NativeCallAt Concrete.carry l .chat
  samplerFreeEnter : ∀ l, Leg Concrete.carry l .chatBack .freeSampler := ProvableZdr.Llama2c.Main.Cleanup.Cleanup.samplerFreeEnter
  samplerFree : ∀ l, NativeCallAt Concrete.carry l .freeSampler := ProvableZdr.Llama2c.Main.Cleanup.samplerFree
  tokenizerFreeEnter : ∀ l, Leg Concrete.carry l .samplerFreed .freeTokenizer := ProvableZdr.Llama2c.Main.Cleanup.Cleanup.tokenizerFreeEnter
  tokenizerFree : ∀ l, NativeCallAt Concrete.carry l .freeTokenizer := ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.tokenizerFree
  transformerFreeEnter : ∀ l, Leg Concrete.carry l .tokenizerFreed .freeTransformer := ProvableZdr.Llama2c.Main.Cleanup.Cleanup.transformerFreeEnter
  transformerFree : ∀ l, NativeCallAt Concrete.carry l .freeTransformer := ProvableZdr.Llama2c.Main.Cleanup.transformerFree
  mainReturn : ∀ l, Leg Concrete.carry l .transformerFreed .mainBack := ProvableZdr.Llama2c.Main.Cleanup.Epilogue.mainReturn
  exitEnter : ∀ l, Leg Concrete.carry l .mainBack .exit := ProvableZdr.Llama2c.Main.Cleanup.CRT.exitEnter
  exit : ∀ l, ShutdownWords l → PipeDevice l → Finish Concrete.carry l := ProvableZdr.Llama2c.Main.Exit.finish
  deployment : DeployLaunchOk Gate.gateElf Gate.engineElf := Deploy.Admitted.deployment_ok

private theorem route (h : Parts) (l : Launch) : Route Concrete.carry l .elf := by
  have room := h.heapRoom l
  have words := h.shutdownWords l
  have io := h.device l
  apply Route.leg (h.crt l)
  apply Route.leg (h.argv l)
  apply Route.leg (h.transformerEnter l)
  apply Route.leg (h.checkpointRead l room words io)
  apply Route.call .weights (h.weights l room).segment
  apply Route.leg (h.checkpointReturn l)
  apply Route.leg (h.stateEnter l)
  apply Route.call .state (h.runState l room words io).segment
  apply Route.leg (h.tokenizerEnter l)
  apply Route.call .tokenizer (h.tokenizer l room words io)
  apply Route.leg (h.samplerEnter l)
  apply Route.call .sampler (h.samplerMalloc l room).segment
  apply Route.leg (h.mode l)
  apply Route.call .chat (h.chat l room words io).segment
  apply Route.leg (h.samplerFreeEnter l)
  apply Route.call .freeSampler (h.samplerFree l).segment
  apply Route.leg (h.tokenizerFreeEnter l)
  apply Route.call .freeTokenizer (h.tokenizerFree l).segment
  apply Route.leg (h.transformerFreeEnter l)
  apply Route.call .freeTransformer (h.transformerFree l).segment
  apply Route.leg (h.mainReturn l)
  apply Route.leg (h.exitEnter l)
  exact .exit (h.exit l words io)

private theorem game (h : Parts) (l : Launch) : Nonempty (EntryGame l.initial l.tid l.ports) := by
  obtain ⟨_, wins⟩ := (route h l).won
  exact entryOfWon (wins l.initial ⟨initialAt l (initialFds l), (h.launch.start l).1, initialPipeFrame l, (h.launch.start l).2⟩)

theorem zero_data_retention_of_parts (h : Parts) : ZeroDataRetention cfg Gate.gateElf Gate.engineElf := by
  refine ⟨elf_size, ?_, ?_, h.deployment⟩
  · intro s tid launch limits body sys user p ok
    obtain ⟨g⟩ := game h ⟨s, tid, launch, limits, body, sys, user, p, ok⟩
    exact g.runs
  · intro s tid launch limits body sys user p ok
    obtain ⟨g⟩ := game h ⟨s, tid, launch, limits, body, sys, user, p, ok⟩
    exact g.prefixSafe

/-- The engine, current in user mode at the end of any decision prefix that has not stopped, is
    ready to step (the gate's `EngineUserReady`). It is read off the same game as
    `zero_data_retention_of_parts`: every live state has `StateFacts`. -/
theorem engine_user_ready_of_parts (h : Parts) :
    ∀ {loaded tid launch limits body sys user ports},
      LaunchFor Gate.engineElf loaded tid launch limits body sys user ports →
      ∀ ds, let tr := Ladder.trace P loaded ds
        tr.ending = .exhausted → tr.state.external.current = some tid →
        (tr.state.external.task? tid).map Task.phase = some .user → X86Proofs.ReadyToStepCore tr.state := by
  intro loaded tid launch limits body sys user ports ok ds _ live
  obtain ⟨g⟩ := game h ⟨loaded, tid, launch, limits, body, sys, user, ports, ok⟩
  exact (g.prefixStateFacts ds live).ready

/-- The call a reply answers is the replying task's pending syscall. -/
theorem reply_call {s u : KernelState} {answers : List Syscalls.Answer} {es : List Event}
    {c : Spec.Gate.Call} (h : (Spec.Gate.Edge.mk s (.reply answers) u es).call = some c) :
    ∃ caller, s.external.pendingSyscall? c.tid = some caller ∧
      c.nr = (Engine.syscallNumber caller.entry.context).toNat ∧
      c.args = Engine.syscallArguments caller.entry.context := by
  unfold Spec.Gate.Edge.call at h
  cases hcur : s.external.current with
  | none => simp [hcur] at h
  | some tid =>
    cases hp : s.external.pendingSyscall? tid with
    | none => simp [hcur, hp] at h
    | some caller =>
      simp only [hcur, hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨caller, hp, rfl, rfl⟩

/-- Every `read` or `readv` the engine issues at the end of a decision prefix that has not stopped
    names an open descriptor (the gate's `Engine.PrefixReadDescriptorPresent`). It is read off the
    same game as `zero_data_retention_of_parts`: every live state has `StateFacts`. -/
theorem prefix_read_descriptor_present_of_parts (h : Parts) :
    ∀ {loaded tid launch limits body sys user ports},
      LaunchFor Gate.engineElf loaded tid launch limits body sys user ports →
      ∀ ds, let tr := Ladder.trace P loaded ds
        tr.ending = .exhausted → ∀ {answers u es c},
        LinuxUser.Engine.step P tr.state (.reply answers) = .next u es →
        (Spec.Gate.Edge.mk tr.state (.reply answers) u es).call = some c →
        c.tid = tid → (c.nr = 0 ∨ c.nr = 19) →
        ∃ f, LinuxUserPrelude.descriptorFile? tr.state tid (c.args.arg1.setWidth 32).toNat = some f := by
  intro loaded tid launch limits body sys user ports ok ds _ live answers u es c _ call same nr
  obtain ⟨caller, pending, number, args⟩ := reply_call call
  subst same
  rw [args]
  rw [number] at nr
  obtain ⟨g⟩ := game h ⟨loaded, c.tid, launch, limits, body, sys, user, ports, ok⟩
  exact (g.prefixStateFacts ds live).reads caller pending nr

/-- At the end of every decision prefix in which the outside reader stays passive
    (`PassiveOutsideList`), a call the engine has issued and the kernel has not answered yet meets
    the completed-call rules. It is read off the same game as `zero_data_retention_of_parts`:
    every live state has `StateFacts`, and an exit leaves no call pending. -/
theorem pending_call_ok_of_parts (h : Parts) :
    ∀ {loaded tid launch limits body sys user ports},
      LaunchFor Gate.engineElf loaded tid launch limits body sys user ports →
      ∀ ds, PassiveOutsideList ds → PendingCallAllowed (Ladder.trace P loaded ds).state tid := by
  intro loaded tid launch limits body sys user ports ok ds passive
  obtain ⟨g⟩ := game h ⟨loaded, tid, launch, limits, body, sys, user, ports, ok⟩
  exact g.prefixPendingCalls ds passive

end ProvableZdr.Llama2c.Composition

namespace ProvableZdr.Gate.Proof.Engine
open Spec Spec.Gate

theorem launch (h : Llama2c.Composition.Parts) : Llama2c.DeployLaunchOk gateElf engineElf := (Llama2c.Composition.zero_data_retention_of_parts h).2.2.2

theorem prefixSafe (h : Llama2c.Composition.Parts) : Llama2c.PrefixConfined engineElf := (Llama2c.Composition.zero_data_retention_of_parts h).2.2.1

end ProvableZdr.Gate.Proof.Engine
