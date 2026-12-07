import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedInput
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Fork
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedModel
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedModelRequest
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedReadValues
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCreds

/-! Source-local supplier of replay's `seed` input: the committed exec's seed window and the
values of its loader read at the source kernel (the actual exec does not grow the stack). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.ExecIsolation Extra.ChildTrack

/-- The committed image's file layout for the fork's request weights. Supplied by
`Src.seedModelLayout`. -/
def SeedModelLayoutSrc : Prop :=
  ∀ {h s w u es answers tid b pre fork tail j req weights}, Invariant installed h s w →
    SourceFacts h s → Engine.step P s (.reply answers) = .next u es →
    executed ⟨s,.reply answers,u,es⟩ tid = true → Origin h s b →
    ForkAt h tid pre fork tail j req weights →
    ExecFileLayout u tid (weights.toList.drop Llama2c.hdrLen)

/-- One request and checkpoint per attempt at an archived cut (
`Src.forkRequestUniqueAtSource`, from monitor-local LOAD-witness uniqueness). -/
def ForkRequestUniqueSrc : Prop :=
  ∀ {h s w pre tail i req weights req' weights'}, Invariant installed h s w → SourceFacts h s →
    h = pre ++ tail → ChildFds.ForkRequest pre i req weights → ChildFds.ForkRequest pre i req' weights' →
    req = req' ∧ weights = weights'

/-- The seed window from the pipe frames of the setup window, the request at the child's own
fork, and the committed file layout. -/
theorem seedWindowOf (layout : SeedModelLayoutSrc) (unique : ForkRequestUniqueSrc) {h s w u es answers tid}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (accepted : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) :
    ExecSeedWindow h ⟨s,.reply answers,u,es⟩ tid := by
  intro i q active record child
  obtain ⟨pre,f,tail,p,cut,birth,live,walk,stdin,stdout,_⟩ :=
    channels_at_exec inv src.machine src.extra.childTrack hit accepted
  have endAt : (pre ++ [f]) ++ tail = h := by simp [cut]
  obtain ⟨q',⟨act,rec⟩,_,input,output⟩ :=
    SeedInput.trackedPipesWindow birth tail.length tail rfl (endAt ▸ inv) live
  rw [endAt] at act rec
  cases Option.some.inj (act.symm.trans active)
  cases Option.some.inj (rec.symm.trans record)
  obtain ⟨closed,filled,reader⟩ :=
    SeedInput.inputAtExec inv src accepted hit cut birth live walk stdin act rec output
  obtain ⟨row,found,empty,_⟩ := seedOutput inv src accepted hit act rec child output
  refine ⟨p.input,p.output,input,output,stdin,stdout,closed,reader,?_,?_⟩
  · unfold Llama2c.pipeBytes
    rw [found]
    simp [empty]
  · intro b pre' fork' tail' j req weights origin atFork
    have sameReq : req = p.request := by
      obtain ⟨rfl,rfl,rfl,rfl⟩ := forkAtBirth atFork cut birth live
      exact (unique inv src (by first | exact endAt.symm | exact cut) atFork.request birth.2.2.2.2.2.1).1
    refine ⟨layout inv src accepted hit origin atFork,?_⟩
    rw [filled,sameReq]
    exact launch_stdin p.request

theorem seedWindow {h s w u es answers tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (accepted : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) :
    ExecSeedWindow h ⟨s,.reply answers,u,es⟩ tid :=
  seedWindowOf (fun inv src accepted hit origin atFork => seedModelLayout inv src accepted hit origin atFork)
    (fun inv src cut a b => forkRequestUniqueAtSource inv src cut a b) inv src accepted hit

/-- The exec caller's credentials after the commit are the deployment's, for any deployment
inputs: the child's measured `setresgid`/`setresuid` drops leave only PID 1's boot values. -/
theorem seedCredentials {h s w u es answers tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (accepted : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true)
    (call : KernelData.PendingSyscall s.external tid)
    (lim : ResourceLimits) (root : RootImage) (sys user : List UInt8) :
    execCredentials call.task.credentials = (Llama2c.deployment lim root sys user).credentials :=
  seedCredentialsOfSource inv src accepted hit call lim root sys user

/-- At the source kernel, the loader read's vectors are the release input, and its process
limits are PID 1's boot limits after the five measured `prlimit64` rows. -/
theorem seedReadValues {h s w u es answers tid b} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (accepted : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) (origin : Origin h s b)
    (call : KernelData.PendingSyscall s.external tid) (v : ExecRead) {ip sp k}
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 59)
    (kernel : v.kernel = s.external) (same : v.task = call.task)
    (holds : v.Holds (Engine.syscallArguments call.entry.context) tid ip sp k)
    (root : RootImage) (sys user : List UInt8) :
    v.input = Llama2c.input ∧
      v.process.limits = (Llama2c.deployment b.limits root sys user).inherited.limits := by
  obtain ⟨_, _, _, other, _⟩ := pending_at_exec src.machine hit
  have creds : v.fresh.credentials = (Llama2c.deployment b.limits root sys user).credentials := by
    -- Copy (`Sub.ExecIsolation.fresh_credentials`)
    have fresh : v.fresh.credentials = execCredentials v.task.credentials := by
      rw [holds.fresh]
      rfl
    rw [fresh, same]
    exact seedCredentials inv src accepted hit call b.limits root sys user
  exact ⟨SeedReadValues.inputOfRead inv src other call v pending nr kernel holds,
    SeedReadValues.limitsOfRead inv src origin other call v nr kernel holds creds⟩

theorem seedReadFacts : SeedReadFactsSrc := by
  intro h s w u es answers tid inv src accepted hit
  refine ⟨seedWindow inv src accepted hit, ?_⟩
  intro b pre fork tail i req weights origin _ call v ip sp k pending nr kernel same holds
  obtain ⟨input, limits⟩ := seedReadValues inv src accepted hit origin call v pending nr kernel same holds
    (Llama2c.Deploy.Admitted.root gateElf b.minor (weights.toList.drop Llama2c.hdrLen))
    (promptField req 0).toList (promptField req 512).toList
  exact ⟨seedCredentials inv src accepted hit call _ _ _ _, input, limits⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
