import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.TreeInsert
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay
import ProvableZdr.Gate.Proof.Files.History
import ProvableZdr.Gate.Contracts.Boot.NsmOpen
import ProvableZdr.Gate.LinuxLemmas.LoadInit

/-!
# One reference launch per run

Two boots of the same initial state agree on the minor, on the deployment's limit table and on
`nr_open`. Two reference launches of the same run start from the same projected state, so they
also agree on the model body and on the stdin bytes. Hence they name the same deployment.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The booted init's group keeps the inherited limits, at most with the stack limit replaced. -/
private theorem init_limits {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    ∃ proc, s.external.process? .namespaceInit = some proc ∧
      (proc.limits = boot.limits ∨ ∃ lim, proc.limits = boot.limits.insert RLIMIT_STACK lim) := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  refine ⟨_, rfl, ?_⟩
  change Loader.Launch.keptLimits _ = _ ∨ ∃ lim, Loader.Launch.keptLimits _ = _
  unfold Loader.Launch.keptLimits
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- The deployment's limit table is a function of the booted init's limits. -/
private theorem boot_limits {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) :
    ∃ proc, s.external.process? .namespaceInit = some proc ∧
      Llama2c.limits proc.limits = Llama2c.limits b.limits := by
  have all : (List.range RLIM_NLIMITS).all b.limits.contains = true := (boot_resources ok).1
  have stack : RLIMIT_STACK ∈ b.limits :=
    Std.TreeMap.mem_iff_contains.mpr (List.all_eq_true.mp all RLIMIT_STACK (by decide))
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe, Except.toOption] at loaded
  | ok image =>
    simp only [exe, Except.toOption] at loaded
    obtain ⟨proc, found, kept⟩ := init_limits loaded
    refine ⟨proc, found, ?_⟩
    rcases kept with same | ⟨lim, same⟩
    · exact congrArg Llama2c.limits same
    · rw [same]
      change Llama2c.limits (b.limits.insert RLIMIT_STACK lim) = Llama2c.limits b.limits
      unfold Llama2c.limits
      rw [TreeInsert.insert_insert_of_mem stack]

/-- Two boots of the same initial state agree on what a deployment reads of them. -/
theorem boot_unique {h s b b'} (o : Origin h s b) (o' : Origin h s b') :
    b.minor = b'.minor ∧ Llama2c.limits b.limits = Llama2c.limits b'.limits ∧
      b.nrOpen = b'.nrOpen := by
  obtain ⟨ok, loaded⟩ := o
  obtain ⟨ok', loaded'⟩ := o'
  generalize (h.head?.map Edge.before).getD s = s₀ at loaded loaded'
  refine ⟨?_, ?_, ok.2.2.1.trans ok'.2.2.1.symm⟩
  · have m : s₀.external.fileSystem.metadata.get? 2 = some (Boot.nsmMetadata b.minor) := by
      rw [(Files.boot_files loaded).1]; rfl
    have m' : s₀.external.fileSystem.metadata.get? 2 = some (Boot.nsmMetadata b'.minor) := by
      rw [(Files.boot_files loaded').1]; rfl
    have kind := congrArg FileMetadata.kind (Option.some.inj (m.symm.trans m'))
    simpa [Boot.nsmMetadata, metadata, Llama2c.tmpfsMeta] using kind
  · obtain ⟨p, found, eq⟩ := boot_limits ok loaded
    obtain ⟨p', found', eq'⟩ := boot_limits ok' loaded'
    cases Option.some.inj (found.symm.trans found')
    exact eq.symm.trans eq'

/-- Two reference launches of the same run from boots of the same initial state name the same
deployment. -/
theorem launchUnique {h s b b' req req' weights weights' loaded loaded' joint} {run : ChildRun}
    (o : Origin h s b) (o' : Origin h s b') (started : run.jointStart = some joint)
    (launch : runqLaunch gateElf b req weights run loaded)
    (launch' : runqLaunch gateElf b' req' weights' run loaded') :
    Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) (weights.toList.drop Llama2c.hdrLen))
        (promptField req 0).toList (promptField req 512).toList =
      Llama2c.deployment b'.limits
        (withWeights (bootRoot gateElf b'.minor) (weights'.toList.drop Llama2c.hdrLen))
        (promptField req' 0).toList (promptField req' 512).toList := by
  obtain ⟨minor, limits, _⟩ := boot_unique o o'
  obtain ⟨_, _, rest⟩ := launch
  obtain ⟨_, _, rest'⟩ := launch'
  simp only [started] at rest rest'
  obtain ⟨start, projected, _, files, _, _, _, _, _, _, input, _⟩ := rest
  obtain ⟨start', projected', _, files', _, _, _, _, _, _, input', _⟩ := rest'
  cases Option.some.inj (projected.symm.trans projected')
  obtain ⟨_, pages, -, -, -, -, -, -, -, -, -, -, -, -, -, contents, -, read⟩ :=
    files.regular 7 _ (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨_, pages', -, -, -, -, -, -, -, -, -, -, -, -, -, contents', -, read'⟩ :=
    files'.regular 7 _ (Or.inl ⟨rfl, rfl⟩)
  injection contents.symm.trans contents' with same
  injection same with length samePages
  subst samePages
  rw [length] at read
  have body := List.append_cancel_left (Option.some.inj (read.symm.trans read'))
  unfold Llama2c.deployment
  rw [limits, input.symm.trans input', minor, body]

end ProvableZdr.Gate.Proof.Extra.EngineReplay
