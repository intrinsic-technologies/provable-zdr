import ProvableZdr.Gate.Proof.Files.CreateEffect
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Contracts.Boot.Resources
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The metadata fields consulted before a regular write, at the creation
of the root's model file and across subsequent writes. -/
structure WriterMetadata (md : FileMetadata) : Prop where
  regular : md.kind = .regular
  tmpfs : md.fileSystemType = some .tmpfs
  maximum : md.maxBytes = .known (.exact (2^63-1))
  seals : md.seals = .unknown

private theorem init_writer_settings {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    s.external.hostFacts.fileIdentitiesMapped = .known true ∧
    ∀ proc, s.external.process? .namespaceInit = some proc →
      proc.limits.get? RLIMIT_FSIZE = boot.limits.get? RLIMIT_FSIZE := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  refine ⟨rfl,?_⟩
  intro proc found
  cases Option.some.inj found
  change (Loader.Launch.keptLimits _).get? RLIMIT_FSIZE = _
  unfold Loader.Launch.keptLimits
  split
  · change (boot.limits.insert RLIMIT_STACK _)[RLIMIT_FSIZE]? = _
    rw [Std.TreeMap.getElem?_insert,if_neg (by decide)] <;> rfl
  · rfl

/-- The booted init always has a recorded file-size limit. Its value is
exactly the inherited value, including a finite or zero soft limit. -/
theorem writer_boot_settings {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) :
    s.external.hostFacts.fileIdentitiesMapped = .known true ∧
    ∃ lim, b.limits.get? RLIMIT_FSIZE = some lim ∧
      ∀ p, s.external.process? .namespaceInit = some p → p.limits.get? RLIMIT_FSIZE = some lim := by
  have all : (List.range RLIM_NLIMITS).all b.limits.contains = true := (boot_resources ok).1
  have member : RLIMIT_FSIZE ∈ List.range RLIM_NLIMITS := by decide
  have contains := List.all_eq_true.mp all RLIMIT_FSIZE member
  have existsLimit : (b.limits.get? RLIMIT_FSIZE).isSome := by simpa using contains
  obtain ⟨lim,limit⟩ := Option.isSome_iff_exists.mp existsLimit
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  obtain ⟨mapped,inherited⟩ := init_writer_settings
    (p := P) (exe := Qemu.image) (argv := b.arguments) (envp := b.environmentOptions) (choice := b.choice) loaded
  exact ⟨mapped,lim,limit,fun p found => (inherited p found).trans limit⟩

/-- The two launch settings the writer needs. Looking up the init group
keeps this projection independent of the scheduler's current task. -/
def writerLimits (k : KernelData) :=
  (k.hostFacts.fileIdentitiesMapped,(k.process? .namespaceInit).bind (fun p => p.limits.get? RLIMIT_FSIZE))

end ProvableZdr.Gate.Proof.Files
