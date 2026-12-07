import ProvableZdr.Gate.Proof.BootModel
import LinuxUserProofs.VM.LoadImage

/-!
# `Loader.loadInit` lemmas (lean-x86)

In lean-x86, `Loader.loadInit` takes the arguments after `/init` and the boot options
that reach init's environment as `(name, value)` pairs, and builds `argv` and `envp` itself
(`"/init" :: arguments`, `Loader.initEnvironment`). Before `load` it refuses an option name the
kernel would not put in the environment, then too many arguments or options. `load` now checks the
launch, opens the interpreter, checks the image and the main file's page tail before it builds, and
`build` takes the interpreter it opened. `loadInit` also takes the boot's descriptors, open files and
ttys, which `sBoot` leaves empty.

Gate proofs used to unfold `loadInit` and `load` and split twice. They now take the built state from
`loadInit_build` (any boot), `loadInit_build_fresh` (a boot with no descriptors, open files or ttys,
as `sBoot`'s) or `loadInit_build_static` (also no `PT_INTERP`, as the gate ELF).
-/

namespace ProvableZdr.Gate.LinuxLemmas
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The path `loadInit` execs. -/
abbrev initPath : List UInt8 := "/init".toUTF8.toList

/-- The strings `loadInit` passes to `load`. -/
def initInput (arguments : List (List UInt8)) (options : List (List UInt8 × List UInt8)) :
    Loader.Input :=
  { argv := initPath :: arguments, envp := Loader.initEnvironment options, execfn := initPath }

/-- What `loadInit` keeps of the boot, with init's fixed parent, namespaces and credentials. -/
def initInherited (boot : Loader.Inherited) : Loader.Inherited :=
  let c := Credentials.initCred
  { descriptors := boot.descriptors, openFiles := boot.openFiles, ttys := boot.ttys
    fileSystem := boot.fileSystem, backing := boot.backing, fsContext := boot.fsContext
    limits := boot.limits, descriptorCeiling := boot.descriptorCeiling
    overflowIds := boot.overflowIds
    parentTgid := some 0, childSubreaper := .known false
    nestedPidNamespace := .known false, uidMap := .known IdMap.initial, gidMap := .known IdMap.initial
    supplementaryGroups := c.supplementaryGroups, capabilities := c.capabilities
    permittedCapabilities := some c.permittedCapabilities, ambientCapabilities := c.ambientCapabilities
    inheritableCapabilities := c.inheritableCapabilities, boundingCapabilities := c.boundingCapabilities
    noSetuidFixup := c.noSetuidFixup }

/-- The launch `loadInit` passes to `load`. -/
def initLaunch (configuration : Loader.Configuration) (boot : Loader.Inherited) : Loader.Launch :=
  let c := Credentials.initCred
  { toConfiguration := configuration, uid := c.uid, euid := c.euid
    gid := c.gid, egid := c.egid, secure := false, rawio := c.capabilities.sysRawio
    inherited := initInherited boot }

/-- `loadInit` succeeds only through `load`, with its own input and launch, for PID 1. -/
theorem loadInit_ok {p exe arguments options cfg boot choice s}
    (loaded : Loader.loadInit p exe arguments options cfg boot choice = .ok s) :
    Loader.load p exe (initInput arguments options) (initLaunch cfg boot) choice pid1 = .ok s := by
  unfold Loader.loadInit at loaded
  dsimp only at loaded
  split at loaded
  · exact nomatch loaded
  · split at loaded
    · exact nomatch loaded
    · exact loaded

/-- Past its two refusals (an option name the kernel would not put in the environment, then more
arguments or options than it passes), `loadInit` is `load` with its own input and launch. -/
theorem loadInit_eq_load {p exe arguments options cfg boot choice}
    (names : options.any (fun (name, _) => name.isEmpty || name.contains '='.toNat.toUInt8 ||
      name.contains '.'.toNat.toUInt8) = false)
    (count : arguments.length ≤ Loader.initArgumentLimit ∧
      options.length + 1 ≤ Loader.initArgumentLimit) :
    Loader.loadInit p exe arguments options cfg boot choice =
      Loader.load p exe (initInput arguments options) (initLaunch cfg boot) choice pid1 := by
  unfold Loader.loadInit
  dsimp only
  split
  · next bad => exact absurd bad (ne_true_of_eq_false names)
  · split
    · next bad =>
      simp only [Bool.or_eq_true, decide_eq_true_eq] at bad
      omega
    · rfl

theorem loadInit_ok_of_some {p exe arguments options cfg boot choice s}
    (loaded : (Loader.loadInit p exe arguments options cfg boot choice).toOption = some s) :
    Loader.loadInit p exe arguments options cfg boot choice = .ok s := by
  revert loaded
  cases Loader.loadInit p exe arguments options cfg boot choice <;>
    simp [Except.toOption]

theorem loadInit_load_some {p exe arguments options cfg boot choice s}
    (loaded : (Loader.loadInit p exe arguments options cfg boot choice).toOption = some s) :
    (Loader.load p exe (initInput arguments options) (initLaunch cfg boot) choice pid1).toOption =
      some s := by
  rw [loadInit_ok (loadInit_ok_of_some loaded)]
  rfl

/-- A successful `loadInit` gives `build`'s state for the interpreter it opened, if any. -/
theorem loadInit_build {p exe arguments options cfg boot choice s}
    (loaded : (Loader.loadInit p exe arguments options cfg boot choice).toOption = some s) :
    ∃ interpreter, s = Loader.build p exe (initInput arguments options) (initLaunch cfg boot)
      choice pid1 interpreter :=
  LinuxUserProofs.VM.load_ok_build (loadInit_ok (loadInit_ok_of_some loaded))

/-- A boot that hands init no descriptors, open files or ttys, as `sBoot`'s does. -/
structure Fresh (boot : Loader.Inherited) : Prop where
  descriptors : boot.descriptors = .empty
  openFiles : boot.openFiles = .empty
  ttys : boot.ttys = {}

/-- The boot with its descriptors, open files and ttys at their defaults. -/
def fresh (boot : Loader.Inherited) : Loader.Inherited :=
  { boot with descriptors := .empty, openFiles := .empty, ttys := {} }

theorem Fresh.initLaunch {boot} (isFresh : Fresh boot) (cfg) :
    initLaunch cfg boot = initLaunch cfg (fresh boot) := by
  obtain ⟨d, o, t⟩ := isFresh
  simp only [LinuxLemmas.initLaunch, initInherited, fresh, d, o, t]

/-- A successful `loadInit` from a fresh boot gives `build`'s state, with the fresh tables. -/
theorem loadInit_build_fresh {p exe arguments options cfg boot choice s} (isFresh : Fresh boot)
    (loaded : (Loader.loadInit p exe arguments options cfg boot choice).toOption = some s) :
    ∃ interpreter, s = Loader.build p exe (initInput arguments options) (initLaunch cfg (fresh boot))
      choice pid1 interpreter := by
  rw [← isFresh.initLaunch cfg]
  exact loadInit_build loaded

/-- A successful `loadInit` of an executable without `PT_INTERP` gives `build`'s state with no
interpreter. -/
theorem loadInit_build_static {p exe arguments options cfg boot choice s}
    (static : exe.interpreterHeader = none)
    (loaded : (Loader.loadInit p exe arguments options cfg boot choice).toOption = some s) :
    s = Loader.build p exe (initInput arguments options) (initLaunch cfg boot) choice pid1 none :=
  LinuxUserProofs.VM.load_ok_eq_build (loadInit_ok (loadInit_ok_of_some loaded)) static

theorem loadInit_build_fresh_static {p exe arguments options cfg boot choice s}
    (isFresh : Fresh boot) (static : exe.interpreterHeader = none)
    (loaded : (Loader.loadInit p exe arguments options cfg boot choice).toOption = some s) :
    s = Loader.build p exe (initInput arguments options) (initLaunch cfg (fresh boot)) choice pid1
      none := by
  rw [← isFresh.initLaunch cfg]
  exact loadInit_build_static static loaded

/-- The files, working directory and limits `sBoot` hands `loadInit`. -/
def bootInherited (gate : Prelude.Bytes.Chunked) (b : BootInput) : Loader.Inherited :=
  { fileSystem := (bootRoot gate b.minor).tree, backing := (bootRoot gate b.minor).backing
    fsContext := {umask := 0o022, currentDirectory := 0}, limits := b.limits,
    descriptorCeiling := .known b.nrOpen }

/-- The loader configuration `sBoot` gives the installed model's `loadInit`. -/
def bootConfiguration (b : BootInput) : Loader.Configuration :=
  Proof.installed.nsm.configure b.minor
    (Proof.installed.vsock.configure (deployLaunch 0 []).toConfiguration)

/-- `sBoot` of the installed model, for a gate that reads as `exe`, is `loadInit`'s result. -/
theorem sBoot_eq {gate : Prelude.Bytes.Chunked} {b : BootInput} {exe}
    (read : readExecutable gate = .ok exe) :
    sBoot Proof.installed gate b = (Loader.loadInit P exe b.arguments b.environmentOptions
      (bootConfiguration b) (bootInherited gate b) b.choice).toOption := by
  unfold sBoot
  rw [read]
  rfl

private theorem gate_header :
    (readExecutable gateElf).toOption.map (·.interpreterHeader.isNone) = some true := by
  decide +kernel

/-- The gate ELF is static: it has no `PT_INTERP`. -/
theorem gate_static {exe} (read : readExecutable gateElf = .ok exe) :
    exe.interpreterHeader = none := by
  have header := gate_header
  rw [read] at header
  exact Option.isNone_iff_eq_none.mp (Option.some.inj header)

end ProvableZdr.Gate.LinuxLemmas
