import ProvableZdr.Gate.Proof.Sub.KfFields.LaunchSettings
import ProvableZdr.Gate.Proof.FaithfulPrefix
import ProvableZdr.Llama2c.Deploy.Admitted

/-!
# The loader's view of the child's exec

What `ImageFacts` needs of the deployment launch and of the loader configuration, from the main proof
modules only:
* `configAt`: every loader configuration the kernel records is the boot's (`BootConfig`), which
  agrees with the deployment launch on every field the layout and the checks read
  (`BootConfig.agree`);
* `layout_congr`, `failure_congr`: the layout and the loader's verdict move between two launches
  that agree on what they read;
* `deployment_host`, `deployment_inherited`, `deployment_caps`, `deployment_segments`: the
  deployment launch passes the checks that do not depend on the caller.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-! ## The loader configuration -/

/-- The loader configuration the boot installs, for some NSM device minor. -/
def BootConfig (c : Loader.Configuration) : Prop :=
  ∃ minor, c = installed.nsm.configure minor (installed.vsock.configure (deployLaunch 0 []).toConfiguration)

/-- Every loader configuration the kernel records is the boot's. -/
def ConfigAt (s : KernelState) : Prop :=
  ∀ c, s.external.hostFacts.settings.configuration.toOption = some c → BootConfig c

theorem ConfigAt.boot {b s} (loaded : sBoot installed gateElf b = some s) : ConfigAt s := by
  have fromLoad {arg cfg ch s} (load : Loader.load P Qemu.image arg cfg ch pid1 = .ok s)
      (c : ConfigAt (Loader.build P Qemu.image arg cfg ch pid1)) : ConfigAt s := by
    rwa [VM.load_ok_eq_build load Qemu.image_static]
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  refine fromLoad (LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded)) ?_
  intro c found
  exact ⟨b.minor, (Option.some.inj found).symm⟩

/-- The boot's configuration agrees with the deployment launch on every field the layout and
the loader's checks read (it differs in the vsock and NSM host facts only). -/
theorem BootConfig.agree {c : Loader.Configuration} (boot : BootConfig c) {l : Loader.Launch}
    {lim root sys user} (deployment : l = Llama2c.deployment lim root sys user) :
    c.minSigStackSize = l.minSigStackSize ∧ c.hwcap = l.hwcap ∧ c.hwcap2 = l.hwcap2 ∧
      c.rseqFeatureSize = l.rseqFeatureSize ∧ c.rseqAlign = l.rseqAlign ∧
      c.stackGuardGap = l.stackGuardGap ∧ c.host.maxMapCount = l.host.maxMapCount ∧
      c.host.overcommit = l.host.overcommit ∧ c.host.memory = l.host.memory ∧
      c.host.pku = l.host.pku := by
  obtain ⟨minor, rfl⟩ := boot
  subst deployment
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Moving the layout and the loader's verdict between launches -/

section Transfer
variable {X Y : Loader.Launch} {exe : Loader.Executable} {input : Loader.Input} {ch : Loader.Choice}

theorem stackLimit?_congr (limits : Y.inherited.limits = X.inherited.limits) :
    Y.stackLimit? = X.stackLimit? := by
  unfold Loader.Launch.stackLimit?
  rw [limits]

theorem stackLimit_congr (limits : Y.inherited.limits = X.inherited.limits) :
    Y.stackLimit = X.stackLimit := by
  unfold Loader.Launch.stackLimit
  rw [stackLimit?_congr limits]

theorem execStackLimit_congr (limits : Y.inherited.limits = X.inherited.limits)
    (secure : Y.secure = X.secure) : Y.execStackLimit = X.execStackLimit := by
  unfold Loader.Launch.execStackLimit
  rw [stackLimit_congr limits, secure]

theorem limit?_congr (limits : Y.inherited.limits = X.inherited.limits) (r : Nat) :
    Y.limit? r = X.limit? r := by
  unfold Loader.Launch.limit?
  rw [limits]

theorem segmentFailure_congr (rawio : Y.rawio = X.rawio)
    (dac : Y.dacMmapMinAddr = X.dacMmapMinAddr) (b : Nat) :
    Loader.segmentFailure exe Y b = Loader.segmentFailure exe X b := by
  funext segment
  unfold Loader.segmentFailure
  rw [rawio, dac]

/-- The layout reads the launch only through the auxiliary vector and the stack limits. -/
theorem layout_congr (sig : Y.minSigStackSize = X.minSigStackSize) (hw : Y.hwcap = X.hwcap)
    (hw2 : Y.hwcap2 = X.hwcap2) (rs : Y.rseqFeatureSize = X.rseqFeatureSize)
    (ra : Y.rseqAlign = X.rseqAlign) (uid : Y.uid = X.uid) (euid : Y.euid = X.euid)
    (gid : Y.gid = X.gid) (egid : Y.egid = X.egid) (secure : Y.secure = X.secure)
    (limits : Y.inherited.limits = X.inherited.limits) :
    Loader.layout exe input Y ch = Loader.layout exe input X ch := by
  have auxv : ∀ b r e p i, Loader.auxv exe Y b r e p i = Loader.auxv exe X b r e p i := by
    intro b r e p i
    simp only [Loader.auxv, sig, hw, hw2, rs, ra, uid, euid, gid, egid, secure]
  simp only [Loader.layout, auxv, execStackLimit_congr limits secure, stackLimit_congr limits]

private theorem failsIf_none {c : Bool} {f : Loader.Failure} (h : c = false) :
    Loader.failsIf c f = none := by
  subst h
  rfl

/-- `executeOnlyWithPku` reads the launch only through `host.pku`. -/
private theorem executeOnlyWithPku_congr (pku : Y.host.pku = X.host.pku) :
    (privconst% LinuxUser.Loader.Failure LinuxUser.Loader.executeOnlyWithPku) exe Y =
      (privconst% LinuxUser.Loader.Failure LinuxUser.Loader.executeOnlyWithPku) exe X := by
  show (Y.host.pku && _) = (X.host.pku && _)
  rw [pku]

/-- The loader admits `Y` without an interpreter once it admits `X` with the same layout, when
`Y` passes the checks of the host, the inherited state, the capabilities and the segments, and
agrees with `X` on everything else the checks read. -/
theorem failure_congr
    (lay : Loader.layout exe input Y ch = Loader.layout exe input X ch)
    (base : Loader.failure exe input X ch none = none)
    (host : Loader.hostFailure Y.host = none)
    (inherited : Loader.inheritedFailure Y.inherited = none)
    (caps : Y.credentials.capabilities.subset Y.credentials.permittedCapabilities = true)
    (ambient : Y.credentials.ambientCapabilities.subset Y.credentials.permittedCapabilities = true)
    (ambient' : Y.credentials.ambientCapabilities.subset Y.credentials.inheritableCapabilities = true)
    (limits : Y.inherited.limits = X.inherited.limits) (secure : Y.secure = X.secure)
    (maxMap : Y.host.maxMapCount = X.host.maxMapCount)
    (overcommit : Y.host.overcommit = X.host.overcommit)
    (memory : Y.host.memory = X.host.memory) (pku : Y.host.pku = X.host.pku)
    (gap : Y.stackGuardGap = X.stackGuardGap)
    (segments : exe.loads.findSome? (Loader.segmentFailure exe Y (Loader.bias exe ch)) = none) :
    Loader.failure exe input Y ch none = none := by
  have limitF : ∀ ly i, Loader.limitFailure exe Y ly i = Loader.limitFailure exe X ly i := by
    intro ly i
    unfold Loader.limitFailure
    simp only [limit?_congr limits, maxMap, overcommit, memory]
  have overlaps : ∀ (ly : Loader.Layout) a b, ly.overlapsStack Y a b = ly.overlapsStack X a b := by
    intro ly a b
    unfold Loader.Layout.overlapsStack
    rw [gap]
  unfold Loader.failure at base ⊢
  rw [lay]
  unfold Loader.Layout.failure at base ⊢
  cases launchX : (Loader.layout exe input X ch).launchFailure exe input X with
  | some _ => simp only [launchX] at base <;> exact nomatch base
  | none =>
    simp only [launchX] at base
    have launchY : (Loader.layout exe input X ch).launchFailure exe input Y = none := by
      unfold Loader.Layout.launchFailure at launchX ⊢
      dsimp only at launchX ⊢
      rw [List.findSome?_eq_none_iff] at launchX ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false, id, forall_eq_or_imp, forall_eq]
        at launchX ⊢
      obtain ⟨b1, _, _, _, _, b6, b7, b8, b9, b10, b11, b12, b13⟩ := launchX
      refine ⟨b1, host, inherited, failsIf_none (by simp [caps]),
        failsIf_none (by simp [ambient, ambient']), ?_, ?_, ?_, b9, b10, b11, ?_, b13⟩
      · rw [stackLimit?_congr limits]; exact b6
      · rw [limits]; exact b7
      · rw [limitF]; exact b8
      · rw [stackLimit_congr limits]; exact b12
    simp only [launchY]
    unfold Loader.Layout.imageFailure at base ⊢
    dsimp only at base ⊢
    rw [List.findSome?_eq_none_iff] at base ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false, id, forall_eq_or_imp, forall_eq] at base ⊢
    obtain ⟨b1, b2, b3, b4, b5, b6, _, _, _, b10, _, b12, b13, b14⟩ := base
    refine ⟨b1, b2, ?_, b4, b5, b6, by simp, by simp, segments, b10, by simp, b12, ?_, ?_⟩
    · rw [executeOnlyWithPku_congr pku]; exact b3
    · rw [execStackLimit_congr limits secure]; exact b13
    · simp only [overlaps]; exact b14

end Transfer

/-! ## The deployment launch's own checks -/

theorem program_static : Llama2c.Deploy.program.type ≠ Loader.ET_DYN := by decide +kernel

private theorem reference_segments :
    Llama2c.Deploy.program.loads.findSome?
      (Loader.segmentFailure Llama2c.Deploy.program (deployLaunch 1 []) 0) = none := by
  decide +kernel

private theorem reference_host : Loader.hostFailure (deployLaunch 1 []).host = none := by
  decide +kernel

section Deployment
variable {l : Loader.Launch} {lim : ResourceLimits} {minor : Nat} {body sys user : List UInt8}

theorem deployment_segments (ch : Loader.Choice)
    (deployment : l = Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gateElf minor body) sys user) :
    Llama2c.Deploy.program.loads.findSome?
      (Loader.segmentFailure Llama2c.Deploy.program l (Loader.bias Llama2c.Deploy.program ch)) = none := by
  rw [VM.bias_eq_zero program_static ch,
    segmentFailure_congr (X := deployLaunch 1 []) (by subst deployment; rfl) (by subst deployment; rfl)]
  exact reference_segments

theorem deployment_host
    (deployment : l = Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gateElf minor body) sys user) :
    Loader.hostFailure l.host = none := by
  have same : l.host = (deployLaunch 1 []).host := by subst deployment; rfl
  rw [same]
  exact reference_host

theorem deployment_inherited (cpu : Spec.Llama2c.CpuUnlimited lim)
    (deployment : l = Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gateElf minor body) sys user) :
    Loader.inheritedFailure l.inherited = none := by
  subst deployment
  exact (privconst% ProvableZdr.Llama2c.Deploy.Admitted ProvableZdr.Llama2c.Deploy.Admitted.inheritance)
    gateElf minor lim cpu body sys user

theorem deployment_caps
    (deployment : l = Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gateElf minor body) sys user) :
    l.credentials.capabilities.subset l.credentials.permittedCapabilities = true ∧
      l.credentials.ambientCapabilities.subset l.credentials.permittedCapabilities = true ∧
      l.credentials.ambientCapabilities.subset l.credentials.inheritableCapabilities = true := by
  subst deployment
  exact ⟨(by decide : (Capabilities.empty.set Capability.sysRawio false).subset Capabilities.empty = true),
    (by decide : Capabilities.empty.subset Capabilities.empty = true),
    (by decide : Capabilities.empty.subset Capabilities.empty = true)⟩

end Deployment

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
