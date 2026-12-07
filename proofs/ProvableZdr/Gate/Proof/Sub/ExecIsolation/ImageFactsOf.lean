import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReadCredentials
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.PremiseTypes
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecImage
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecFrame
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecLoaderFacts

/-!
# The image facts of the child's exec

`imageFacts_of` builds `ImageFacts v l` (the `facts` input of `commit_image_handler` and
`commit_image_step`) for the deployment launch `l`.

Proved here:
* `secure`, `layout` and `accepted`, from the credentials, the limits and the loader
  configuration the boot installs (`ExecLoaderFacts.lean`: `configAt`, `failure_congr`);
* `path` from the path stability of the pending call (`ExecPathStable`, the conclusion of
  `ExecPath`), `quiet` and `creds` from the caller.

Premises left (exact statements in `imageFacts_of`):
* `stable : ExecPathStable s call S`: `ExecPath` (`ExecFrame.lean`);
* `quiet : call.task.signalPending = false` and
  `creds : execCredentials call.task.credentials = l.credentials`: the caller at the source;
* `input : v.input = Llama2c.input`: the argument and environment vectors the call copies;
* `program : v.executable = Llama2c.Deploy.program`: the file `/engine` resolves to holds the engine;
* `limits : v.process.limits = l.inherited.limits`: `ExecLimits.at_projection` (first
  conjunct), which still needs the measured setter rows.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The configuration `execve` reads is the boot's. -/
theorem exec_config {h s w} (inv : Invariant installed h s w) {v : ExecRead} {raw tid ip sp u}
    (growth : KernelFrame.Grows s.external v.kernel) (holds : v.Holds raw tid ip sp u) :
    BootConfig v.configuration := by
  have found := holds.configuration
  rw [growth.quiet.host] at found
  exact configAt inv _ found

/-! ## The image facts -/

/-- `ImageFacts v l` for the child's exec, at the deployment launch `l`. The premises are the
facts supplied elsewhere:
* `stable`: `ExecPath`, whose conclusion this is;
* `quiet`, `creds`: the caller at the source (no supplier yet);
* `input`: the copied vectors (no supplier yet);
* `program`: the file `/engine` resolves to (no supplier yet);
* `limits`: `ExecLimits.at_projection` (first conjunct). -/
theorem imageFacts_of {h s w} (inv : Invariant installed h s w) {tid : Tid}
    {call : KernelData.PendingSyscall s.external tid} {S : KernelData → Prop}
    (stable : ExecPathStable s call S)
    {l : Loader.Launch} {lim : ResourceLimits} {minor : Nat} {body sys user : List UInt8}
    (deployment : l = Llama2c.deployment lim (Llama2c.Deploy.Admitted.root gateElf minor body) sys user)
    (quiet : call.task.signalPending = false)
    (creds : execCredentials call.task.credentials = l.credentials)
    {v : ExecRead} {ip sp : Nat} {u : KernelData}
    (held : S v.kernel) (growth : KernelFrame.Grows s.external v.kernel) (same : v.task = call.task)
    (holds : v.Holds (Engine.syscallArguments call.entry.context) tid ip sp u)
    (input : v.input = Llama2c.input)
    (program : v.executable = Llama2c.Deploy.program)
    (limits : v.process.limits = l.inherited.limits) :
    ImageFacts v l := by
  have credsV : execCredentials v.task.credentials = l.credentials := by rw [same]; exact creds
  have uid : v.task.credentials.uid = l.uid := congrArg Credentials.uid credsV
  have euid : v.task.credentials.euid = l.euid := congrArg Credentials.euid credsV
  have gid : v.task.credentials.gid = l.gid := congrArg Credentials.gid credsV
  have egid : v.task.credentials.egid = l.egid := congrArg Credentials.egid credsV
  have secure : v.launch.secure = l.secure := by
    change (v.task.credentials.uid != v.task.credentials.euid ||
      v.task.credentials.gid != v.task.credentials.egid) = l.secure
    rw [uid, euid, gid, egid]
    subst deployment
    rfl
  obtain ⟨sig, hw, hw2, rs, ra, gap, maxMap, overcommit, memory, pku⟩ :=
    (exec_config inv growth holds).agree deployment
  have lay : Loader.layout Llama2c.Deploy.program Llama2c.input l v.choice =
      Loader.layout Llama2c.Deploy.program Llama2c.input v.launch v.choice :=
    layout_congr sig.symm hw.symm hw2.symm rs.symm ra.symm uid.symm euid.symm gid.symm egid.symm
      secure.symm limits.symm
  have base : Loader.failure Llama2c.Deploy.program Llama2c.input v.launch v.choice = none := by
    have accepted := holds.accepted
    have noInterp : v.interpreter = none :=
      holds.noInterpreter (by rw [program, LinuxLemmas.Execve.program_static]; rfl)
    rw [noInterp] at accepted
    change Loader.failure v.executable v.input v.launch v.choice = none at accepted
    rw [program, input] at accepted
    exact accepted
  -- The kernel's launch passes `inheritedFailure`, so its RLIMIT_CPU (PID 1's, which
  -- `Llama2c.limits` keeps) is unlimited.
  have cpu : ProvableZdr.Spec.Llama2c.CpuUnlimited lim := by
    have launchOk : (Loader.layout Llama2c.Deploy.program Llama2c.input v.launch v.choice).launchFailure
        Llama2c.Deploy.program Llama2c.input v.launch = none := by
      cases h : (Loader.layout Llama2c.Deploy.program Llama2c.input v.launch v.choice).launchFailure
          Llama2c.Deploy.program Llama2c.input v.launch with
      | none => rfl
      | some r => simp [LinuxUser.Loader.failure, LinuxUser.Loader.Layout.failure, h] at base
    have cpuV := LinuxLemmas.cpuUnlimited_of_inheritedFailure (LinuxLemmas.inheritedFailure_of_launchFailure launchOk)
    have same : v.launch.inherited.limits = v.process.limits := rfl
    rw [same, limits] at cpuV
    subst deployment
    change ProvableZdr.Spec.Llama2c.CpuUnlimited (ProvableZdr.Spec.Llama2c.limits lim) at cpuV
    have keep : (ProvableZdr.Spec.Llama2c.limits lim).get? RLIMIT_CPU = lim.get? RLIMIT_CPU := by
      simp only [ProvableZdr.Spec.Llama2c.limits, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
        RLIMIT_CPU, RLIMIT_STACK, RLIMIT_CORE, RLIMIT_NOFILE, RLIMIT_AS, RLIMIT_DATA]
      rfl
    intro c hit
    exact cpuV c (keep.trans hit)
  obtain ⟨caps, ambient, ambient'⟩ := deployment_caps deployment
  exact {
    path := stable.2.2 v.kernel held v.space v.allocation v.path holds.space holds.copied
    input
    program
    quiet := by rw [same]; exact quiet
    creds := (fresh_credentials holds).trans credsV
    limits
    secure
    layout := lay.symm
    accepted := failure_congr lay base (deployment_host deployment) (deployment_inherited cpu deployment)
      caps ambient ambient' limits.symm secure.symm maxMap.symm overcommit.symm memory.symm pku.symm
      gap.symm (deployment_segments v.choice deployment) }

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
