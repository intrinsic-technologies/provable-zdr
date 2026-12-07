import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Advance
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.CommitStep
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.EngineFileSource
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReadCredentials
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.LoaderChecks
import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateLive
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOthersProof
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.Path

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.ExecIsolation

/-- A fixed saved syscall has only one entry, independently of the proof
of task presence or selection used to obtain its pending-call reference. -/
private theorem sameEntry {k : KernelData} {tid} (a b : KernelData.PendingSyscall k tid) :
    a.entry = b.entry := by
  obtain ⟨_,ha,pa⟩ := pendingSyscall_lookup a
  obtain ⟨_,hb,pb⟩ := pendingSyscall_lookup b
  rw [Option.some.inj (ha.symm.trans hb)] at pa
  exact Task.Phase.syscall.inj (pa.symm.trans pb)

/-- The loader layout and verdict use the configuration carried by the source history.
This is the loader calculation of `ExecIsolation.imageFacts_of` with that configuration. -/
private theorem imageAtRead {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) {tid : Tid}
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
  have atSource : ConfigAt s := SourceFacts.carried (X := fun _ s => ConfigAt s)
    (fun _ loaded => ConfigAt.boot loaded)
    (fun prior facts old edge c found =>
      old c (by rwa [Sub.KfFields.HostSettings.step prior facts.machine edge] at found)) inv src
  have recorded := holds.configuration
  rw [growth.quiet.host] at recorded
  obtain ⟨sig, hw, hw2, rs, ra, gap, maxMap, overcommit, memory, pku⟩ :=
    (atSource _ recorded).agree deployment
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

open Sub.ChildExecPath Sub.SealSite.ChildGate in
/-- The real `execve` of the setup child never grows the stack, so the stable path predicate can
also fix the kernel the loader reads: every loader view it admits is the source kernel. -/
theorem execPathFixed {h s w} {tid : Tid} (call : KernelData.PendingSyscall s.external tid)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 59) :
    ∃ S, ExecPathStable s call S ∧ ∀ k, S k → k = s.external := by
  have mi := src.machine
  obtain ⟨pre,f,tail,p,cut,birth,live,walk⟩ := pending_walk inv mi src.extra.childTrack other call nr
  have frame := SetupFrame.along_of_exec inv src other forkSpill forkEngine
    CompleteNoGrowthProof.execNoGrowth outsideKept cut birth live walk
  have path := (frame.resolve_left (OutsideFrame.pending_inside mi other call nr)).path
  have saved := path.saved mi other call nr
  obtain ⟨S,start,_,literal⟩ :=
    Sub.ChildExecPath.stable_of_pending mi other call (saved.address call) saved.1
  refine ⟨fun k => S k ∧ k = s.external,⟨⟨start,rfl⟩,?_,?_⟩,fun _ held => held.2⟩
  · intro c id first count rem stack held failed _
    exact absurd failed
      (CompleteNoGrowthProof.execNoGrowth call src other path pending nr c id first count rem held.2)
  · intro k held space allocation name found copied
    exact (literal k held.1 space allocation name found copied).trans (by decide)

/-- `seedFactsOfReadFromSource` with the reader's facts asked only on the source kernel. The loader
view of the committed exec is the source kernel (`execPathFixed`); a view after an arbitrary growth
could see a zero page mapped over the argument vector. -/
theorem seedFactsOfReadFixed (read : Src.SeedReadFactsSrc) : SeedFacts := by
  intro h s w answers u es tid inv src accepted hit
  let e := Edge.mk s (.reply answers) u es
  obtain ⟨window,reader⟩ := read inv src accepted hit
  refine ⟨window,?_⟩
  intro b pre fork tail i req weights origin archive
  let l := Llama2c.deployment b.limits
    (Llama2c.Deploy.Admitted.root gateElf b.minor (weights.toList.drop Llama2c.hdrLen))
    (promptField req 0).toList (promptField req 512).toList
  obtain ⟨call,pending,number,other,_⟩ := ChildTrack.pending_at_exec src.machine hit
  obtain ⟨S,stable,fixed⟩ := execPathFixed call inv src other pending number
  have grow : ∀ (c : KernelData.PendingSyscall s.external tid) {ctx : Syscalls.Context}
      {id start count rem stack}, S ctx.kernel →
      (Syscalls.Execve.execute (Engine.syscallArguments c.entry.context)).run ctx =
        .error (.input (.grewStack id start count rem)) →
      ctx.kernel.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack →
      S (StackGrowth.grow ctx.kernel ⟨id⟩ start count stack.permissions stack.kind) := by
    intro c ctx id start count rem stack held failed bound
    rw [sameEntry c call] at failed
    exact stable.2.1 held failed bound
  have facts : ∀ (r : Syscalls.Result) (c : KernelData.PendingSyscall s.external tid) (v : ExecRead) (ip sp : Nat),
      s.external.pendingSyscall? tid = some c → Engine.syscallNumber c.entry.context = 59 →
      S v.kernel → KernelFrame.Grows s.external v.kernel → v.task = c.task →
      v.Holds (Engine.syscallArguments c.entry.context) tid ip sp r.kernel → ImageFacts v l := by
    intro r c v ip sp present nr held growth same observed
    cases Option.some.inj (present.symm.trans pending)
    obtain ⟨creds,input,limits⟩ := reader origin archive call v present nr (fixed _ held) same observed
    have pathRead := stable.2.2 v.kernel held v.space v.allocation v.path observed.space observed.copied
    have program := program_of inv src.machine (fun edge mem => (inv.edges edge mem).files) growth observed pathRead
    exact imageAtRead inv src stable rfl (KfSigkill.pending_quiet_src KfSigkill.pid1ResumeOthers inv src call other)
      creds held growth same observed input program limits
  obtain ⟨r,ch,prior,t,proc,image,done_,low,tree,high⟩ :=
    commit_image_core (exec := e) inv src.machine accepted hit stable.1 grow facts
  refine ⟨r,ch,prior,t,proc,image,done_,?_,high⟩
  intro size pages found i p page
  change u.external.fileSystem.contents.get? 7 = some (.known size pages) at found
  change u.external.fileSystem = s.external.fileSystem at tree
  rw [tree] at found
  exact Nat.lt_of_lt_of_le (src.machine.peerPages.2.files p
    (Quiet.Handlers.mem_pages_of_get found (Quiet.Handlers.mem_known_pages.mpr ⟨i,page⟩))) low

end ProvableZdr.Gate.Proof.Extra.EngineReplay
