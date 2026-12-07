import ProvableZdr.Gate.Contracts.Launch.ExecReply
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecRead
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecLookup

/-!
# `CommittedImage` from the committing run of `execve`

`committedImage` builds the `CommittedImage` of `GateContract.exec_launch_state.imageEvidence`
from the record `ExecRead` of the committing run and the facts `ImageFacts` that identify its
values with the stated deployment `l`. The facts are hypotheses: they are the child's state at the
exec (path, strings, credentials, limits) and the loader's agreement between the
launch record the kernel builds and `l`.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk Execs Released

/-! ### The release keeps the selected task -/

private structure Selected (base g : KernelData) : Prop where
  current : g.current = base.current
  free : VM.NoKvm g
  socks : OnlyVsockSockets g

private theorem selectedPure {base k : KernelData} (fd : OpenFileId) (h : Selected base k) :
    Selected base (k.releaseOpenFile fd) := by
  have kept := KernelFrame.release_file_pure k fd h.free h.socks
  exact ⟨(Quiet.releaseOpenFile_quiet k fd).current.trans h.current, kept.free, kept.sockets⟩

private theorem selectedRules (k : KernelData) : KernelFrame.ReleaseRules k (Selected k) := by
  constructor
  · intro g h id f
    exact ⟨h.current, ⟨h.free.files, h.free.vms⟩, h.socks⟩
  · intro g h time last eq
    rcases eq with rfl | rfl
    · exact ⟨h.current, ⟨h.free.files, h.free.vms⟩, h.socks⟩
    · exact ⟨h.current, ⟨h.free.files, h.free.vms⟩, h.socks⟩
  · rintro g fd h ⟨next, events⟩ one
    obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok one
    exact selectedPure fd h
  · rintro g fd h ⟨next, events⟩ one
    obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok one
    exact selectedPure fd h
  · intro g h t sp ft fs _ _ _
    exact ⟨h.current, ⟨h.free.files, h.free.vms⟩, h.socks⟩

/-- The release of a departed task's resources keeps the selected task. -/
theorem release_current {k u : KernelData} {task es} (free : VM.NoKvm k)
    (sockets : OnlyVsockSockets k) (ran : k.releaseDepartedE [task] = .ok (u, es)) :
    u.current = k.current :=
  (KernelFrame.release_fold (selectedRules k) ⟨rfl, free, sockets⟩ ran).current

/-- The stack limit a launch keeps depends only on its inherited limits and on `secure`. -/
theorem keptLimits_of {a l : Loader.Launch} {limit : ResourceLimit}
    (limits : a.inherited.limits = l.inherited.limits) (secure : a.secure = l.secure)
    (kept : a.keptStackLimit.toOption = some limit) :
    l.keptLimits = l.inherited.limits.insert RLIMIT_STACK limit := by
  have same : a.keptStackLimit = l.keptStackLimit := by
    simp only [Loader.Launch.keptStackLimit, Loader.Launch.execStackLimit, Loader.Launch.stackLimit,
      Loader.Launch.stackLimit?, limits, secure]
  unfold Loader.Launch.keptLimits
  rw [← same, kept]

namespace ExecRead

/-- The caller is selected after the commit. -/
theorem Holds.selected {v : ExecRead} {raw tid ip sp u} (h : v.Holds raw tid ip sp u) :
    u.current = some tid :=
  (release_current h.free h.sockets h.released).trans (h.builtCurrent.trans h.midCurrent)

/-- The caller's group after the commit. -/
theorem Holds.group {v : ExecRead} {raw tid ip sp u} (h : v.Holds raw tid ip sp u) :
    u.process? v.fresh.process = some v.group := by
  have rel := KernelFrame.release_spaces h.free h.sockets h.released
  have same : v.fresh.process = v.task.process := by rw [h.fresh]; rfl
  letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
  rw [same]
  simp only [KernelData.process?, rel.groups, h.processes, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq, ite_true]

/-- The cleanup before the commit keeps the group's limits. -/
theorem Holds.proc_limits {v : ExecRead} {raw tid ip sp u} (h : v.Holds raw tid ip sp u) :
    v.proc.limits = v.process.limits := by
  have atSource : v.kernel.process? v.task.process = some v.process := by
    have p := h.process
    simpa only [KernelData.currentProcess?, KernelData.currentTask?, h.current, Option.bind_some,
      h.found] using p
  have procs : v.mid.processes = v.kernel.processes.modify v.task.process
      (fun p => { p with exitedLeader := none, signalTarget := none }) := h.midProcesses
  have mid := h.midProcess
  rw [KernelData.process?, procs] at mid
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify_self] at mid
  have src : v.kernel.processes[v.task.process]? = some v.process := by
    simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using atSource
  rw [src] at mid
  have eq : _ = v.proc := Option.some.inj mid
  exact (congrArg Process.limits eq).symm

/-- Every byte the image maps reads after the release as the image built it. -/
theorem Holds.bytes {v : ExecRead} {raw tid ip sp u} (h : v.Holds raw tid ip sp u) :
    ∀ addr m pg off, v.image.space.resolve addr = some (m, pg, off) →
      u.backing.read pg off = v.image.backing.read pg off := by
  intro addr m pg off resolved
  have kept := KernelFrame.release_referenced_bytes h.free h.sockets h.released
  unfold AddressSpace.resolve at resolved
  cases mapped : v.image.space.mappingAt? addr with
  | none => simp [mapped] at resolved
  | some m' =>
    cases back : m'.backing with
    | none => simp [mapped, back] at resolved
    | some pb =>
      simp only [mapped, Option.bind_some, back, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at resolved
      obtain ⟨rfl, rfl, rfl⟩ := resolved
      rw [kept pb (KernelFrame.ReferencedPage.of_mapping h.installed.2 mapped back) _
        (Nat.mod_lt _ (by decide)), h.backing]

end ExecRead

/-- Facts (a) to (f): the committing run `v` is the exec of the stated deployment `l`. -/
structure ImageFacts (v : ExecRead) (l : Loader.Launch) : Prop where
  /-- (a) The path is `/engine`. -/
  path : v.path = enginePath
  /-- (b) The strings are the release's argument vector and an empty environment. -/
  input : v.input = Llama2c.input
  /-- (e) Inode 4 decodes to the deployed program. -/
  program : v.executable = Llama2c.Deploy.program
  /-- (c) The caller has no signal to take, and its credentials after the exec are `l`'s. -/
  quiet : v.task.signalPending = false
  creds : v.fresh.credentials = l.credentials
  /-- (d) The group's limits are `l`'s, and neither launch is a secure exec. -/
  limits : v.process.limits = l.inherited.limits
  secure : v.launch.secure = l.secure
  /-- (f) The launch record the kernel builds lays the program out as `l` does, and `l` accepts
  the kernel's choices. -/
  layout : Loader.layout Llama2c.Deploy.program Llama2c.input v.launch v.choice =
    Loader.layout Llama2c.Deploy.program Llama2c.input l v.choice
  accepted : Loader.failure Llama2c.Deploy.program Llama2c.input l v.choice = none

/-- The deployed engine runs without an interpreter: its ELF has no `PT_INTERP`. -/
theorem ImageFacts.noInterpreter {v : ExecRead} {l : Loader.Launch} (facts : ImageFacts v l)
    {raw tid ip sp u} (holds : v.Holds raw tid ip sp u) : v.interpreter = none :=
  holds.noInterpreter (by rw [facts.program, LinuxLemmas.Execve.program_static]; rfl)

/-- The engine's entry point fits in 64 bits: its ELF is not `ET_DYN`, so it has no bias. -/
theorem entry_lt (ch : Loader.Choice) :
    Llama2c.Deploy.program.entry + Loader.bias Llama2c.Deploy.program ch < 2 ^ 64 := by
  rw [VM.bias_eq_zero (by decide +kernel : Llama2c.Deploy.program.type ≠ Loader.ET_DYN) ch,
    Nat.add_zero]
  decide +kernel

/-- The layout and the image of the committing run are the deployment's, the image over the
backing store that the caller's cleanup left. -/
theorem image_eq {h s w} (inv : Invariant installed h s w) {v : ExecRead}
    {raw tid ip sp u} {l : Loader.Launch} (tree : v.kernel.fileSystem = s.external.fileSystem)
    (holds : v.Holds raw tid ip sp u) (facts : ImageFacts v l) :
    v.layout = Loader.layout Llama2c.Deploy.program Llama2c.input l v.choice ∧
      v.image = (Loader.layout Llama2c.Deploy.program Llama2c.input l v.choice).image
        Llama2c.Deploy.program Llama2c.input v.choice v.mid.backing (some 4) none := by
  have opened := holds.opened
  rw [facts.path] at opened
  have file4 : v.file.file = 4 :=
    open_engine inv (holds.openingFiles.trans tree) opened
  have layoutEq : v.layout = Loader.layout Llama2c.Deploy.program Llama2c.input l v.choice := by
    unfold ExecRead.layout
    rw [facts.program, facts.input]
    exact facts.layout
  refine ⟨layoutEq, ?_⟩
  unfold ExecRead.image
  rw [layoutEq, facts.program, facts.input, file4, facts.noInterpreter holds]

/-- The committing run of the facts' deployment commits its image. -/
theorem committedImage {h s w} (inv : Invariant installed h s w) {v : ExecRead} {raw tid ip sp}
    {r : Syscalls.Result} {l : Loader.Launch}
    (tree : v.kernel.fileSystem = s.external.fileSystem) (out : r.outcome = .executes ip sp)
    (holds : v.Holds raw tid ip sp r.kernel) (facts : ImageFacts v l) :
    CommittedImage r tid l v.choice v.mid.backing v.fresh v.group := by
  obtain ⟨layoutEq, imageEq⟩ := image_eq inv tree holds facts
  refine ⟨by rw [← facts.program]; exact holds.possible, facts.accepted, ?_, holds.selected,
    holds.installed.1, holds.group, ?_, ?_, facts.creds, ?_, ?_, ?_⟩
  · rw [out, holds.entry, holds.stack, layoutEq, facts.noInterpreter holds, facts.program,
      LinuxLemmas.entryPoint_none, Nat.mod_eq_of_lt (entry_lt v.choice)]
  · rw [holds.fresh]; exact facts.quiet
  · rw [holds.fresh]; rfl
  · rw [holds.limits, holds.proc_limits,
      keptLimits_of (a := v.launch) facts.limits facts.secure holds.stackLimit, ← facts.limits]
  · rw [← imageEq]; exact holds.installed.2
  · intro built addr m pg off resolved
    have read := holds.bytes addr m pg off (by rw [imageEq]; exact resolved)
    rw [imageEq] at read
    exact read

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
