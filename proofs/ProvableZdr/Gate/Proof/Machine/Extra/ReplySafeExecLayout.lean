import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecNative
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecPageFloor
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecGeometry

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Loader Sub.ExecIsolation

private abbrev exe := Llama2c.Deploy.program
private abbrev inp := Llama2c.input
private def Covered (result : Option Failure) : Prop := ∀ msg, result ≠ some (.unsupported msg)

private theorem findCovered (xs : List (Option Failure)) (covered : ∀ x ∈ xs, Covered x) :
    Covered (xs.findSome? id) := by
  intro msg hit
  obtain ⟨x,member,eq⟩ := List.exists_of_findSome?_eq_some hit
  exact covered x member msg eq

private theorem absent {x : Option Failure} (h : x = none) : Covered x := by
  rw [h]; intro _ eq; cases eq

private theorem skip {b f} (no : b = false) : Covered (failsIf b f) := by
  rw [no]; exact absent rfl

private theorem refused (b errno why) : Covered (failsIf b (.refused errno why)) := by
  intro _; cases b <;> intro eq <;> cases eq

private theorem killed (b why) : Covered (failsIf b (.killed why)) := by
  intro _; cases b <;> intro eq <;> cases eq

private theorem headerCovered (e : Executable) : Covered e.headerFailure := by
  unfold Executable.headerFailure
  apply findCovered
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  exact ⟨refused _ _ _,refused _ _ _,refused _ _ _⟩

private theorem limitsOk {l : Launch} {ch : Choice} (possible : ch.Possible exe) {seed : ResourceLimits}
    (limits : l.inherited.limits = Llama2c.limits seed) (maps : l.host.maxMapCount = (deployLaunch 0 []).host.maxMapCount)
    (over : l.host.overcommit = 1) : limitFailure exe l (layout exe inp l ch) none = none := by
  let ly := layout exe inp l ch
  have asLim : l.limit? RLIMIT_AS = some Llama2c.asLimit := by
    change ((l.inherited.limits.limit RLIMIT_AS).map _).toOption = _
    rw [limits]
    simp only [ResourceLimits.limit,Llama2c.limits,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,RLIMIT_DATA,RLIMIT_AS]
    rfl
  have dataLim : l.limit? RLIMIT_DATA = some Llama2c.dataLimit := by
    change ((l.inherited.limits.limit RLIMIT_DATA).map _).toOption = _
    rw [limits]
    simp only [ResourceLimits.limit,Llama2c.limits,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert_self]
    rfl
  have span : spanPages exe ≤ 100000 := by decide +kernel
  have room := (layoutBounds l possible).1
  change ly.top - ly.bottom ≤ 262144 at room
  have image : ¬ Llama2c.asLimit < imagePages exe ly * pageSize := by
    change ¬ 12884901888 < ((ly.top - ly.bottom) / 4096 + spanPages exe) * 4096
    omega
  have dataRoom : ¬ Llama2c.dataLimit < dataPages exe * pageSize := by decide +kernel
  have mapRoom : ¬ (deployLaunch 0 []).host.maxMapCount < 3 * exe.loads.length + 1 := by decide +kernel
  change limitFailure exe l ly none = none
  -- lean-x86: without an interpreter, its pages, data and mappings count zero.
  simp only [limitFailure,Option.map,Option.getD,Option.elim,Nat.add_zero,asLim,dataLim,maps,over,
    Option.any_some,image,dataRoom,mapRoom,decide_false,Nat.one_ne_zero,false_and]
  rfl

/-- The launch's `RLIMIT_AS` row is `Llama2c.asLimit`. -/
private theorem copyLimit {l : Launch} {seed : ResourceLimits}
    (limits : l.inherited.limits = Llama2c.limits seed) : l.limit? RLIMIT_AS = some Llama2c.asLimit := by
  change ((l.inherited.limits.limit RLIMIT_AS).map _).toOption = _
  rw [limits]
  simp only [ResourceLimits.limit,Llama2c.limits,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,RLIMIT_DATA,RLIMIT_AS]
  rfl

/-- A copy of at most a page of strings grows the temporary stack by at most 8200 pages. -/
private theorem copyFits {n : Nat} (le : n ≤ 4096) :
    ¬ Llama2c.asLimit < (pageAlign (n + 8) / pageSize + 1) * pageSize := by
  have ps : pageSize = 4096 := rfl
  have alignLe : pageAlign (n + 8) ≤ n + 8 + pageSize - 1 := Nat.div_mul_le_self _ _
  have divLe : pageAlign (n + 8) / pageSize ≤ pageAlign (n + 8) := Nat.div_le_self _ _
  have pagesLe : pageAlign (n + 8) / pageSize + 1 ≤ 8200 := by omega
  have mulLe : (pageAlign (n + 8) / pageSize + 1) * pageSize ≤ 8200 * 4096 :=
    Nat.mul_le_mul pagesLe (Nat.le_of_eq ps)
  have top : 8200 * 4096 ≤ Llama2c.asLimit := by decide
  exact Nat.not_lt.mpr (Nat.le_trans mulLe top)

/-- With `RLIMIT_AS = Llama2c.asLimit` and overcommit 1, copying at most a page of strings never
fails growing the temporary stack (`get_arg_page`). -/
private theorem copyOk {l : Launch} {seed : ResourceLimits}
    (limits : l.inherited.limits = Llama2c.limits seed) (over : l.host.overcommit = 1)
    {n : Nat} (le : n ≤ 4096) : argumentCopyMayFail l n = false := by
  have asLim := copyLimit limits
  have fits := copyFits le
  -- `rw [Option.any_some]`, not `simp` or defeq: either leaves the kernel to unfold `Option.any`
  -- against `decide (asLimit < k * 4096)`, which recurses through `Nat.mul` (deep recursion).
  rw [argumentCopyMayFail,asLim,over,Option.any_some]
  exact Bool.or_eq_false_iff.mpr ⟨decide_eq_false fits,rfl⟩

private theorem noOverlap {l : Launch} {ch : Choice} (possible : ch.Possible exe)
    (gap : l.stackGuardGap = 1048576) :
    (exe.loads.any fun seg => let (start,finish) := (seg.shift (bias exe ch)).pages
      decide (start < finish ∧ start < (layout exe inp l ch).top ∧ (layout exe inp l ch).bottom < finish + l.stackGuardGap)) = false := by
  have static : exe.type ≠ ET_DYN := by decide +kernel
  rw [VM.bias_eq_zero static ch,gap]
  have «ends» : ∀ seg ∈ exe.loads, (seg.shift 0).pages.2 + 1048576 ≤ 2^40 := by decide +kernel
  have high := (layoutBounds l possible).2
  apply List.any_eq_false.mpr
  intro seg mem
  intro selected
  have exceeds := of_decide_eq_true selected
  exact (Nat.not_lt_of_ge (Nat.le_trans («ends» seg mem) high)) exceeds.2.2

/-- Every layout the packet can select has a modeled outcome. Header refusals
and fatal mapping failures can be passed to the native return/commit proof. -/
theorem layoutCoveredOf {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (ids : Dropped call.task.credentials)
    (rows : ∀ p, s.external.currentProcess? = some p → ∃ seed, p.limits = Llama2c.limits seed) :
    LayoutCovered s.external call.task := by
  intro minor proc valid _ current
  -- The argument-copy conjunct: the launch's `RLIMIT_AS` and overcommit admit every copy of at
  -- most a page.
  refine ⟨fun ch possible => ?_,fun n le => ?_⟩
  rotate_left
  · obtain ⟨seed,tab⟩ := rows proc current
    exact copyOk (l := execLaunch s.external (loaderConfig minor) call.task proc) tab rfl le
  let l := execLaunch s.external (loaderConfig minor) call.task proc
  let ly := layout exe inp l ch
  obtain ⟨seed,tab⟩ := rows proc current
  have limits : l.inherited.limits = Llama2c.limits seed := tab
  obtain ⟨sel,found,_⟩ := pendingSyscall_lookup call
  have present : s.external.process? call.task.process = some proc := by
    simpa only [KernelData.currentProcess?,KernelData.currentTask?,sel,Option.bind_some,found] using current
  have complete : l.inherited.limits.isComplete = true := ProcessLimits.of_source inv src _ _ present
  have stack : l.stackLimit? = some deployStackLimit := by
    change ((l.inherited.limits.limit RLIMIT_STACK).map _).toOption = _
    rw [limits]
    simp only [ResourceLimits.limit,Llama2c.limits,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      RLIMIT_STACK,RLIMIT_DATA,RLIMIT_NOFILE,RLIMIT_AS,RLIMIT_CORE]
    rfl
  have raw : l.rawio = false := by
    change call.task.credentials.capabilities.bits.getLsbD Capability.sysRawio.val = false
    rw [ids.2.2.1]; rfl
  have eff : l.credentials.capabilities.bits = 0 := by
    change (Capabilities.empty.set Capability.sysRawio l.rawio).bits = 0
    rw [raw]; decide +kernel
  have caps : l.credentials.capabilities.subset l.credentials.permittedCapabilities = true := by
    simp [Capabilities.subset,eff]
  have amb : l.credentials.ambientCapabilities.subset l.credentials.permittedCapabilities = true ∧
      l.credentials.ambientCapabilities.subset l.credentials.inheritableCapabilities = true := by
    have none_ : l.credentials.ambientCapabilities.bits = 0 := rfl
    simp [Capabilities.subset,none_]
  have static : exe.type ≠ ET_DYN := by decide +kernel
  have segs : exe.loads.findSome? (segmentFailure exe l (bias exe ch)) = none := by
    rw [VM.bias_eq_zero static ch]
    have fn : segmentFailure exe l 0 = segmentFailure exe (deployLaunch 0 []) 0 := by
      funext seg
      simp only [segmentFailure,raw,show l.dacMmapMinAddr = (deployLaunch 0 []).dacMmapMinAddr from rfl]
      rfl
    rw [fn]
    decide +kernel
  -- lean-x86: `Layout.failure` runs the launch checks, then the image checks with the
  -- interpreter the loader opened (none for this static executable).
  have launchCovered : Covered (ly.launchFailure exe inp l) := by
    unfold Layout.launchFailure
    apply findCovered
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    refine ⟨skip (by decide +kernel),absent (hostAccepted valid),absent (inheritedAt inv src minor call.task proc present),
      skip (by rw [caps]; rfl),skip (by rw [amb.1,amb.2]; rfl),skip (by rw [stack]; rfl),
      skip (by rw [complete]; rfl),absent (limitsOk possible limits rfl rfl),?_,refused _ _ _,refused _ _ _,
      refused _ _ _,headerCovered _⟩
    change Covered (failsIf ((inp.execfn :: inp.envp ++ Llama2c.releaseArgv).any (·.contains 0)) _)
    exact skip (by decide +kernel)
  have interp : exe.interpreterHeader.isSome = false := by decide +kernel
  have pie : exe.isPie = false := by decide +kernel
  have imageCovered : Covered (ly.imageFailure exe l ch none) := by
    unfold Layout.imageFailure
    apply findCovered
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    refine ⟨skip (by decide +kernel),skip (by decide +kernel),
      skip (by change (l.host.pku && _) = false; first | (cases l.host.pku <;> decide +kernel) | rfl),
      absent (by rw [interp]; rfl),skip (by decide +kernel),killed _ _,absent (by rw [pie]; rfl),absent rfl,
      absent segs,killed _ _,absent rfl,killed _ _,killed _ _,skip (noOverlap possible rfl)⟩
  change Covered (ly.failure exe inp l ch none)
  unfold Layout.failure
  split
  next reason early =>
    rw [← early]
    exact launchCovered
  next => exact imageCovered

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
