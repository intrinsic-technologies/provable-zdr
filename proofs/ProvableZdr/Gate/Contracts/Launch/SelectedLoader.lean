import ProvableZdr.Llama2c.Deploy.Admitted
import ProvableZdr.Gate.Contracts.Launch.Layout
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.LinuxLemmas.Loader

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate Spec.Llama2c Spec.Llama2c LinuxUser LinuxUser.Loader LinuxUserPrelude LinuxUserProofs.VM

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem low_of_strings (top : Nat) (strings : List (List UInt8)) :
    (placeDown top strings).2 = top - (strings.map (fun s => s.length + 1)).sum := by
  induction strings with
  | nil => rfl
  | cons s rest ih =>
    simp only [placeDown, List.foldr_cons] at ih ⊢
    generalize eq : List.foldr _ _ rest = placed at ih ⊢
    cases placed
    simp_all [Nat.sub_sub, Nat.add_comm]

private theorem deploy_stack_limit (lim root sys user) :
    (deployment lim root sys user).execStackLimit = deployStackLimit := by
  change (((ResourceLimits.limit (limits lim) RLIMIT_STACK).map _).toOption.getD 0) = _
  simp only [ResourceLimits.limit, limits, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
    RLIMIT_STACK, RLIMIT_DATA, RLIMIT_NOFILE, RLIMIT_AS, RLIMIT_CORE]
  rfl

private theorem large_top {top : Nat} (floor : 140737488351232 - top ≤ 17179873280) : 150000 ≤ top := by omega

private theorem stack_arithmetic (top align bottom : Nat) (large : 150000 ≤ top)
    (shift : align < 8192) (space : bottom ≤ top - 131072) :
    let wordBase := (top - 16 - 39 - align) / 16 * 16
    let pointer := (wordBase - 7 - 16 - 352 - 120) / 16 * 16
    bottom + 65536 ≤ pointer ∧ pointer < top := by
  dsimp only
  omega

/-- The released argv fits above a 64 KiB writable engine stack for every
stack address, alignment and random vector accepted by the runtime exec. -/
private theorem stack_geometry {program : Executable} {ch : Choice} (possible : ch.Possible program)
    (lim root sys user) :
    let lay := layout program input (deployment lim root sys user) ch
    lay.bottom + engineStackBytes ≤ lay.stackPointer ∧ lay.stackPointer < lay.top ∧
      lay.top ≤ AddressSpace.userAddressLimit := by
  let lay := layout program input (deployment lim root sys user) ch
  change lay.bottom + engineStackBytes ≤ lay.stackPointer ∧ lay.stackPointer < ch.stackTop ∧ _
  have argc : releaseArgv.length = 12 := by decide
  have arglen : (releaseArgv.map (fun s => s.length + 1)).sum = 39 := by decide +kernel
  have low : lay.low = ch.stackTop - 16 - 39 := by
    change (placeDown (ch.stackTop - 8 - (input.execfn.length + 1)) releaseArgv).2 = _
    rw [low_of_strings, arglen, show input.execfn.length = 7 by decide +kernel]
    omega
  have rsp : lay.stackPointer = (((lay.low - ch.stackAlign) / 16 * 16 - 7 - 16 - 352 - 120) / 16) * 16 := by
    change (((lay.low - ch.stackAlign) / 16 * 16 - (platformName.length + 1) - ch.random.length - 8 * 44 - 8 * ((releaseArgv.length + 1) + 1 + 1)) / 16) * 16 = _
    rw [possible.random, argc, show platformName.length = 6 by decide +kernel]
  have scale := deploy_stack_limit lim root sys user
  have bound : lay.bottom ≤ ch.stackTop - min (deployStackLimit / pageSize * pageSize)
      (ch.stackTop - pageStart lay.low + stackExpand) := by
    exact Nat.le_trans (Nat.min_le_left ..) (by
      change min (ch.stackTop - min ((deployment lim root sys user).execStackLimit / pageSize * pageSize) _) _ ≤ _
      rw [scale]
      exact Nat.min_le_left ..)
  have floor := possible.stackRange
  change 140737488351232 - ch.stackTop ≤ 17179873280 at floor
  have ceiling := possible.stackBelow
  change ch.stackTop ≤ 140737488351232 at ceiling
  change lay.bottom + 65536 ≤ _ ∧ _ ∧ ch.stackTop ≤ 140737488351232
  change lay.bottom ≤ ch.stackTop - min 16777216 (ch.stackTop - pageStart lay.low + 131072) at bound
  have space : lay.bottom ≤ ch.stackTop - 131072 :=
    Nat.le_trans bound (Nat.sub_le_sub_left (Nat.le_min.mpr ⟨by decide, Nat.le_add_left ..⟩) _)
  have arith := stack_arithmetic _ _ _ (large_top floor) possible.align space
  exact ⟨rsp ▸ low ▸ arith.1, rsp ▸ low ▸ arith.2, ceiling⟩

private theorem stack_at_exec {program : Executable} {ch : Choice} {lim root sys user tid s}
    (possible : ch.Possible program)
    (loaded : load P program input (deployment lim root sys user) ch tid = .ok s)
    (static : program.interpreterHeader = none) :
    StackRoom s engineStackBytes := by
  obtain eq := load_ok_eq_build loaded static
  subst s
  let launch := deployment lim root sys user
  let s := build P program input launch ch tid none
  let sp := (layout program input launch ch).stackPointer
  obtain ⟨space, spaceAt, mapped⟩ := stack_mapped possible loaded static
  obtain ⟨task, taskAt, _, spaceId, _⟩ := build_task program input launch ch tid none
  obtain ⟨room, below, ceiling⟩ := stack_geometry possible lim root sys user
  change (layout program input launch ch).bottom + engineStackBytes ≤ sp at room
  change sp < (layout program input launch ch).top at below
  have fit : sp < 2^64 := Nat.lt_of_lt_of_le below (Nat.le_trans ceiling (by decide))
  have rsp : (Machine.ThreadContext.capture s).get .rsp = BitVec.ofNat 64 sp := rfl
  change StackRoom s engineStackBytes
  unfold StackRoom
  rw [rsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  refine ⟨by omega, Nat.le_trans (Nat.le_of_lt below) ceiling, space, ?_, ?_⟩
  · change (s.external.current.bind (fun id => (s.external.task? id).bind (fun t => s.external.space? t.space))) = some space
    have cur : s.external.current = some tid := rfl
    change s.external.task? tid = some task at taskAt
    change s.external.space? ⟨0⟩ = some space at spaceAt
    simp [cur,taskAt,spaceId,spaceAt]
  · intro off bound
    have lo : (layout program input launch ch).bottom ≤ sp - engineStackBytes + off := by omega
    have hi : sp - engineStackBytes + off < (layout program input launch ch).top := by omega
    obtain ⟨m, atAddr, perm, down, page, held, allocated⟩ := mapped _ lo hi
    exact ⟨m, atAddr, down, by rw [perm]; rfl, by simpa [held, BackingStore.allocated] using allocated⟩

private theorem build_descriptors (program : Executable) (l : Launch) (ch : Choice) (tid : Tid) :
    let s := build P program input l ch tid none
    ∃ task table, s.external.task? tid = some task ∧ s.external.fileTable? task.fileTable = some table ∧
      table.descriptors.toList = (closeOnExec l.inherited).1.descriptors.toList ∧
      min nofileLimit table.minCapacity = min nofileLimit (closeOnExec l.inherited).1.minCapacity := by
  obtain ⟨task, ht, _⟩ := build_task program input l ch tid none
  refine ⟨task, (closeOnExec l.inherited).1, ht, ?_, rfl, rfl⟩
  change ((∅ : Std.TreeMap Tid Task).insert tid _).get? tid = some task at ht
  simp [Std.TreeMap.get?_eq_getElem?] at ht
  subst task
  rfl

private theorem input_pipe_valid {sys user} (hs : promptOk sys) (hu : promptOk user) :
    ({buffers := [⟨0, stdin sys user⟩]} : Pipe).valid = true := by
  have hs' : sys.length ≤ 510 := hs.1
  have hu' : user.length ≤ 510 := hu.1
  simp [Pipe.valid, stdin, Pipe.maxCachedPages, Pipe.slots, Pipe.pageSize, Pipe.openDescriptionLimit,
    BackingStore.pageSize, List.isEmpty_eq_false_iff]
  omega

section
attribute [local irreducible] Spec.Gate.engineElf Llama2c.Deploy.program

/-- Instantiate the isolated launch at the actual successful loader choice.
The deployment witness provides the inherited descriptors and queues for
these inputs. Stack pages and file contents are proved for the selected image. -/
theorem launch_for_loaded {gate : Prelude.Bytes.Chunked} {minor lim body sys user tid loaded}
    (accepted : LoadedWith P engineElf input (deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user) loaded tid)
    {witness} (reference : LaunchFor engineElf witness tid
      (deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user) lim body sys user soloPorts) :
    LaunchFor engineElf loaded tid (deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user)
      lim body sys user soloPorts := by
  obtain ⟨exe,ch,parsed,possible,ran⟩ := accepted
  have static := LinuxLemmas.engineElf_static exe parsed
  have state := load_ok_eq_build ran static
  subst loaded
  let l := deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user
  refine {
    loaded := ⟨exe,ch,parsed,possible,ran⟩
    child := reference.child
    ids := reference.ids
    resourceLimits := reference.resourceLimits
    stack := stack_at_exec possible ran static
    distinct := reference.distinct
    fds := reference.fds
    descriptorView := build_descriptors exe l ch tid
    inputFd := reference.inputFd
    outputFd := reference.outputFd
    queues := ?_
    prompts := reference.prompts
    files := Llama2c.Deploy.Admitted.files gate minor body lim sys user exe ch tid
    bodyOk := reference.bodyOk }
  refine ⟨{buffers := [⟨0, stdin sys user⟩]}, {externalReaders := 1}, rfl,
    input_pipe_valid reference.prompts.1 reference.prompts.2, ?_, rfl, rfl, rfl, rfl, rfl⟩
  change stdin sys user ++ [] = stdin sys user
  exact List.append_nil _

end

set_option quotPrecheck false
expose_eqn LinuxUser.FileSystem.Resolve LinuxUser.FileSystem.walk as exec_walk_eq

/-- Resolving the standalone launch's /engine always identifies boot inode 4.
The backing store and checkpoint payload can have arbitrary sizes. -/
private theorem engine_inode (gate : Prelude.Bytes.Chunked) (minor lim body sys user) :
    let l := deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user
    l.inherited.fileSystem.resolve l.inherited.fsContext l.credentials input.execfn .follow =
      .found 4 (Spec.Gate.metadata .regular 0o555) := by
  intro l
  obtain ⟨dir, hd, entry⟩ : ∃ dir, l.inherited.fileSystem.directories.get? 0 = some dir ∧
      dir.entries.get? "engine".toUTF8.toList = some (.known 4) := ⟨_, rfl, by rfl'⟩
  exact (privconst% ProvableZdr.Llama2c.Deploy.Admitted ProvableZdr.Llama2c.Deploy.Admitted.resolve_engine)
    rfl hd rfl rfl rfl rfl rfl rfl rfl rfl rfl entry _ _

/-- Postconditions of a successful runtime exec at the selected edge. The
mapping uses the pre-install backing store, so unrelated parent allocations
do not have to match the standalone loader. -/
structure InstalledEngine (s : KernelState) (tid : Tid) (l : Launch) (ch : Choice)
    (prior : BackingStore) (t : LinuxUser.Task) (p : Process) : Prop where
  possible : ch.Possible Llama2c.Deploy.program
  accepted : Loader.failure Llama2c.Deploy.program input l ch none = none
  task : s.external.task? tid = some t
  process : s.external.process? t.process = some p
  creds : t.credentials = l.credentials
  limits : p.limits = l.keptLimits
  cpu : Machine.ThreadContext.capture s = buildContext Llama2c.Deploy.program input l ch none
  space : s.external.space? t.space = some
    ((layout Llama2c.Deploy.program input l ch).image Llama2c.Deploy.program input ch prior (some 4) none).space
  backing : let built := (layout Llama2c.Deploy.program input l ch).image Llama2c.Deploy.program input ch prior (some 4) none
    ∀ addr m page off, built.space.resolve addr = some (m,page,off) →
      s.external.backing.read page off = built.backing.read page off

theorem InstalledEngine.launch {gate minor lim body sys user tid joint ch prior t proc witness}
    (reference : LaunchFor engineElf witness tid (deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user)
      lim body sys user soloPorts)
    (elf : InstalledEngine joint tid (deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user) ch prior t proc) :
    let l := deployment lim (Llama2c.Deploy.Admitted.root gate minor body) sys user
    ∃ loaded, LaunchFor engineElf loaded tid l lim body sys user soloPorts ∧ LaunchView joint loaded tid := by
  intro l
  let exe := Llama2c.Deploy.program
  let loaded := build P exe input l ch tid none
  obtain ⟨lo,hi,_⟩ := reference.child
  have ran : load P exe input l ch tid = .ok loaded :=
    load_of_checks (show ¬(tid.val = 0 ∨ tid.val ≥ pidMaxLimit) by omega)
      (Option.isNone_iff_eq_none.mpr (LinuxLemmas.engineElf_static _ Llama2c.Deploy.read_engine)) elf.accepted
      ((privconst% ProvableZdr.Llama2c.Deploy.Admitted ProvableZdr.Llama2c.Deploy.Admitted.main_tail)
        gate minor lim body sys user)
  have accepted : LoadedWith P engineElf input l loaded tid :=
    ⟨exe,ch,Llama2c.Deploy.read_engine,elf.possible,ran⟩
  refine ⟨loaded,launch_for_loaded accepted reference,?_⟩
  have resolved := engine_inode gate minor lim body sys user
  apply exec_layout_view (prior := prior) (file := some 4) _ elf.task elf.process elf.creds elf.limits
    elf.cpu elf.space elf.backing
  change (layout exe input l ch).image exe input ch l.inherited.backing
    (match l.inherited.fileSystem.resolve l.inherited.fsContext l.credentials input.execfn .follow with
      | .found file md => if md.kind == .regular then some file else none
      | _ => none) none = _
  rw [resolved]
  rfl

end ProvableZdr.Gate.Proof
