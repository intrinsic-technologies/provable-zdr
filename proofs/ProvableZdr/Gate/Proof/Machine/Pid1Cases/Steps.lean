import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.Pid1ForkDescriptors
import ProvableZdr.Gate.Proof.Sub.KfFields.CallsResume
import ProvableZdr.Gate.Contracts.Boot.OpenPrepare
import ProvableZdr.Gate.Contracts.Boot.NsmPath
import ProvableZdr.Gate.Contracts.Boot.FileShape
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.SiteFacts

/-! # The step cases of the `fds` field (`Pid1Fds`)

The slot table and the call-site half (`Machine/Pid1Slots.lean`) across the run, reply, resume and
schedule decisions, with external premises stated as named leaves. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Reply

namespace Pid1Cases

/-! ## The slot table -/

theorem slots_step_schedule {s u es tid} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) : Pid1FdsSlots u :=
  mi.fds.1.of_back (.of_kept
    (ChildKept.schedule (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step))

/-- A run decision is `ChildKept`, or `ChildKept` followed by the current task's arrival at
`SYSCALL`. -/
theorem slots_step_run {s u es inputs} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) : Pid1FdsSlots u := by
  rcases ChildKept.run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame mi.pid1.pid1Process
      mi.defaultActions step with kept | ⟨tid, mid, caller, entry, _, kept, found, eq⟩
  · exact mi.fds.1.of_back (.of_kept kept)
  · refine mi.fds.1.of_back ?_
    rw [eq]
    exact (Pid1SlotsBack.of_kept kept).trans (.enter mid tid caller entry found)

/-- Boot-history obligation at the saved return from the socket wrapper. Both callers have
opened the NSM device. At the second caller the successful heartbeat close has already
released its socket. This describes the remaining descriptor independently of its number. -/
theorem socketWrapperOnlyNsm {h s w} (inv : Invariant installed h s w)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (ret : call.entry.returnPoint.rip = 0x4001dc) :
    ∃ fd, Pid1Descriptor s fd (.driver (.nsm 2)) ∧ ∀ n, n ≠ fd → Pid1SlotFree s n := by
  have _ := inv
  exact sites.socketWrapper call ret

private theorem nsmDescriptor_zero {s} {fd : Nat} («slots» : Pid1FdsSlots s)
    (nsm : Pid1Descriptor s fd (.driver (.nsm 2))) : fd = 0 := by
  obtain ⟨file, got, target⟩ := nsm
  have kindAt {kind : OpenTarget → Prop} (slot : Pid1OptionalDescriptor s fd kind) :
      kind (.driver (.nsm 2)) := by
    rcases slot with absent | ⟨other, lookup, ok⟩
    · simp [got] at absent
    · cases Option.some.inj (got.symm.trans lookup)
      exact target ▸ ok
  obtain ⟨_, sock, model, p3, p4, p5, p6, p7, high⟩ := «slots»
  by_cases beyond : 8 ≤ fd
  · rw [high fd beyond] at got
    contradiction
  have casesFd : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ fd = 3 ∨ fd = 4 ∨ fd = 5 ∨ fd = 6 ∨ fd = 7 := by omega
  rcases casesFd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · obtain ⟨_, eq⟩ := kindAt sock
    contradiction
  · rcases kindAt model with eq | ⟨_, eq⟩ <;> contradiction
  all_goals first
    | obtain ⟨_, eq⟩ := kindAt p3; contradiction
    | obtain ⟨_, eq⟩ := kindAt p4; contradiction
    | obtain ⟨_, eq⟩ := kindAt p5; contradiction
    | obtain ⟨_, eq⟩ := kindAt p6; contradiction
    | obtain ⟨_, eq⟩ := kindAt p7; contradiction

/-- Named premise (program position): PID 1 issues `socket` with slot 0 held and slot 1
free. -/
theorem pid1SocketSite {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 41) :
    Pid1SlotHeld s 0 ∧ Pid1SlotFree s 1 := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc, ret, regs, _⟩ := mi.pid1Ctx.pending found phase
  have unique : ∀ row ∈ Coverage.syscallRows, row.2 = 41 → row.1 = 0x4001da := by decide +kernel
  have site : pc = (0x4001da : BitVec 64) :=
    BitVec.eq_of_toNat_eq (unique _ regs.row (by rw [number]; rfl))
  obtain ⟨fd, nsm, free⟩ := socketWrapperOnlyNsm inv sites call (by rw [ret, site]; rfl)
  obtain rfl := nsmDescriptor_zero mi.fds.1 nsm
  obtain ⟨file, lookup, _⟩ := nsm
  exact ⟨Option.isSome_iff_exists.mpr ⟨file, lookup⟩, free 1 (by decide)⟩

/-- Named premise (program position): PID 1 issues `pipe2` with slots 0 and 1 held and
two of slots 2 to 7 free. -/
theorem pid1Pipe2Site {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 293) :
    Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧
      ∃ a b : Nat, 2 ≤ a ∧ a < b ∧ b ≤ 7 ∧ Pid1SlotFree s a ∧ Pid1SlotFree s b := by
  have _ := inv
  have _ := mi
  exact sites.pipe2 call number

/-- Named premise (program position): an `open` of PID 1 whose flags are not the model
file's is the marker or the NSM device, issued with slot 0 free. -/
theorem pid1BootOpenSite {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (boot : (Engine.syscallArguments call.entry.context).arg2.toNat ∉ [0x800c1, 0x80201]) :
    Pid1SlotFree s 0 ∧
      (memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 10 =
          some ("/.zdr-eif".toUTF8.push 0) ∨
        memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 9 =
          some ("/dev/nsm".toUTF8.push 0)) := by
  have _ := inv
  have _ := mi
  exact sites.bootOpen call number boot

/-- Named premise (with its `LoadCallIsCreate`; program position): an `open` of PID 1
with the model file's flags is of `/m`, issued either with slots 0 and 1 held and slot 2 free, or
on the early cleanup failure path with `0x80201` (`O_WRONLY | O_TRUNC | O_CLOEXEC`, no `O_CREAT`)
while inode 7 is absent (where `open` fails with `-ENOENT` and installs no descriptor).

Counterexample to the earlier statement without the failure-path disjunct: during boot, after
`open("/.zdr-eif")`, `read`, `close(0)`, `mmap`, and `open("/dev/nsm")` leave slot 0 held and
slot 1 free, `boot::connect(9000)` (`0x400aa7` → `0x400518: socket(41)`) can receive `-ENOMEM` via
`Socket.Create.socket`'s `readFileAllocError?` answer, causing `gate_main` to exit
(`0x400aac → 0x4009a6 → 0x40000f`) into `gate_stop` (`0x400083`) and `gate_cleanup` (`0x4005f0`).
With `CHILD = 0` and `ACTIVE = 0`, `0x40060e` jumps to `0x4008c9` and calls
`open_once<0x80201, 0>("/m")` (`0x4003e6`) with slot 1 free (or slots 0 and 1 both free if an
earlier boot `open` returned `-ENOMEM`) and `metadata.get? 7 = none`. -/
theorem pid1ModelOpenSite {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (model : (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x800c1, 0x80201]) :
    ((Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧ Pid1SlotFree s 2) ∨
        ((Engine.syscallArguments call.entry.context).arg2.toNat = 0x80201 ∧
          s.external.fileSystem.metadata.get? 7 = none)) ∧
      memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 3 =
        some ("/m".toUTF8.push 0) := by
  have _ := inv
  have _ := mi
  exact sites.modelOpen call number model

/-- The free slots at PID 1's allocating calls, from the three sites' premises. -/
theorem pid1InstallSite {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) : Pid1InstallSite s call.entry := by
  refine ⟨pid1SocketSite inv mi sites call, pid1Pipe2Site inv mi sites call, fun number => ?_⟩
  by_cases model : (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x800c1, 0x80201]
  · exact .inr (pid1ModelOpenSite inv mi sites call number model)
  · exact .inl (pid1BootOpenSite inv mi sites call number model)

section OpenSlots
/-! Copy of the open-slot proof: `slots_replyOpen_of_source` and its helpers, unchanged. -/
open LinuxUser.Syscalls.Files

private abbrev markerName : List UInt8 := [46,122,100,114,45,101,105,102]
private abbrev devName : List UInt8 := [100,101,118]
private abbrev nsmName : List UInt8 := [110,115,109]
private abbrev rootMd := {metadata .directory 0o755 with linkCount := 3}

/-- File and directory entries preserved from boot by the archived file contracts. -/
private structure OpenTree (fs : FileSystem) (minor : Nat) : Prop where
  shape : ModelFileShape fs
  rootMeta : fs.metadata.get? 0 = some rootMd
  markerMeta : fs.metadata.get? 6 = some (metadata .regular 0o444)
  devMeta : fs.metadata.get? 1 = some (metadata .directory 0o755)
  nsmMeta : fs.metadata.get? 2 = some (Boot.nsmMetadata minor)
  rootNames : ∀ d, fs.directories.get? 0 = some d →
    d.entries.get? markerName = some (.known 6) ∧ d.entries.get? devName = some (.known 1)
  devDir : ∃ d, fs.directories.get? 1 = some d ∧ d.entries.get? nsmName = some (.known 2)

private theorem openTree_history {h s} (reach : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e) :
    ∃ minor, Driver.validDynamicMinor minor = true ∧ OpenTree s.external.fileSystem minor := by
  induction reach with
  | @boot b s ok loaded =>
    have tree := (Files.boot_files loaded).1
    refine ⟨b.minor, ok.2.1, Boot.loaded_file_shape loaded, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [tree]
    · rfl
    · rfl
    · rfl
    · rfl
    · intro d got
      let root := ((bootRoot gateElf 0).tree.directories.get? 0).getD {parent := 0, entries := {}}
      obtain rfl : d = root := Option.some.inj (got.symm.trans (by rfl))
      constructor <;> apply (privconst% ProvableZdr.Gate.Contracts.Boot.NsmPath ProvableZdr.Gate.Proof.Boot.known) <;>
        decide +kernel
    · let dev := ((bootRoot gateElf 0).tree.directories.get? 1).getD {parent := 0, entries := {}}
      refine ⟨dev,rfl,?_⟩
      apply (privconst% ProvableZdr.Gate.Contracts.Boot.NsmPath ProvableZdr.Gate.Proof.Boot.known)
      decide +kernel
  | @snoc pre before d after es prior step ih =>
    obtain ⟨minor, valid, old⟩ := ih (fun e mem => files e (List.mem_append_left _ mem))
    have last := files ⟨before,d,after,es⟩ (by simp)
    have shape := shape_after last
    obtain ⟨_,_,_,_,_,metas,_,dirs,names,_⟩ := last
    refine ⟨minor, valid, shape, (metas 0 (by decide)).symm.trans old.rootMeta,
      (metas 6 (by decide)).symm.trans old.markerMeta, (metas 1 (by decide)).symm.trans old.devMeta,
      (metas 2 (by decide)).symm.trans old.nsmMeta, ?_, ?_⟩
    · intro dir atDir
      obtain ⟨prev, atPrev, _, _, keep, _⟩ := names dir atDir
      obtain ⟨marker, dev⟩ := old.rootNames prev atPrev
      exact ⟨(keep _ (by decide +kernel)).symm.trans marker, (keep _ (by decide +kernel)).symm.trans dev⟩
    · obtain ⟨dev, got, nsm⟩ := old.devDir
      exact ⟨dev, (dirs 1 (by decide)).symm.trans got, nsm⟩

private inductive OpenPath where
  | marker | nsm | model

private def OpenPath.bytes : OpenPath → List UInt8
  | .marker => 47 :: markerName
  | .nsm => [47,100,101,118,47,110,115,109]
  | .model => [47,109]

private def OpenPath.found (p : OpenPath) (fs : FileSystem) (minor file : Nat)
    (md : FileMetadata) : Prop :=
  match p with
  | .marker => file = 6 ∧ md.kind = .regular
  | .nsm => file = 2 ∧ md = Boot.nsmMetadata minor
  | .model => file = 7 ∧ fs.metadata.get? 7 = some md ∧ md.kind = .regular

private def OpenPath.resolved (p : OpenPath) (fs : FileSystem) (minor : Nat) :
    ResolveResult → Prop
  | .found file md => p.found fs minor file md
  | .absent .. => p = .model ∧ fs.metadata.get? 7 = none
  | _ => True

local macro "searchOpenDir" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))
local macro "walkOpenDir" : tactic => do
  let walk := Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.walk)
  return ← `(tactic| unfold $walk)

private theorem paths_resolve {fs minor} (tree : OpenTree fs minor) (p : OpenPath)
    (start : Nat) (c : Credentials) (policy : FinalComponentPolicy) :
    p.resolved fs minor (fs.resolveFrom start c p.bytes policy) := by
  obtain ⟨root, rootAt⟩ := Option.isSome_iff_exists.mp tree.shape.directory
  obtain ⟨marker, dev⟩ := tree.rootNames root rootAt
  obtain ⟨dir, dirAt, nsm⟩ := tree.devDir
  have search := (privconst% ProvableZdr.Gate.Proof.Files.Lookup ProvableZdr.Gate.Proof.Files.root_search_any)
    fs root c rootAt tree.rootMeta
  have devSearch : searchOpenDir fs c 1 = .ok (dir, metadata .directory 0o755) := by
    have perm : checkSearchPermission (metadata .directory 0o755) c = .permitted := by
      by_cases own : c.fsuid = 0 <;> by_cases grp : c.fsgid = 0 ∨ 0 ∈ c.supplementaryGroups <;>
        simp [checkSearchPermission, checkPermission, permittedByMode, FileMetadata.permissionBits,
          metadata, Llama2c.tmpfsMeta, own, grp, AccessRequest.bits]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.FileSystem.Resolve `LinuxUser.FileSystem.searchableDirectory))))
    rw [dirAt, tree.devMeta]
    simp only [show (metadata .directory 0o755).kind = .directory from rfl,
      show (metadata .directory 0o755).fileSystemType = some .tmpfs from rfl,
      show (metadata .directory 0o755).encrypted = some false from rfl,
      show FileSystemType.tmpfs.properties.resolvesNames = true from rfl,
      Bool.not_true, Bool.false_eq_true, ite_false, perm]
  let names : OpenPath → List (List UInt8)
    | .marker => [markerName] | .nsm => [devName,nsmName] | .model => [Llama2c.ckptName]
  have parsed : Path.parse p.bytes = ⟨true, names p, false⟩ := by
    cases p <;> apply congrArg (fun parts => Path.mk true parts false) <;> decide +kernel
  have ne : p.bytes.isEmpty = false := by cases p <;> decide +kernel
  have nz : p.bytes.contains 0 = false := by cases p <;> decide +kernel
  have bound : ¬ p.bytes.length + 1 > pathMax := by cases p <;> decide +kernel
  -- lean-x86: the path walk is pure (no `resolveFromWith`, no monad); as in the proofs package's MarkerOpen.
  simp only [FileSystem.resolveFrom, ne, nz, bound, parsed,
    Bool.false_eq_true, ↓reduceIte, tree.shape.root]
  cases p <;> dsimp only [names] <;> walkOpenDir <;> rw [search]
  all_goals simp (config := {decide := true}) only [markerName, devName, nsmName,
    show Llama2c.ckptName ≠ Path.dot by decide +kernel,
    show Llama2c.ckptName ≠ Path.dotDot by decide +kernel,
    show ¬ Llama2c.ckptName.length > nameMax by decide +kernel,
    ↓reduceIte, List.isEmpty_nil, List.isEmpty_cons, Bool.false_and, Bool.and_false, Bool.not_false,
    Bool.true_or, Bool.and_true, Bool.true_and, pure, bind, Pure.pure, Bind.bind]
  case marker =>
    simp only [marker, tree.markerMeta]
    simp only [show (metadata .regular 0o444).kind = .regular from rfl]
    repeat' first | exact ⟨rfl,rfl⟩ | trivial | split
  case nsm =>
    simp only [dev, tree.devMeta]
    change OpenPath.nsm.resolved fs minor ((privconst% LinuxUser.FileSystem.Resolve LinuxUser.FileSystem.walk)
      fs c policy maxSymlinks 1 [nsmName] false)
    walkOpenDir
    rw [devSearch]
    simp (config := {decide := true}) only [↓reduceIte, List.isEmpty_nil, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, pure, bind, Pure.pure, Bind.bind, nsm, tree.nsmMeta]
    simp only [show (Boot.nsmMetadata minor).kind = .device (.known .character ⟨10, minor⟩) from rfl]
    repeat' first | exact ⟨rfl,rfl⟩ | trivial | split
  case model =>
    cases entry : root.entries.get? Llama2c.ckptName with
    | none =>
      have absent : fs.metadata.get? 7 = none := by
        cases at7 : fs.metadata.get? 7 with
        | none => rfl
        | some m =>
          obtain ⟨_,_,_,_,d,got,link⟩ := tree.shape.model m at7
          cases Option.some.inj (got.symm.trans rootAt)
          rw [entry] at link
          contradiction
      cases root.complete <;> first | trivial | exact ⟨rfl,absent⟩
    | some e =>
      obtain rfl := tree.shape.name _ rootAt _ entry
      cases at7 : fs.metadata.get? 7 with
      | none => simp only [at7]; trivial
      | some md =>
        have reg := (tree.shape.model md at7).1
        simp only [at7, reg]
        repeat' first | exact ⟨rfl,at7,reg⟩ | trivial | split

private def OpenPath.lookupOk (p : OpenPath) (fs : FileSystem) (minor : Nat) (req : Open.Request) :
    Open.LookupResult → Prop
  | .existing file md => p.found fs minor file md
  | .creatable .. => (p = .model ∧ fs.metadata.get? 7 = none) ∧ req.creates = true
  | _ => True

private theorem lookup_paths {k : KernelData} {minor} (tree : OpenTree k.fileSystem minor)
    (p : OpenPath) (rs : Open.Resources) (req : Open.Request) :
    p.lookupOk k.fileSystem minor req (Open.lookup k rs req p.bytes) := by
  unfold Open.lookup
  split <;> try trivial
  rename_i start _
  split <;> try trivial
  have resolved := paths_resolve tree p start rs.credentials req.finalComponentPolicy
  split <;> try trivial
  all_goals
    rename_i walk
    rw [walk] at resolved
    repeat' first
      | exact resolved
      | trivial
      | (exact ⟨resolved, by simpa using (show ¬ (!req.creates) = true by assumption)⟩)
      | split

private theorem nsm_opened {k : KernelData} {minor : Nat} {req : Open.Request} {target next}
    (valid : Driver.validDynamicMinor minor = true) (ordinary : req.pathOnly = false)
    (opened : Open.openTarget k req 2 (Boot.nsmMetadata minor) = .ok (target,next)) :
    target = .driver (.nsm 2) := by
  have away : ¬ minor < 233 := by
    have lo : 255 < minor := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
    omega
  simp only [Open.openTarget, ordinary, Bool.false_eq_true, ite_false,
    show (Boot.nsmMetadata minor).kind = .device (.known .character ⟨10,minor⟩) from rfl,
    KernelData.openDevice] at opened
  cases reg : Driver.registered? k.hostFacts.nsmMinor (.known .character ⟨10,minor⟩) with
  | none => rw [reg] at opened; contradiction
  | some driver =>
    rw [reg] at opened
    have nsm : driver = .nsm := by
      simp [Driver.registered?, Driver.all, Driver.ranges, Driver.kvmNumber, Driver.nullNumber,
        Driver.MEM_MAJOR, Driver.MISC_MAJOR, Driver.KVM_MINOR, DeviceRange.single,
        DeviceRange.contains, away] at reg
      exact reg.2.symm
    subst driver
    cases opened
    rfl

private def OpenPath.stored (p : OpenPath) (s : KernelState) (addr : Nat) : Prop :=
  memory s pid1 addr (p.bytes ++ [0]).length = some (octets (p.bytes ++ [0]))

private theorem stored_bytes {p : OpenPath} {s : KernelState} {t sp addr}
    (found : s.external.task? pid1 = some t) (space : s.external.space? t.space = some sp)
    (stored : p.stored s addr) :
    (sp.readPrefix s.external.backing .read addr (p.bytes ++ [0]).length).bytes = p.bytes ++ [0] := by
  simp only [OpenPath.stored, memory, found, space, bind, Option.bind] at stored
  split at stored <;> try contradiction
  simpa [octets] using congrArg (fun b : ByteArray => b.data.toList) (Option.some.inj stored)

/-- The byte after the terminator can share the kernel’s last eight-byte probe. A mapped
page containing that entire probe precludes a stack-growth retry. -/
private theorem direct_path_check {p : OpenPath} {ctx : Context} {t sp addr}
    (active : ctx.kernel.currentTask? = some t) (vm : ctx.kernel.space? t.space = some sp)
    (bytes : (sp.readPrefix ctx.kernel.backing .read addr (p.bytes ++ [0]).length).bytes = p.bytes ++ [0])
    (within : addr % 4096 + 16 ≤ 4096) :
    (checkUserString addr pathMax).run ctx = .ok ((),ctx) := by
  let allBytes := (sp.readPrefix ctx.kernel.backing .read addr pathMax).bytes
  have take : allBytes.take (p.bytes ++ [0]).length = p.bytes ++ [0] :=
    (VM.readPrefix_take _ _ _ _ _ _ (show (p.bytes ++ [0]).length ≤ pathMax by cases p <;> decide +kernel)).symm.trans bytes
  have nul : allBytes.idxOf? 0 = some p.bytes.length := by
    rw [← List.take_append_drop (p.bytes ++ [0]).length allBytes, take]
    cases p <;> rfl
  have read := (Crypto.readPrefix_bytes _ _).mp bytes ⟨0, by simp⟩
  have mapped : sp.mappings.contains (addr / BackingStore.pageSize) = true := by
    cases hit : sp.mappingAt? addr with
    | none =>
      simp only [Nat.add_zero, AddressSpace.readByte?, AddressSpace.resolve, hit, Option.bind_none] at read
      cases read.2
    | some m =>
      apply Std.TreeMap.contains_iff_mem.mpr
      apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
      rw [LinuxUserProofs.Memory.getElem?_mappings]
      change (sp.mappingAt? addr).isSome = true
      rw [hit]; rfl
  let word := 8 * (p.bytes.length / 8 + 1)
  have small : word ≤ 16 := by cases p <;> decide +kernel
  have outcome : StackGrowth.accessOutcome ctx.kernel t.space ((ctx.kernel.limits? t).getD {})
      .read addr word = .notStack := by
    unfold StackGrowth.accessOutcome
    simp only [vm]
    split
    · rename_i short
      unfold StackGrowth.outcome
      rw [vm]
      have page : (addr + sp.accessiblePrefix ctx.kernel.backing .read addr word) / BackingStore.pageSize =
          addr / BackingStore.pageSize := by change _ / 4096 = _ / 4096; omega
      simp only [page, mapped, ite_true]
    · rfl
  unfold checkUserString
  simp only [StateT.run_bind, StateT.run_get, pure_bind, active, vm]
  rw [show (sp.readPrefix ctx.kernel.backing .read addr pathMax).bytes.idxOf? 0 = _ from nul]
  simp only [show 8 * (p.bytes.length / 8 + 1) ≤ pathMax by change word ≤ 4096; omega, ite_true]
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  dsimp only [word] at outcome
  simp only [StateT.run_bind, StateT.run_get, pure_bind, vm, outcome]
  split <;> rfl

private theorem direct_open {ctx : Context} {req : Open.Request}
    (checked : (checkUserString req.pathAddress pathMax).run ctx = .ok ((),ctx))
    (sid start count remaining) :
    req.execute.run ctx ≠ .error (.input (.grewStack sid start count remaining)) := by
  intro bad
  simp only [Open.Request.execute, StateT.run_bind, StateT.run_get, pure_bind] at bad
  cases resources : Open.Resources.read.run ctx with
  | error stop =>
    rw [resources] at bad
    cases bad
    exact (privconst% ProvableZdr.Gate.Proof.Files.CreateDispatch ProvableZdr.Gate.Proof.Files.resources_no_growth)
      _ _ _ _ _ resources
  | ok pair =>
    obtain ⟨rs,mid⟩ := pair
    have eq := (Files.open_resources_of_ok resources).1
    subst mid
    have tail (bad : (Open.Choice.read ctx.kernel rs req >>= fun choice =>
        applyEffect (Open.effect ctx.kernel rs req choice)).run ctx =
        .error (.input (.grewStack sid start count remaining))) : False := by
      rw [StateT.run_bind] at bad
      cases read : (Open.Choice.read ctx.kernel rs req).run ctx with
      | error stop =>
        rw [read] at bad
        cases bad
        exact Files.open_choice_no_growth _ _ _ _ _ _ _ _ read
      | ok pair => rw [read] at bad; cases pair; contradiction
    rw [resources] at bad
    dsimp only [bind, Except.bind] at bad
    split at bad
    · simp only [StateT.run, StateT.bind] at bad
      change checkUserString req.pathAddress pathMax ctx = .ok ((),ctx) at checked
      rw [checked] at bad
      exact tail bad
    · exact tail bad

private theorem open_lowest {s : KernelState} {t table} {limit fd : Nat}
    (found : s.external.task? pid1 = some t) (tabled : s.external.fileTable? t.fileTable = some table)
    (low : table.LowestFree limit 0 fd) :
    (Pid1SlotFree s 0 → fd = 0) ∧
    (Pid1SlotHeld s 0 → Pid1SlotHeld s 1 → Pid1SlotFree s 2 → fd = 2) := by
  obtain ⟨vacant, below⟩ := lowestFree_spec low
  have le (n) (free : Pid1SlotFree s n) : fd ≤ n := Nat.le_of_not_gt fun lt =>
    Bool.noConfusion ((below n lt).symm.trans (free t table found tabled))
  have ne (n) (held : Pid1SlotHeld s n) : fd ≠ n := by
    rintro rfl
    obtain ⟨file, got⟩ := Option.isSome_iff_exists.mp held
    simp only [descriptorFile?, Option.bind_eq_bind, found, tabled, Option.bind_some,
      Option.bind_eq_some_iff] at got
    obtain ⟨entry, atFd, _⟩ := got
    simp [FileTable.occupied, atFd, -Std.TreeMap.get?_eq_getElem?] at vacant
  exact ⟨fun free => Nat.eq_zero_of_le_zero (le 0 free), fun a b c => by
    have h0 := ne 0 a
    have h1 := ne 1 b
    have h2 := le 2 c
    omega⟩

private def OpenPath.slots (p : OpenPath) (s : KernelState) (req : Open.Request) : Prop :=
  match p with
  | .marker | .nsm => Pid1SlotFree s 0
  | .model => (Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧ Pid1SlotFree s 2) ∨
      (req.creates = false ∧ s.external.fileSystem.metadata.get? 7 = none)

private theorem fits_boot {fd target} (zero : fd = 0)
    (targetAt : target = .file 6 ∨ target = .driver (.nsm 2)) : SlotAdmits fd target := by
  subst fd
  exact ⟨fun _ => targetAt, by simp, by simp, by simp, by decide⟩

private theorem fits_model {fd target} (two : fd = 2) (targetAt : target = .file 7) :
    SlotAdmits fd target := by
  subst fd
  exact ⟨by simp, by simp, fun _ => .inl targetAt, by simp, by decide⟩

/-- An open error preserves the descriptor view, including errors after creation or truncation.
On success the reservation and resolved target determine the only slot that changes. -/
private theorem choice_slots {s : KernelState} {t minor} {rs : Open.Resources} {req : Open.Request}
    (p : OpenPath) (tree : OpenTree s.external.fileSystem minor)
    (valid : Driver.validDynamicMinor minor = true) (old : Pid1FdsSlots s)
    (found : s.external.task? pid1 = some t) (tableId : rs.fileTableId = t.fileTable)
    (tabled : s.external.fileTable? t.fileTable = some rs.fileTable)
    (copied : copyPath rs.space s.external.backing req.pathAddress = .copied p.bytes)
    («slots» : p.slots s req) (ordinary : p = .nsm → req.pathOnly = false)
    (fresh : s.external.fileSystem.metadata.get? 7 = none → s.external.freshFile = 7)
    (choice : Open.Choice s.external rs req) :
    Pid1FdsSlots {s with external := (Open.effect s.external rs req choice).kernel} := by
  have pathEq {path} (ok : Open.prepare s.external rs req = .ready path) : path = p.bytes := by
    unfold Open.prepare at ok
    rw [copied] at ok
    repeat' first | contradiction | (cases ok; rfl) | split at ok
  have lookup := lookup_paths tree p rs req
  have installed {mid : KernelData} (quiet : Quiet s.external mid) (fd : Nat)
      (target : OpenTarget) (fits : SlotAdmits fd target) :
      Pid1FdsSlots {s with external := (mid.installOpenFile rs.fileTableId fd
        ⟨target, 0, Open.openStatus req.flags⟩ (req.flags &&& OpenFlags.O_CLOEXEC != 0))} := by
    rw [tableId]
    exact Pid1FdsSlots.installed (old.of_back (u := {s with external := mid}) (.of_kept quiet.kept))
      (by simpa only [KernelData.task?, quiet.tasks] using found) _ fits
  cases choice with
  | openedExisting res path prep file md hit _ target next opened =>
    obtain rfl := pathEq prep
    rw [hit] at lookup
    change p.found s.external.fileSystem minor file md at lookup
    have low := open_lowest found tabled (DescriptorReservation.lowest res)
    have fits : SlotAdmits res.descriptor target := by
      cases p with
      | marker =>
        obtain ⟨rfl, regular⟩ := lookup
        have targetEq : target = .file 6 := by
          unfold Open.openTarget at opened
          rw [regular] at opened
          split at opened <;> cases opened <;> rfl
        exact fits_boot (low.1 «slots») (.inl targetEq)
      | nsm =>
        obtain ⟨rfl, rfl⟩ := lookup
        exact fits_boot (low.1 «slots») (.inr (nsm_opened valid (ordinary rfl) opened))
      | model =>
        obtain ⟨rfl, present, regular⟩ := lookup
        rcases «slots» with ⟨a,b,c⟩ | ⟨_, absent⟩
        · apply fits_model (low.2 a b c)
          unfold Open.openTarget at opened
          rw [regular] at opened
          split at opened <;> cases opened <;> rfl
        · rw [absent] at present; contradiction
    have same := (Opens.opened_source opened).1
    subst next
    simp only [Open.effect, Files.truncate_on_open_eq]
    split
    · exact installed (Opens.Quiet.truncate _ _ _ _) _ _ fits
    · exact installed (.refl _) _ _ fits
  | created res path prep parent name md hit inode _ =>
    obtain rfl := pathEq prep
    rw [hit] at lookup
    obtain ⟨⟨rfl, absent⟩, creates⟩ := lookup
    rcases «slots» with ⟨a,b,c⟩ | ⟨no, _⟩
    · exact installed Quiet.same _ _ (fits_model
        ((open_lowest found tabled (DescriptorReservation.lowest res)).2 a b c)
        (congrArg OpenTarget.file (fresh absent)))
    · rw [no] at creates; contradiction
  | failed err why =>
    apply old.of_back (Pid1SlotsBack.of_kept (Quiet.kept ?_))
    cases why <;> first
      | exact Quiet.same
      | exact Quiet.refl _
      | (rename_i stage; cases stage <;> first | exact Quiet.refl _ | exact Opens.Quiet.truncateContents _ _ _)

private theorem slots_for_path {s : KernelState} {t minor} {raw : RawArguments} {answers cpu r}
    (p : OpenPath) (tree : OpenTree s.external.fileSystem minor)
    (valid : Driver.validDynamicMinor minor = true) (old : Pid1FdsSlots s)
    (current : s.external.current = some pid1) (found : s.external.task? pid1 = some t)
    (stored : p.stored s raw.arg1.toNat) (within : raw.arg1.toNat % 4096 + 16 ≤ 4096)
    («slots» : p.slots s (Open.Arguments.decode raw).toRequest)
    (ordinary : p = .nsm → (Open.Arguments.decode raw).toRequest.pathOnly = false)
    (fresh : s.external.fileSystem.metadata.get? 7 = none → s.external.freshFile = 7)
    (ran : Syscalls.execute s.external 2 raw answers cpu = .ok r) :
    Pid1FdsSlots {s with external := r.kernel} := by
  let req := (Open.Arguments.decode raw).toRequest
  have active : s.external.currentTask? = some t := by simp [KernelData.currentTask?, current, found]
  refine (Walk.dispatch_keeps (Φ := fun k => Pid1FdsSlots {s with external := k}) (post := fun _ => True)
    (handler := Handler.returning fun args => growingStacks (Open.execute (Open.Arguments.decode args)))
    rfl (fun k u handled old => Pid1FdsSlots.of_back (s := {s with external := k})
      (u := {s with external := u}) old (.of_replied handled.replied)) (fun body => ?_) ran).1
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  have hasSpace : ∃ sp, s.external.space? t.space = some sp := by
    cases hit : s.external.space? t.space with
    | none => simp [OpenPath.stored, memory, found, hit] at stored
    | some sp => exact ⟨sp, rfl⟩
  obtain ⟨sp, vm⟩ := hasSpace
  have bytes := stored_bytes found vm stored
  have checked := direct_path_check (ctx := ⟨s.external,answers,[],some [],cpu⟩) active vm bytes within
  obtain ⟨last, direct, same⟩ := Files.body_at_first_attempt req.execute (direct_open checked) inner
  obtain ⟨rs, choice, ⟨mid, read⟩, actual, _⟩ := Files.open_run_effect direct
  obtain ⟨_, caller, cur, _, idEq, spaceAt, tableAt, _⟩ := Files.open_resources_of_ok read
  have callerEq : caller = t := Option.some.inj (cur.symm.trans active)
  subst caller
  change s.external.currentSpace? = some rs.space at spaceAt
  change s.external.currentFileTable? = some rs.fileTable at tableAt
  have vm' : s.external.space? t.space = some rs.space := by
    simpa only [KernelData.currentSpace?, active, Option.bind_some] using spaceAt
  have tab : s.external.fileTable? t.fileTable = some rs.fileTable := by
    simpa only [KernelData.currentFileTable?, active, Option.bind_some] using tableAt
  have copy := (privconst% ProvableZdr.Gate.Contracts.Boot.OpenPrepare ProvableZdr.Gate.Proof.Boot.copy_terminated)
    p.bytes (by cases p <;> decide +kernel) (by cases p <;> decide +kernel)
    (by cases p <;> decide +kernel) (stored_bytes found vm' stored)
  rw [← same, actual]
  exact ⟨choice_slots p tree valid old found idEq tab copy «slots» ordinary fresh choice, trivial⟩

/-- The open reply preserves PID 1's slots given the two source facts about the saved
arguments and the allocator fact about the pre-creation state. Each measured pathname lies
at least sixteen bytes before the end of its ELF page, so the kernel's word probe cannot
trigger a stack-growth retry. An NSM open must reach the device's open callback. -/
theorem slots_replyOpen_of_source {h s w answers r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external pid1)
    (site : Pid1InstallSite s call.entry)
    (number : Engine.syscallNumber call.entry.context = 2)
    (within : (Engine.syscallArguments call.entry.context).arg1.toNat % 4096 + 16 ≤ 4096)
    (nsm : memory s pid1 (Engine.syscallArguments call.entry.context).arg1.toNat 9 =
      some ("/dev/nsm".toUTF8.push 0) →
        (Open.Arguments.decode (Engine.syscallArguments call.entry.context)).toRequest.pathOnly = false)
    (fresh : s.external.fileSystem.metadata.get? 7 = none → s.external.freshFile = 7)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1FdsSlots {s with external := r.kernel} := by
  rw [number] at ran
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨minor, valid, tree⟩ := openTree_history inv.reached (fun e mem => (inv.edges e mem).files)
  let raw := Engine.syscallArguments call.entry.context
  have finish (p : OpenPath) (stored : p.stored s raw.arg1.toNat)
      («slots» : p.slots s (Open.Arguments.decode raw).toRequest)
      (ordinary : p = .nsm → (Open.Arguments.decode raw).toRequest.pathOnly = false) :=
    slots_for_path p tree valid mi.fds.1 current found stored within «slots» ordinary fresh ran
  rcases site.atOpen number with ⟨free, path | path⟩ | ⟨«slots», path⟩
  · apply finish .marker _ free (by simp)
    simpa only [OpenPath.stored, show (OpenPath.marker.bytes ++ [0]).length = 10 by decide +kernel,
      show octets (OpenPath.marker.bytes ++ [0]) = "/.zdr-eif".toUTF8.push 0 by decide +kernel] using path
  · apply finish .nsm _ free (fun _ => nsm path)
    simpa only [OpenPath.stored, show (OpenPath.nsm.bytes ++ [0]).length = 9 by decide +kernel,
      show octets (OpenPath.nsm.bytes ++ [0]) = "/dev/nsm".toUTF8.push 0 by decide +kernel] using path
  · apply finish .model _ _ (by simp)
    · simpa only [OpenPath.stored, show (OpenPath.model.bytes ++ [0]).length = 3 by decide +kernel,
        show octets (OpenPath.model.bytes ++ [0]) = "/m".toUTF8.push 0 by decide +kernel] using path
    · rcases «slots» with ready | ⟨flags, absent⟩
      · exact .inl ready
      · have flags' : raw.arg2 = 0x80201 := BitVec.eq_of_toNat_eq flags
        exact .inr ⟨by
          change ((Open.Arguments.mk raw.arg1 raw.arg2 raw.arg3).toRequest.creates) = false
          rw [flags']
          change (Open.Arguments.mk 0 0x80201 0).toRequest.creates = false
          decide +kernel, absent⟩

end OpenSlots

/-- The slot table after PID 1's `open` (2): it allocates the lowest free descriptor
(`Files.DescriptorReservation.lowest`) for the file its path names, so with the site's free slot
and path the slot table holds on the handler's kernel: the marker or the NSM device in slot 0,
the model file in slot 2. The pathname page bound and the non-path-only flags are the source's
`openArgs` (`Pid1Prov.pendingOpenFlagsAndPage_of_table`), the model inode's id is its `fresh`. -/
theorem slots_replyOpen {h s w answers r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (source : Extra.ChildSource s)
    (call : KernelData.PendingSyscall s.external pid1)
    (site : Pid1InstallSite s call.entry)
    (number : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1FdsSlots {s with external := r.kernel} :=
  slots_replyOpen_of_source inv mi call site number (source.openArgs call number).1
    (fun _ => (source.openArgs call number).2) source.fresh ran

/-- PID 1's allocating calls: `pipe2` and `socket` are proved under the site's free slots
(`slots_pipe2`, `slots_socket`); `open` is `slots_replyOpen`. -/
theorem slots_replyInstall {h s w answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (source : Extra.ChildSource s) (call : KernelData.PendingSyscall s.external pid1) (site : Pid1InstallSite s call.entry)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈ [2, 41, 293])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1FdsSlots {s with external := r.kernel} := by
  have current := (pendingSyscall_lookup call).1
  rcases List.mem_cons.mp number with two | number
  · exact slots_replyOpen inv mi source call site (BitVec.eq_of_toNat_eq two) ran
  rcases List.mem_cons.mp number with sock | number
  · have eq : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq sock
    obtain ⟨held0, free1⟩ := site.atSocket eq
    rw [eq] at ran
    exact slots_socket mi.fds.1 current held0 free1 ran
  · have eq : Engine.syscallNumber call.entry.context = 293 :=
      BitVec.eq_of_toNat_eq (by simpa using number)
    obtain ⟨held0, held1, free⟩ := site.atPipe2 eq
    rw [eq] at ran
    exact slots_pipe2 mi.fds.1 current held0 held1 free ran

private theorem fsCompare (a b : FsContextId) : compare a b = compare a.val b.val := by
  cases a; cases b; simp [compare, instOrdFsContextId.ord]

local instance : Std.TransCmp (compare : FsContextId → FsContextId → Ordering) where
  eq_swap := by intros; simp only [fsCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by
    intros
    simp only [fsCompare] at *
    exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

open scoped LinuxUserProofs.VM.FileTableOrder in
private theorem task_resources {k : KernelData} (valid : k.tasksValid = true) {tid : Tid}
    {task : Task} (found : k.task? tid = some task) (holds : task.holdsResources = true) :
    (∃ p, k.process? task.process = some p) ∧ (∃ sp, k.space? task.space = some sp) ∧
    (∃ ft, k.fileTable? task.fileTable = some ft) ∧
    ∃ fc, k.fsContext? task.fsContext = some fc := by
  unfold KernelData.tasksValid at valid
  simp only [Bool.and_eq_true] at valid
  obtain ⟨_, each⟩ := valid
  have mem : (tid, task) ∈ k.tasks.toList :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
      (by simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using found)
  have fact := List.all_eq_true.mp each (tid, task) mem
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', holds, Bool.true_eq_false,
    false_or] at fact
  obtain ⟨⟨⟨⟨⟨⟨_, group⟩, ⟨⟨space, table⟩, fsctx⟩⟩, _⟩, _⟩, _⟩, _⟩ := fact
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases got : k.process? task.process with
    | none => rw [got] at group; cases group
    | some p => exact ⟨p, rfl⟩
  · rw [Std.TreeMap.contains_eq_isSome_getElem?] at space
    obtain ⟨sp, got⟩ := Option.isSome_iff_exists.mp space
    exact ⟨sp, by simpa only [KernelData.space?, Std.TreeMap.get?_eq_getElem?] using got⟩
  · rw [Std.TreeMap.contains_eq_isSome_getElem?] at table
    obtain ⟨ft, got⟩ := Option.isSome_iff_exists.mp table
    exact ⟨ft, by simpa only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?] using got⟩
  · rw [Std.TreeMap.contains_eq_isSome_getElem?] at fsctx
    obtain ⟨fc, got⟩ := Option.isSome_iff_exists.mp fsctx
    exact ⟨fc, by simpa only [KernelData.fsContext?, Std.TreeMap.get?_eq_getElem?] using got⟩

private theorem grow_socket (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (sid : SocketId) :
    (StackGrowth.grow k id start count permissions kind).socket? sid = k.socket? sid := by
  unfold StackGrowth.grow
  split <;> rfl

private theorem modifyFileTable_other_pid1OwnSlotsBack (k : KernelData) {init : Task}
    {otherTable : FileTableId} (found : k.task? pid1 = some init)
    (diff : init.fileTable ≠ otherTable) (f : FileTable → FileTable) :
    Pid1OwnSlotsBack k (k.modifyFileTable otherTable f) := by
  refine ⟨fun {n after} now => ?_⟩
  simp only [kernelDescriptorFile?, Option.bind_eq_some_iff] at now ⊢
  obtain ⟨t, got, tb, tabled, entry, slot, opened⟩ := now
  have got' : k.task? pid1 = some t := got
  obtain rfl : init = t := Option.some.inj (found.symm.trans got')
  rw [fileTable?_modifyFileTable, ite_eq_right diff] at tabled
  exact ⟨after, ⟨init, found, tb, tabled, entry, slot, opened⟩, rfl, .refl _⟩

private theorem installOpenFile_other_pid1OwnSlotsBack (k : KernelData) {init : Task}
    {otherTable : FileTableId} (found : k.task? pid1 = some init)
    (diff : init.fileTable ≠ otherTable) (fd : DescriptorNumber) (file : OpenFile) (flag : Bool) :
    Pid1OwnSlotsBack k (k.installOpenFile otherTable fd file flag) := by
  refine ⟨fun {n after} now => ?_⟩
  simp only [kernelDescriptorFile?, Option.bind_eq_some_iff] at now ⊢
  obtain ⟨t, got, tb, tabled, entry, slot, opened⟩ := now
  have got' : k.task? pid1 = some t := got
  obtain rfl : init = t := Option.some.inj (found.symm.trans got')
  have tabled' : k.fileTable? init.fileTable = some tb := by
    change (k.modifyFileTable otherTable _).fileTable? init.fileTable = some tb at tabled
    rw [fileTable?_modifyFileTable, ite_eq_right diff] at tabled
    exact tabled
  rw [openFiles_installOpenFile,
    ite_eq_right (LinuxUserProofs.VM.descriptor_ne_freshOpenFile tabled' slot)] at opened
  exact ⟨after, ⟨init, found, tb, tabled', entry, slot, opened⟩, rfl, .refl _⟩

open scoped LinuxUserProofs.VM.FileTableOrder in
private theorem fork_made_pid1OwnSlotsBack {k u : KernelData} {task child : Task}
    {proc group : Process} {parent : AddressSpace} {files : FileTable} {n : Nat}
    (made : Forks.Made k u task proc parent files n child group)
    (found : k.task? pid1 = some task) (tableOf : k.fileTable? task.fileTable = some files) :
    Pid1OwnSlotsBack k u := by
  have apart : child.fileTable ≠ task.fileTable := by
    intro eq
    have below := Forks.table_below k task.fileTable files tableOf
    have above := made.table
    rw [eq] at above
    omega
  have initTable : u.fileTable? task.fileTable = some files := by
    simp only [KernelData.fileTable?, made.tables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert]
    rw [ite_eq_right (fun eq => apart (Std.LawfulEqCmp.eq_of_compare eq))]
    exact tableOf
  refine ⟨fun {fd after} now => ?_⟩
  simp only [kernelDescriptorFile?, Option.bind_eq_some_iff] at now ⊢
  obtain ⟨t, got, tb, tabled, entry, slot, opened⟩ := now
  -- The fork settles PID 1's row (`forkSettled`, lean-x86), which keeps its file table.
  obtain ⟨t0, was, eq⟩ := forkSettled_found made.task?_pid1 got
  obtain rfl : task = t0 := Option.some.inj (found.symm.trans was)
  have sameTable : t.fileTable = task.fileTable := (congrArg Task.fileTable eq :)
  rw [sameTable] at tabled
  obtain rfl : files = tb := Option.some.inj (initTable.symm.trans tabled)
  rw [made.files] at opened
  exact ⟨after, ⟨task, found, files, tableOf, entry, slot, opened⟩, rfl, .refl _⟩

open scoped LinuxUserProofs.VM.FileTableOrder in
private theorem exec_installed_pid1OwnSlotsBack {k u : KernelData} {tid : Tid} {task init : Task}
    (installed : Execs.Installed k u tid task) (child : tid ≠ pid1)
    (initFound : k.task? pid1 = some init)
    (initTable : (k.fileTable? init.fileTable).isSome = true) :
    Pid1OwnSlotsBack k u := by
  obtain ⟨mid, built, cur, fresh, files, table, group, departs, _, _, _, inv,
    tasksEq, _, tablesEq, _, filesEq, _, _, _, _, _, _, above, _⟩ := installed.shape
  obtain ⟨init5, initMid, _, _, _, initKept⟩ := departs.init init initFound
  obtain ⟨initFiles, initTabled⟩ := Option.isSome_iff_exists.mp (initKept initTable)
  have apart : fresh.fileTable ≠ init5.fileTable := by
    intro eq
    have below := Execs.table_below_fold mid init5.fileTable initFiles initTabled
    rw [← eq] at below
    omega
  have midToU : Pid1OwnSlotsBack mid u := by
    refine ⟨fun {n after} now => ?_⟩
    simp only [kernelDescriptorFile?, Option.bind_eq_some_iff] at now ⊢
    obtain ⟨t, got, tb, tabled, entry, slot, opened⟩ := now
    have initU : u.task? pid1 = some init5 := by
      simp only [KernelData.task?, inv.tasks, tasksEq, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_insert, tid_compare_eq, ite_eq_right child]
      exact initMid
    obtain rfl : init5 = t := Option.some.inj (initU.symm.trans got)
    obtain ⟨beforeTb, wasBuilt, sub⟩ := inv.tables _ _ tabled
    have builtTb : built.fileTable? init5.fileTable = mid.fileTable? init5.fileTable := by
      simp only [KernelData.fileTable?, tablesEq, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_insert]
      rw [ite_eq_right (fun eq => apart (Std.LawfulEqCmp.eq_of_compare eq))]
    rw [builtTb] at wasBuilt
    obtain ⟨beforeFile, wasOpen, status, target⟩ := inv.files.opened _ _ opened
    rw [filesEq] at wasOpen
    exact ⟨beforeFile, ⟨init5, initMid, beforeTb, wasBuilt, entry, sub n entry slot, wasOpen⟩,
      status, target⟩
  exact (Pid1OwnSlotsBack.of_departs departs).trans midToU

set_option maxHeartbeats 3200000 in
private theorem exec_execute_pid1OwnSlotsBack {k0 : KernelData} {tid : Tid} {task init : Task}
    {raw : RawArguments} (sockets : OnlyVsockSockets k0) (current : k0.current = some tid)
    (found : k0.task? tid = some task) (child : tid ≠ pid1) (leader : task.process.leaderTid = tid)
    (only : ∀ other t, k0.task? other = some t → other = tid ∨ other = pid1)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid)
    (initFound : k0.task? pid1 = some init) (apart : init.process ≠ task.process)
    (holds : init.holdsResources = true) (differs : init.fileTable ≠ task.fileTable)
    (initTable : (k0.fileTable? init.fileTable).isSome = true) :
    Execs.Outcomes (fun g => g = k0) (fun _ g => Pid1OwnSlotsBack k0 g) (Execve.execute raw) := by
  let cleared := k0.setTask tid (LinuxLemmas.Execve.limitCleared task)
  have step1 : Pid1OwnSlotsBack k0 (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) := by
    refine Pid1OwnSlotsBack.of_back ⟨.of_eq rfl, .of_eq rfl, fun new got => ?_⟩
    rw [task?_setTask, ite_eq_right child] at got
    exact ⟨new, got, rfl⟩
  have step1L : Pid1OwnSlotsBack k0 (cleared) := by
    refine Pid1OwnSlotsBack.of_back ⟨.of_eq rfl, .of_eq rfl, fun new got => ?_⟩
    rw [task?_setTask, ite_eq_right child] at got
    exact ⟨new, got, rfl⟩
  have ret0 : ∀ g, g = k0 → Pid1OwnSlotsBack k0 g := by
    rintro _ rfl; exact .refl _
  have ret1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) →
      Pid1OwnSlotsBack k0 g := by
    rintro _ rfl; exact step1
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ g, g = cleared →
      Pid1OwnSlotsBack k0 g := by
    rintro _ rfl; exact step1L
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro _ rfl; simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some tid := by
    rintro _ rfl; exact current
  have leaf : ∀ work, Execs.Outcomes (fun g => g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (fun _ g => Pid1OwnSlotsBack k0 g) (Execve.complete work) := by
    intro work ctx last out at1 ran
    have eq1 : ctx.kernel = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := at1
    have found1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? tid =
        some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by rw [task?_setTask, ite_eq_left rfl]
    have elsewhere (other : Tid) (ne : other ≠ tid) :
        (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? other = k0.task? other := by
      rw [task?_setTask, ite_eq_right (fun eq => ne eq.symm)]
    have only1 : ∀ other t, (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? other = some t →
        other = tid ∨ other = pid1 := by
      intro other t got
      by_cases same : other = tid
      · exact .inl same
      · exact only other t (elsewhere other same ▸ got)
    have initFound1 : (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))).task? pid1 = some init := by
      rw [elsewhere pid1 (Ne.symm child)]; exact initFound
    rcases Execs.complete_run (ctx := ctx) (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (init := init)
        (by rw [eq1]; exact fun id sock got => sockets id sock got) (by rw [eq1]; exact current)
        (by rw [eq1]; exact found1) child leader (by rw [eq1]; exact only1)
        (by rw [eq1]; exact initFound1) apart holds differs ran with
      ⟨departs, _⟩ | ⟨installed, _, _, _⟩
    · rw [eq1] at departs
      exact step1.trans (.of_departs departs)
    · rw [eq1] at installed
      exact step1.trans (exec_installed_pid1OwnSlotsBack installed child initFound1 initTable)
  have peersEmpty : ((k0.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty =
      true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rintro ⟨a, b⟩ mem
    unfold KernelData.threadsInOrder at mem
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
    have was : k0.task? a = some b := by
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have same : b.process = task.process := by simpa using grouped
    simp [alone a b was same]
  intro ctx last out start ran
  exact Execs.Outcomes.execute (T := fun _ g => Pid1OwnSlotsBack k0 g) (raw := raw) current found peersEmpty
    (fun _ => ret0) (fun p _ => retL p) (fun _ => ret1) leaf start ran

/-- Reply leaf of the slot table: the remaining handlers outside the closed
census give PID 1 no new descriptor (`Pid1OwnSlotsBack`). A child's `open` (2), `dup2` (33),
`execve` (59), `arch_prctl` (158) and `exit_group` (231) act on the child's own table
(`ChildFds.own`), and PID 1's `fork` (57) copies its table for the child.

Counterexamples to the earlier global `Pid1SlotsBack` conclusion (which required global
`TablesKept` and `FilesKept` across all tasks):
* PID 1's `fork` (57 ∈ `openReplyNumbers`) allocates a new `FileTableId` for the child, breaking
  global `TablesKept`;
* a child's `dup2` (33 ∈ `fieldReplyNumbers`) inserts/overwrites a descriptor in `child.fileTable`,
  breaking global `TablesKept`;
* the engine's `open` (2 ∈ `openReplyNumbers`) allocates a fresh `OpenFileId` and inserts a
  descriptor into `child.fileTable`, breaking both global `TablesKept` and global `FilesKept`. -/
theorem slots_replyOther {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t)
    (rest : (Engine.syscallNumber call.entry.context).toNat ∈ fieldReplyNumbers ∨
      (Engine.syscallNumber call.entry.context).toNat ∈ openReplyNumbers)
    (other : t = pid1 → (Engine.syscallNumber call.entry.context).toNat ∉ [2, 41, 293])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1OwnSlotsBack s.external r.kernel := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have notPid1_of_notAllowed (bad : (Engine.syscallNumber call.entry.context).toNat ∉
      [0, 1, 2, 3, 9, 16, 34, 41, 42, 57, 61, 62, 228, 230, 293, 318]) : t ≠ pid1 := by
    rintro rfl
    obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending found phase
    exact bad regs.1.allowed
  have isPid1_of_childForbidden (bad : (Engine.syscallNumber call.entry.context).toNat ∉
      childGateNumbers ++ Llama2c.allowedNumbers) :
      t = pid1 := by
    refine Classical.byContradiction fun child => ?_
    exact bad (mi.childCalls.pending_number child call)
  have sweep : ∀ a b, Handled a b → Pid1OwnSlotsBack s.external a → Pid1OwnSlotsBack s.external b :=
    fun _ _ h prev => prev.trans (.of_replied h.replied)
  rcases rest with fields | remaining
  · rcases List.mem_cons.mp fields with dup | fields
    · -- dup2 (33): only a child issues it, touching its own fileTable ≠ init.fileTable
      have nr : Engine.syscallNumber call.entry.context = 33 := BitVec.eq_of_toNat_eq dup
      have child : t ≠ pid1 := notPid1_of_notAllowed (by rw [dup]; decide)
      obtain ⟨init, initFound, _⟩ := mi.pid1.pid1Process.task
      have diff : init.fileTable ≠ call.task.fileTable :=
        (mi.childFds.own t call.task init child found initFound).symm
      rw [nr] at ran
      refine (Walk.dispatch_keeps (Φ := Pid1OwnSlotsBack s.external) (post := fun _ => True)
        (handler := Handler.returning fun raw =>
          Files.Dup2.execute (Files.Dup2.Arguments.decode raw)) rfl sweep (fun body => ?_) ran).1
      obtain ⟨_, inner, _⟩ := Walk.returning_run body
      refine ⟨?_, trivial⟩
      rcases Installs.dup2_run _ inner with same | placed
      · rw [same]; exact .refl _
      · obtain ⟨table, caller, d, _, callerFound, _, how⟩ := placed
        have sameTask : call.task = caller := by
          simpa [KernelData.currentTask?, current, found] using callerFound
        subst sameTask
        let k1 := s.external.modifyFileTable call.task.fileTable
          (·.insert (Files.Dup2.Arguments.decode (Engine.syscallArguments call.entry.context)).newDescriptor.toNat
            ⟨d.entry.openFileId, false⟩)
        have step1 : Pid1OwnSlotsBack s.external k1 :=
          modifyFileTable_other_pid1OwnSlotsBack s.external initFound diff _
        rcases how with same | ⟨released, es, released_ok⟩
        · rw [same]; exact step1
        · have socks1 : OnlyVsockSockets k1 := fun id sock got => mi.sockets id sock got
          exact step1.trans (.of_kept (Quiet.releaseChecked socks1 released_ok).kept)
    rcases List.mem_cons.mp fields with sock | fields
    · -- socket (41): ruled out for PID 1 by `other`, for children by `pending_number`
      exact absurd (by rw [sock]; decide) (other (isPid1_of_childForbidden (by rw [sock]; decide)))
    rcases List.mem_cons.mp fields with arch | fields
    · -- arch_prctl (158): handled or updates caller's saved entry only
      have nr : Engine.syscallNumber call.entry.context = 158 := BitVec.eq_of_toNat_eq arch
      rw [nr] at ran
      refine (Walk.dispatch_keeps (Φ := Pid1OwnSlotsBack s.external) (post := fun _ => True)
        (handler := Handler.returning fun raw =>
          growingStacks (ArchPrctl.execute (raw.arg1.setWidth 32) raw.arg2))
        rfl sweep (fun body => ?_) ran).1
      obtain ⟨_, inner, _⟩ := Walk.returning_run body
      refine ⟨?_, trivial⟩
      refine Installs.retry_fields (P := Pid1OwnSlotsBack s.external)
        (Q := Pid1OwnSlotsBack s.external)
        (fun k id start count perms kind held =>
          held.trans (.of_kept (Quiet.grow k id start count perms kind).kept))
        (fun held ran' => ?_) (.refl _) inner
      rcases Installs.arch_run _ _ ran' with h | ⟨tid, task, entry, _, tf, eq⟩
      · exact held.trans (.of_replied h.replied)
      · rw [eq]
        exact held.trans (.of_back (.enter _ tid task entry tf))
    · -- pipe2 (293): ruled out for PID 1 by `other`, for children by `pending_number`
      have pipe : (Engine.syscallNumber call.entry.context).toNat = 293 := by simpa using fields
      exact absurd (by rw [pipe]; decide) (other (isPid1_of_childForbidden (by rw [pipe]; decide)))
  · have split : (Engine.syscallNumber call.entry.context).toNat = 2 ∨
        (Engine.syscallNumber call.entry.context).toNat = 59 ∨
        (Engine.syscallNumber call.entry.context).toNat = 57 ∨
        (Engine.syscallNumber call.entry.context).toNat = 231 := by
      simp only [openReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at remaining ⊢
      omega
    rcases split with opens | exec | fork | group
    · -- open (2): caller is a child (by `other`), installing only in its own fileTable ≠ init.fileTable
      have nr : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq opens
      have child : t ≠ pid1 := fun eq => other eq (by rw [opens]; decide)
      obtain ⟨init, initFound, _⟩ := mi.pid1.pid1Process.task
      have diff : init.fileTable ≠ call.task.fileTable :=
        (mi.childFds.own t call.task init child found initFound).symm
      rw [nr] at ran
      refine (Walk.dispatch_keeps (Φ := Pid1OwnSlotsBack s.external) (post := fun _ => True)
        (handler := Handler.returning fun raw =>
          growingStacks (Files.Open.execute (Files.Open.Arguments.decode raw)))
        rfl sweep (fun body => ?_) ran).1
      obtain ⟨_, inner, _⟩ := Walk.returning_run body
      refine ⟨?_, trivial⟩
      refine Installs.retry_fields (P := fun g => Quiet s.external g)
        (Q := Pid1OwnSlotsBack s.external)
        (fun g id start count perms kind held =>
          held.trans (Quiet.grow g id start count perms kind))
        (fun {ctx l v} held ran' => ?_) (.refl _) inner
      obtain ⟨rs, choice, ⟨_, read⟩, actual, _⟩ :=
        Files.open_run_effect (request := (Files.Open.Arguments.decode
          (Engine.syscallArguments call.entry.context)).toRequest) ran'
      obtain ⟨_, caller, cur, _, tableId, _⟩ := Files.open_resources_of_ok read
      have taskG : ctx.kernel.task? t = some call.task := by
        simpa only [KernelData.task?, held.tasks] using found
      have curG : ctx.kernel.current = some t := held.current.trans current
      obtain rfl : call.task = caller := by
        simpa [KernelData.currentTask?, curG, taskG] using cur
      rw [actual]
      rcases Opens.effect_shape choice with quiet | ⟨mid, fd, target, quiet, eq⟩
      · exact .of_kept (held.trans quiet).kept
      · rw [eq, tableId]
        have initMid : mid.task? pid1 = some init := by
          simpa only [KernelData.task?, (held.trans quiet).tasks] using initFound
        exact (Pid1OwnSlotsBack.of_kept (held.trans quiet).kept).trans
          (installOpenFile_other_pid1OwnSlotsBack mid initMid diff fd _ _)
    · -- execve (59): only the lone child issues it, replacing its own table/space
      have nr : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq exec
      have child : t ≠ pid1 := notPid1_of_notAllowed (by rw [exec]; decide)
      obtain ⟨_, alone, init, initFound, holds, differs, apart⟩ :=
        ChildCases.childApart mi found child
      obtain ⟨_, facts⟩ := mi.procs
      obtain ⟨_, _, ⟨_, tableOf⟩, _⟩ := task_resources facts.tasks initFound holds
      have leader : call.task.process.leaderTid = t := by
        rw [facts.leaders t call.task found]; rfl
      rw [nr] at ran
      refine (Walk.dispatch_keeps (Φ := Pid1OwnSlotsBack s.external) (post := fun _ => True)
        (handler := fun raw => growingStacks (Execve.execute raw)) rfl sweep (fun body => ?_) ran).1
      refine ⟨?_, trivial⟩
      refine Walk.retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
        (Q := fun _ g => Pid1OwnSlotsBack s.external g)
        (fun g id start count perms kind held =>
          ⟨held.1.trans (Quiet.grow g id start count perms kind),
            fun sid sock got => held.2 sid sock (grow_socket g id start count perms kind sid ▸ got)⟩)
        (fun {ctx l v} held stage => ?_) ⟨.refl _, mi.sockets⟩ body
      obtain ⟨quiet, socks⟩ := held
      have lookup : ∀ x, ctx.kernel.task? x = s.external.task? x := fun x => by
        simp only [KernelData.task?, quiet.tasks]
      have res := exec_execute_pid1OwnSlotsBack (init := init) socks
        (quiet.current.trans current) ((lookup t).trans found) child leader
        (fun other t' got => alone other t' ((lookup other).symm.trans got))
        (fun other t' got same => by
          rcases alone other t' ((lookup other).symm.trans got) with mine | isInit
          · exact mine
          · subst isInit
            obtain rfl : init = t' :=
              Option.some.inj (initFound.symm.trans ((lookup _).symm.trans got))
            exact (apart same).elim)
        ((lookup _).trans initFound) apart holds differs
        (by rw [show ctx.kernel.fileTable? init.fileTable = s.external.fileTable? init.fileTable
              from by simp only [KernelData.fileTable?, quiet.tables], tableOf]; rfl)
        rfl stage
      exact (Pid1OwnSlotsBack.of_kept quiet.kept).trans res
    · -- fork (57): only PID 1 issues it, leaving PID 1's own table and openFiles intact
      have nr : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq fork
      have isInit : t = pid1 := isPid1_of_childForbidden (by rw [fork]; decide)
      subst isInit
      obtain ⟨_, facts⟩ := mi.procs
      obtain ⟨init, initFound, _, initAlive, _⟩ := mi.pid1.pid1Process.task
      obtain rfl : init = call.task := Option.some.inj (initFound.symm.trans found)
      obtain ⟨⟨proc, procOf⟩, ⟨parent, spaceOf⟩, ⟨files, tableOf⟩, ⟨fs, fsOf⟩⟩ :=
        task_resources facts.tasks found (by simp [Task.holdsResources, initAlive])
      have currentTask : s.external.currentTask? = some call.task := by
        simp [KernelData.currentTask?, current, found]
      rw [nr] at ran
      refine (Walk.dispatch_keeps (Φ := Pid1OwnSlotsBack s.external) (post := fun _ => True)
        (handler := Handler.returning fun _ => Fork.execute) rfl sweep (fun body => ?_) ran).1
      obtain ⟨_, inner, _⟩ := Walk.returning_run body
      refine ⟨?_, trivial⟩
      rcases Forks.fork_run
          (c := { kernel := s.external, answers := answers, cpu := Engine.cpuInfo P })
          current currentTask phase
          (by unfold KernelData.currentProcess?; rw [currentTask]; exact procOf)
          (by unfold KernelData.currentSpace?; rw [currentTask]; exact spaceOf)
          (by unfold KernelData.currentFileTable?; rw [currentTask]; exact tableOf)
          (fs := fs) (by unfold KernelData.currentFsContext?; rw [currentTask]; exact fsOf)
          inner with
        same | ⟨n, child, group, made⟩
      · rw [same]; exact .refl _
      · exact fork_made_pid1OwnSlotsBack made found tableOf
    · -- exit_group (231): lone child departs
      obtain ⟨departs, _⟩ :=
        ChildCases.childExitGroupDeparts inv mi call (BitVec.eq_of_toNat_eq group) ran
      exact .of_departs departs

/-- The slot table on the kernel of a handler outside the closed census. -/
theorem slots_replyRest {h s w answers t r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (source : Extra.ChildSource s) (call : KernelData.PendingSyscall s.external t)
    (pending : s.external.pendingSyscall? t = some call)
    (rest : (Engine.syscallNumber call.entry.context).toNat ∈ fieldReplyNumbers ∨
      (Engine.syscallNumber call.entry.context).toNat ∈ openReplyNumbers)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1OwnSlotsBack s.external r.kernel ∨ Pid1FdsSlots {s with external := r.kernel} := by
  by_cases install : t = pid1 ∧ (Engine.syscallNumber call.entry.context).toNat ∈ [2, 41, 293]
  · obtain ⟨rfl, number⟩ := install
    exact .inr
      (slots_replyInstall inv mi source call (pid1InstallSite inv mi sites call) number ran)
  · exact .inl (slots_replyOther inv mi call rest (fun init number => install ⟨init, number⟩) ran)

/-- Reply leaf of the slot table, one stage of an exit (`Syscalls.advanceExit`). -/
theorem slots_replyExit {h s w answers t task work r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (current : s.external.current = some t)
    (found : s.external.task? t = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) =
      .ok r) : Pid1SlotsBack s.external r.kernel := by
  obtain ⟨departs, _⟩ := ChildCases.childExitDeparts inv mi current found phase ran
  refine ⟨departs.tables, departs.files, fun new got => ?_⟩
  obtain ⟨old, was, _, table, _⟩ := departs.tasks pid1 new got
  exact ⟨old, was, table⟩

/-- Reply leaf of the slot table, the completion of an `execve` (`Syscalls.finishExec`). -/
theorem slots_replyExec {h s w answers t task r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (current : s.external.current = some t)
    (found : s.external.task? t = some task) (phase : task.phase = .exec)
    (ran : Syscalls.runOutcome s.external answers Syscalls.finishExec (Engine.cpuInfo P) = .ok r) :
    Pid1SlotsBack s.external r.kernel := by
  have _ := inv
  have _ := current
  have _ := ran
  exact (ChildCases.noExecPhase mi found phase).elim

/-- The slot table on the kernel a pending call's handler returns. -/
theorem slots_replyHandler {h s w answers t r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (source : Extra.ChildSource s) (call : KernelData.PendingSyscall s.external t)
    (pending : s.external.pendingSyscall? t = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1FdsSlots {s with external := r.kernel} := by
  have census : (Engine.syscallNumber call.entry.context).toNat ∈ childReplyNumbers := by
    by_cases init : t = Spec.Gate.pid1
    · subst init
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      have measured := mi.pid1Ctx.pending found phase
      obtain ⟨pc, _, registers⟩ := measured
      exact pid1_reply_census _ registers.1.allowed
    · exact child_reply_census _ (mi.childCalls.pending_number init call)
  rcases child_reply_census_split _ census with closed | fields | remaining
  · have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    obtain ⟨handled, _⟩ := Handlers.closed ready mi.sockets (ChildCases.callerTargets mi call)
      (ChildCases.ioctlSite mi call) closed ran
    exact mi.fds.1.of_back (u := {s with external := r.kernel}) (.of_replied handled.replied)
  · rcases slots_replyRest inv mi sites source call pending (.inl fields) ran with back | «slots»
    · exact mi.fds.1.of_ownBack (u := {s with external := r.kernel}) back
    · exact «slots»
  · rcases slots_replyRest inv mi sites source call pending (.inr remaining) ran with back | «slots»
    · exact mi.fds.1.of_ownBack (u := {s with external := r.kernel}) back
    · exact «slots»

/-- The slot table across a reply: the branch split is `reply_cases`, the completion frame is
`ChildKept.complete`, and each branch's handler effect is a lemma or a leaf above. -/
theorem slots_step_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (source : Extra.ChildSource s) (step : Engine.step P s (.reply answers) = .next u es) : Pid1FdsSlots u := by
  have finish {t r} («slots» : Pid1FdsSlots {s with external := r.kernel}) (effect : ReplyEffect s r)
      (done : Engine.completeSyscall P s t r = .next u es) : Pid1FdsSlots u :=
    Pid1FdsSlots.of_back (s := {s with external := r.kernel}) «slots»
      (.of_kept (ChildKept.complete effect.ready effect.kept done))
  rcases reply_cases (fun tid task found => mi.seccomp tid task found) step with
    ⟨idle, next, got, rfl⟩ |
    ⟨t, current, ⟨call, r, pending, ran, done⟩ | ⟨task, work, r, found, phase, ran, done⟩ |
      ⟨task, r, found, phase, ran, done⟩ | ⟨task, context, address, result, found, phase, ran, done⟩⟩
  · exact mi.fds.1.of_back (u := {s with external := next}) (.of_kept (ChildKept.notify got))
  · exact finish (slots_replyHandler inv mi sites source call pending ran)
      (ChildCases.childReplyHandler inv mi source call pending ran) done
  · exact finish
      (mi.fds.1.of_back (u := {s with external := r.kernel})
        (slots_replyExit inv mi current found phase ran))
      (ChildCases.childReplyExit inv mi current found phase ran) done
  · exact finish
      (mi.fds.1.of_back (u := {s with external := r.kernel})
        (slots_replyExec inv mi current found phase ran))
      (ChildCases.childReplyExec inv mi current found phase ran) done
  · obtain ⟨rows, live⟩ := (Walk.run_action (Walk.cloneStart address) ran).started t
    have ready := live
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    have frame := ChildKept.default_delivery
      (s := {context.installUser s with
        external := result.kernel.modifyTask t fun task => {task with phase := .user}})
      ready done
    exact mi.fds.1.of_back
      ((Pid1SlotsBack.of_replied rows).trans (.of_kept frame))

/-- Resume leaf of the slot table: a blocked call's wait handler (`Syscalls.resume`) gives PID 1
no new descriptor. -/
theorem slots_step_resume {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    Pid1SlotsBack s.external u.external := by
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨task, entry, wait, found, _, _, made⟩ :=
    Resume.resume_rows ready mi.sockets (ChildCases.reachedWaits inv mi tid) ran
  refine ⟨made.tables, made.files, fun new got => ?_⟩
  by_cases same : pid1 = tid
  · subst same
    exact ⟨task, found, (made.self new got).2.1⟩
  · obtain ⟨old, was, keeps⟩ := made.others pid1 new same got
    exact ⟨old, was, keeps.2.1⟩

/-! ## The call-site half -/

/-- Scheduling the task that is already current changes nothing. -/
theorem schedule_current_same {p : Machine.Platform} {s u : KernelState} {tid es}
    (current : s.external.current = some tid)
    (step : Engine.step p s (.schedule tid) = .next u es) : u = s := by
  simp only [Engine.step, current, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
    Engine.schedule, Id.run] at step
  split at step
  · rename_i target _
    cases ph : target.task.phase <;> simp [ph] at step <;>
      exact (Step.Result.next.inj step).1.symm
  · contradiction

/-- When an instruction or a context restore first exposes the
fork SYSCALL, the parent's source file table still holds the input pipe reader in
slot 2 and the output pipe writer in slot 5 with their original access modes.
The fork-prelude certificate tracks the CPU through this arrival. The descriptor
witness comes from the three pipe allocations and intervening closes. -/
theorem forkArrivalDescriptors {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (turn : (∃ tid, d = .schedule tid) ∨ (∃ inputs, d = .run inputs))
    (step : Engine.step P s d = .next u es)
    (arrives : ¬ (Control.selected s ∧ s.RIP = 0x400214 ∧ s.regValue .rax = 57))
    (selected : Control.selected u) (pc : u.RIP = 0x400214) (nr : u.regValue .rax = 57) :
    ForkDescriptors s := by
  have _ := inv
  have _ := mi
  exact sites.forkArrival turn step arrives selected pc nr

private theorem fork_after_frame {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (turn : (∃ tid, d = .schedule tid) ∨ (∃ inputs, d = .run inputs))
    (step : Engine.step P s d = .next u es) (rows : Pid1SlotsBack s.external u.external)
    (tables : u.external.fileTables = s.external.fileTables)
    (opened : u.external.openFiles = s.external.openFiles) : ForkPipeStatuses u := by
  intro selected pc nr
  apply ForkDescriptors.forth _ rows tables opened selected
  by_cases already : Control.selected s ∧ s.RIP = 0x400214 ∧ s.regValue .rax = 57
  · exact mi.fds.2.2.2 already.1 already.2.1 already.2.2
  · exact forkArrivalDescriptors inv mi sites turn step already selected pc nr

/-- Schedule leaf of the call-site half, a switch to another task: the switch keeps PID 1's held
descriptions, and a parked PID 1 scheduled back to the fork call still holds its pipe ends. -/
theorem calls_schedule_switch {h s w u es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (other : s.external.current ≠ some tid)
    (step : Engine.step P s (.schedule tid) = .next u es) : Pid1CallFds u := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have frame := ScheduleRows.schedule ready step
  exact ⟨schedule_writes mi step, schedule_ioctl mi other step,
    fork_after_frame inv mi sites (.inl ⟨tid, rfl⟩) step
      (.of_kept (ChildKept.schedule ready step))
      frame.tables frame.opened⟩

theorem calls_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (step : Engine.step P s (.schedule tid) = .next u es) : Pid1CallFds u := by
  by_cases current : s.external.current = some tid
  · obtain rfl := schedule_current_same current step
    exact ⟨mi.fds.2.1, mi.fds.2.2.1, mi.fds.2.2.2⟩
  · exact calls_schedule_switch inv mi sites current step

/-- Resume leaf of the call-site half. -/
theorem calls_step_resume {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    Pid1CallFds u := by
  exact Sub.KfFields.CallDescriptors.calls_resume mi step

/-! ## The field -/

theorem fds_step_schedule {h s w u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sites : Sub.Pid1OpenSites.SiteFacts h s)
    (step : Engine.step P s (.schedule tid) = .next u es) : Pid1Fds u :=
  .of_halves (slots_step_schedule mi step) (calls_step_schedule inv mi sites step)

theorem fds_step_resume {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) : Pid1Fds u :=
  .of_halves (mi.fds.1.of_back (slots_step_resume inv mi step)) (calls_step_resume inv mi step)

end Pid1Cases

end ProvableZdr.Gate.Proof
