import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelFileDefs
import ProvableZdr.Gate.Proof.Files.CreateReply
import ProvableZdr.Gate.Proof.Files.History
import ProvableZdr.Gate.Proof.Pid1Prov.SavedSource
import ProvableZdr.Gate.Proof.Pid1Prov.Open
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialHistory
import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Contracts.Cleanup.OpenDispatch
import ProvableZdr.Gate.Contracts.Cleanup.Lookup
import ProvableZdr.Gate.Proof.Files.WeightsFrame
import ProvableZdr.Gate.Proof.Files.WeightsWriters
import ProvableZdr.Gate.Proof.Files.WeightsWriteTasks
import ProvableZdr.Gate.Contracts.Cleanup.History

/-! # PID 1's model-file writers (`ModelWriterReplies`) and the whole model file

`ModelWriterReplies` (`ModelFileDefs.lean`) is the `ModelWriter` half of
`FileRowReplies`. A `ModelWriter` reply is PID 1's creating open of `/m` (flags `0x800c1`, gate
site `0x4003b0`), its truncating reopen (`0x80201`, site `0x4003d0`) or a `write` through a
description on inode 7.

* `modelWriterReplies_holds` takes three named external premises: `Pid1Umask`,
  `Pid1ModelWrites` and `Pid1ModelResumes`.
  * The creating open uses `Files.create_reply_contract`.
  * The truncating reopen uses `truncateReply`: the open choice redone with exact kernels
    (`TruncFrame`).
  * The writes use the main proof's WEIGHTS write path, with SIGXFSZ dropped by `MachineInv.defaultActions`.
* `modelFileWhole_of` (no holes in `/m`) is a `SourceFacts.carriedEdges` induction. It takes the
  two writer premises. A write at or below the size allocates every page it covers
  (`writeFile_whole`), the creating open gives empty contents, and the truncating reopen gives
  size 0. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Quiet
open LinuxUser.Machine Census.Prov

namespace ModelFile

/-! ### The observed call of a reply edge -/

/-- The call of a reply edge is the caller's pending syscall. -/
theorem call_of_reply {s u : KernelState} {answers es tid c}
    (call : KernelData.PendingSyscall s.external tid) (cur : s.external.current = some tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) :
    c.tid = tid ∧ c.nr = (Engine.syscallNumber call.entry.context).toNat ∧
      c.args = Engine.syscallArguments call.entry.context := by
  simp only [Edge.call, cur, pending, Option.bind_eq_bind, Option.pure_def,
    Option.bind_some] at observed
  cases Option.some.inj observed
  exact ⟨rfl, rfl, rfl⟩

/-! ### PID 1's saved `open` arguments, from the gate table -/

private def checkModelOpen (pc : Nat) : Bool :=
  match wrapperState pc with
  | none => false
  | some w => decide (pc ≠ 0x401450 ∧ pc ≠ 0x401458 ∧ w.issue ∉ childIssues) &&
    match w.registers .rdi, w.registers .rsi with
    | .literal p, .literal f =>
      (f != 0x800c1 || (p == 0x4070ef && (match w.registers .rdx with
        | .literal m => m == 0x124
        | _ => false))) && (f != 0x80201 || (p == 0x4070ef && (match w.registers .rdx with
          | .literal m => m == 0
          | _ => false)))
    | _, _ => false

private theorem checkedModelOpen :
    ∀ row ∈ Coverage.syscallRows, row.2 = 2 → checkModelOpen row.1 = true := by
  decide +kernel

private theorem openRows_parent :
    ∀ p ∈ Coverage.syscallRows, p.2 = 2 → p.1 ∉ childIssues := by
  decide +kernel

/-- The measured wrappers fix the pathname pointer of both `/m` opens and the mode of the
creating one. -/
theorem modelOpenArgs_of_table {h s} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (facts : HoldsAt gateTable h s (Pid1Prov.savedIssueContext call.entry)) :
    ((Engine.syscallArguments call.entry.context).arg2 = 0x800c1 →
      (Engine.syscallArguments call.entry.context).arg1 = 0x4070ef ∧
        (Engine.syscallArguments call.entry.context).arg3 = 0o444) ∧
    ((Engine.syscallArguments call.entry.context).arg2 = 0x80201 →
      (Engine.syscallArguments call.entry.context).arg1 = 0x4070ef ∧
        (Engine.syscallArguments call.entry.context).arg3 = 0) := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨pc, _, ret, measured, _⟩ :=
    Coverage.pid1SiteNumbers_of_ctx mi.pid1Ctx _ _ found phase 2 (by rw [number]; rfl)
  let ctx := Pid1Prov.savedIssueContext call.entry
  have ipc : ctx.RIP = pc := by
    change call.entry.returnPoint.rip - 2 = pc
    rw [ret]
    exact BitVec.add_sub_cancel _ _
  have good := checkedModelOpen _ measured rfl
  obtain ⟨c, mem, vals, _⟩ := cases_of_table facts
  change c ∈ casesAt ctx.RIP.toNat at mem
  rw [ipc] at mem
  cases where_ : wrapperState pc.toNat with
  | none => simp [checkModelOpen, where_] at good
  | some w =>
    simp only [checkModelOpen, where_, Bool.and_eq_true, decide_eq_true_eq] at good
    obtain ⟨⟨first, last, parent⟩, ok⟩ := good
    simp only [casesAt, first, last, or_self, ite_false, where_, wrapperCases, parent,
      List.mem_singleton] at mem
    subst c
    cases path : w.registers .rdi <;> cases flags : w.registers .rsi <;>
      simp only [path, flags, Bool.false_eq_true, Bool.and_eq_true] at ok
    next p f =>
      have ptr : (Engine.syscallArguments call.entry.context).arg1.toNat = p :=
        literal_of_facts vals path
      have fl : (Engine.syscallArguments call.entry.context).arg2.toNat = f :=
        literal_of_facts vals flags
      obtain ⟨create, trunc⟩ := ok
      constructor
      · intro is
        rw [is] at fl
        have f_eq : f = 0x800c1 := by rw [← fl]; rfl
        subst f_eq
        simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at create
        obtain ⟨p_eq, mode⟩ := create
        subst p_eq
        refine ⟨BitVec.eq_of_toNat_eq (by rw [ptr]; rfl), ?_⟩
        cases md : w.registers .rdx with
        | literal m =>
          rw [md] at mode
          have m_eq : m = 0x124 := by simpa using mode
          subst m_eq
          have v : (Engine.syscallArguments call.entry.context).arg3.toNat = 0x124 :=
            literal_of_facts vals md
          exact BitVec.eq_of_toNat_eq (by rw [v]; rfl)
        | _ => rw [md] at mode; simp at mode
      · intro is
        rw [is] at fl
        have f_eq : f = 0x80201 := by rw [← fl]; rfl
        subst f_eq
        simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at trunc
        obtain ⟨p_eq, zero⟩ := trunc
        subst p_eq
        refine ⟨BitVec.eq_of_toNat_eq (by rw [ptr]; rfl), ?_⟩
        cases md : w.registers .rdx with
        | literal m =>
          rw [md] at zero
          have m_eq : m = 0 := by simpa using zero
          subst m_eq
          have v : (Engine.syscallArguments call.entry.context).arg3.toNat = 0 :=
            literal_of_facts vals md
          exact BitVec.eq_of_toNat_eq (by rw [v]; rfl)
        | _ => rw [md] at zero; simp at zero

/-- The saved arguments of PID 1's pending `open`, through the source archive. -/
theorem modelOpenArgs {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = 2) :
    ((Engine.syscallArguments call.entry.context).arg2 = 0x800c1 →
      (Engine.syscallArguments call.entry.context).arg1 = 0x4070ef ∧
        (Engine.syscallArguments call.entry.context).arg3 = 0o444) ∧
    ((Engine.syscallArguments call.entry.context).arg2 = 0x80201 →
      (Engine.syscallArguments call.entry.context).arg1 = 0x4070ef ∧
        (Engine.syscallArguments call.entry.context).arg3 = 0) := by
  obtain ⟨_, held, tag⟩ := pendingSyscall_lookup call
  obtain ⟨pc, _, ret, row, _⟩ :=
    Coverage.pid1SiteNumbers_of_ctx src.machine.pid1Ctx _ _ held tag 2 (by rw [number]; rfl)
  have parent : (Pid1Prov.savedIssueContext call.entry).RIP.toNat ∉ childIssues := by
    change (call.entry.returnPoint.rip - 2).toNat ∉ childIssues
    rw [ret]; change (pc + 2 - 2).toNat ∉ childIssues
    rw [BitVec.add_sub_cancel]; exact openRows_parent _ row rfl
  have facts := Pid1Prov.savedTable_of_parent inv src.extra.transfers src.prefixMachine
    ⟨_, held, Or.inl tag⟩ parent
  exact modelOpenArgs_of_table src.machine call number facts


/-! ### The creating open (`0x800c1`) -/

/-- The pending call behind an observed reply of the current task. -/
theorem pending_of_reply {s u : KernelState} {answers es c}
    (observed : (Edge.mk s (.reply answers) u es).call = some c) :
    s.external.current = some c.tid ∧ ∃ call : KernelData.PendingSyscall s.external c.tid,
      s.external.pendingSyscall? c.tid = some call ∧
      c.nr = (Engine.syscallNumber call.entry.context).toNat ∧
      c.args = Engine.syscallArguments call.entry.context := by
  have cur : s.external.current = some c.tid := Files.actor_of_call observed
  refine ⟨cur, ?_⟩
  cases hp : s.external.pendingSyscall? c.tid with
  | none => simp [Edge.call, cur, hp] at observed
  | some call =>
    obtain ⟨_, nr, args⟩ := call_of_reply call cur hp observed
    exact ⟨call, rfl, nr, args⟩

/-- PID 1's credentials at a pending call are root's, through the archived machine facts. -/
theorem pid1_root {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) :
    ∀ t, s.external.task? pid1 = some t → t.credentials.fsuid = 0 ∧ t.credentials.fsgid = 0 := by
  intro t found
  have cred := Sub.KfFields.Pid1Credentials.of_prefix inv src.prefixMachine call
  obtain ⟨_, held, _⟩ := pendingSyscall_lookup call
  cases Option.some.inj (held.symm.trans found)
  rw [cred]
  exact ⟨rfl, rfl⟩

/-- While `/m` is absent no edge has allocated an inode and the allocator cursor is free. -/
theorem create_free {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    s.external.fileSystem.metadata.get? 7 = none →
      h.countP Files.allocated = 0 ∧ s.external.fileIdInUse s.external.fileSystem.nextFile = false := by
  intro absent
  obtain ⟨count, _⟩ := Files.allocator_history inv.reached (fun e mem => (inv.edges e mem).files)
  have seven := src.extra.modelCursor.absent absent
  have eq : 7 + h.countP Files.allocated = 7 + 0 := count.symm.trans seven
  refine ⟨Nat.add_left_cancel eq, ?_⟩
  cases used : s.external.fileIdInUse s.external.fileSystem.nextFile with
  | false => rfl
  | true => exact (Nat.lt_irrefl _ (src.extra.modelCursor.refs.ids _ used)).elim

end ModelFile

/-- Premise (no shared frame states `fsContexts`): PID 1's file-creation mask
keeps its boot value `0o022` (`Files.boot_files`). True: no permitted call of any task sets a
mask (`umask` is in no permitted set), and `fork` copies the context of its parent. -/
def Pid1Umask : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
    ∀ t fs, s.external.task? pid1 = some t → s.external.fsContext? t.fsContext = some fs →
      fs.umask = 0o022

namespace ModelFile

/-- The creating open of `/m` keeps the only-model-file clause. -/
theorem createReply (umask : Pid1Umask) {h s w u es answers c}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 2) (flags : c.args.arg2 = 0x800c1) :
    OnlyModelFile ⟨s, .reply answers, u, es⟩ := by
  obtain ⟨tid, n, a, r⟩ := c
  dsimp only at pid nr flags
  subst pid
  obtain ⟨_, call, _, cnr, cargs⟩ := pending_of_reply observed
  dsimp only at cnr cargs
  have number : Engine.syscallNumber call.entry.context = 2 :=
    BitVec.eq_of_toNat_eq (by rw [← cnr, nr]; rfl)
  obtain ⟨create, _⟩ := modelOpenArgs inv src call number
  obtain ⟨ptr, mode⟩ := create (cargs ▸ flags)
  rw [← cargs] at ptr mode
  exact Files.create_reply_contract inv step observed rfl nr flags ptr mode
    (pid1_root inv src call) (umask inv src) (create_free inv src)

end ModelFile


/-! ### The truncating reopen (`0x80201`)

The main proof's `Cleanup.truncate_choice_outcome` keeps only the size of `/m` after a successful choice.
`OnlyModelFile` needs the whole tree, so `truncate_choice_frame` redoes the case split with the
exact kernels: unchanged, `truncateFileContents 7 0` (a late failure), or `truncateFile 7 0` with a
descriptor installed. A truncation to size 0 writes no backing byte and leaves `/m` with no more
pages than it had. -/

namespace ModelFile

open LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The root accounting of `OnlyModelFile`'s capacity conjunct. -/
abbrev charge (fs : FileSystem) : Nat :=
  fs.contents.toList.foldl (fun n pair => n + pair.2.pages.length * BackingStore.pageSize) 0

theorem charge_setContents_le {fs : FileSystem} {c c' : FileContents}
    (found : fs.contents.get? 7 = some c) (le : c'.pages.length ≤ c.pages.length) :
    charge (fs.setContents 7 c') ≤ charge fs := by
  let bytes := fun (p : FileId × FileContents) => p.2.pages.length * BackingStore.pageSize
  have weigh (xs : List (FileId × FileContents)) :
      (xs.map bytes).sum = xs.foldl (fun n p => n + bytes p) 0 := by
    rw [List.sum_eq_foldl_nat, List.foldl_map]
  have same : fs.contents.toList = (fs.contents.insert 7 c).toList := by
    apply Std.TreeMap.Equiv.toList_eq
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro i
    by_cases atModel : i = 7
    · subst i; simpa using found
    · simp [Std.TreeMap.getElem?_insert, Ne.symm atModel]
  change (fs.contents.insert 7 c').toList.foldl (fun n p => n + bytes p) 0 ≤
    fs.contents.toList.foldl (fun n p => n + bytes p) 0
  rw [same, ← weigh, ← weigh]
  have p1 := (Std.TreeMap.toList_insert_perm (t := fs.contents) (k := 7) (v := c')).map bytes
  have p2 := (Std.TreeMap.toList_insert_perm (t := fs.contents) (k := 7) (v := c)).map bytes
  rw [p1.sum_nat, p2.sum_nat, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
  have small : bytes (7, c') ≤ bytes (7, c) := Nat.mul_le_mul_right _ le
  omega

private theorem keepPages_zero (pages : Std.TreeMap Nat BackingStore.PageId compare) :
    (privconst% LinuxUser.FileSystem.Operations LinuxUser.keepPages) pages 0 = {} := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.FileSystem.Operations `LinuxUser.keepPages))))
  apply List.foldlRecOn (motive := fun (kept : Std.TreeMap Nat BackingStore.PageId compare) =>
    kept = {})
  · rfl
  · intro kept ih x _
    obtain ⟨i, p⟩ := x
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact ih

/-- A truncation to size 0 keeps the backing store, gives known size-0 contents, and drops pages. -/
theorem truncate_zero (b : BackingStore) (c : FileContents) :
    (c.truncate b 0).1 = b ∧ ∃ pages, (c.truncate b 0).2 = .known 0 pages ∧
      (FileContents.known 0 pages).pages.length ≤ c.pages.length := by
  cases c with
  | unknown _ => exact ⟨rfl, {}, rfl, by simp [FileContents.pages]⟩
  | known size pages =>
    by_cases zero : size ≤ 0
    · obtain rfl : size = 0 := Nat.le_zero.mp zero
      exact ⟨rfl, pages, rfl, Nat.le_refl _⟩
    · simp only [FileContents.truncate, zero, ↓reduceIte]
      refine ⟨rfl, _, rfl, ?_⟩
      rw [show (0 + BackingStore.pageSize - 1) / BackingStore.pageSize = 0 by decide, keepPages_zero]
      simp [FileContents.pages]

private theorem fillHoles_empty (k : KernelData) (id : FileId) (indices : List Nat) {pages}
    (empty : k.fileSystem.contents.get? id = some (.known 0 pages)) :
    k.fillHoles id indices = k := by
  induction indices with
  | nil => rfl
  | cons n rest ih =>
    unfold KernelData.fillHoles
    simp only [List.foldl_cons, empty, show BackingStore.pageCount 0 = 0 by rfl,
      Nat.zero_le, decide_true, Bool.true_or, ↓reduceIte]
    exact ih

/-- Synchronising mappings with size-0 contents changes only address spaces. -/
theorem sync_empty_frame (k : KernelData) (id : FileId) {pages}
    (empty : k.fileSystem.contents.get? id = some (.known 0 pages)) :
    (k.syncFile id).fileSystem = k.fileSystem ∧ (k.syncFile id).backing = k.backing := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · rw [fillHoles_empty k id _ empty]
    split <;> exact ⟨rfl, rfl⟩

/-- Removing set-ID privileges from mode `0o444` changes nothing. -/
theorem removePrivileges_444 (md : FileMetadata) (cred : Credentials) (mode : md.mode = 0o444) :
    md.removePrivileges cred = md := by
  have keep : ∀ x : BitVec 32, (x = FileMode.S_ISGID ∨ x = 0) →
      md.mode &&& ~~~(FileMode.S_ISUID ||| x) = md.mode := by
    rintro x (rfl | rfl) <;> rw [mode] <;> decide
  unfold FileMetadata.removePrivileges
  split
  · rfl
  · dsimp only
    split
    · rw [keep _ (.inl rfl)]
    · rw [keep _ (.inr rfl)]

/-- What a truncating reopen keeps of the file system: everything but `/m`'s contents, which
are unchanged or emptied to size 0 with no more pages. -/
structure TruncFrame (k K : KernelData) : Prop where
  dirs : K.fileSystem.directories = k.fileSystem.directories
  next : K.fileSystem.nextFile = k.fileSystem.nextFile
  metadata : ∀ i, K.fileSystem.metadata.get? i = k.fileSystem.metadata.get? i
  others : ∀ i, i ≠ 7 → K.fileSystem.contents.get? i = k.fileSystem.contents.get? i
  backing : K.backing = k.backing
  charge : charge K.fileSystem ≤ charge k.fileSystem
  model : K.fileSystem.contents.get? 7 = k.fileSystem.contents.get? 7 ∨
    ∃ pages, K.fileSystem.contents.get? 7 = some (.known 0 pages)

theorem TruncFrame.refl (k : KernelData) : TruncFrame k k :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, Nat.le_refl _, .inl rfl⟩

theorem TruncFrame.congr {k K L : KernelData} (frame : TruncFrame k K)
    (fs : L.fileSystem = K.fileSystem) (back : L.backing = K.backing) : TruncFrame k L := by
  obtain ⟨d, n, m, o, b, c, md⟩ := frame
  exact ⟨fs ▸ d, fs ▸ n, fs ▸ m, fs ▸ o, back ▸ b, fs ▸ c, fs ▸ md⟩

theorem truncFrame_of_fs {k K : KernelData} {c : FileContents} {pages}
    (present : k.fileSystem.contents.get? 7 = some c)
    (fewer : (FileContents.known 0 pages).pages.length ≤ c.pages.length)
    (fs : K.fileSystem = k.fileSystem.setContents 7 (.known 0 pages)) (bk : K.backing = k.backing) :
    TruncFrame k K := by
  have empty : K.fileSystem.contents.get? 7 = some (.known 0 pages) := by
    rw [fs]; simp [FileSystem.setContents, Std.TreeMap.get?_eq_getElem?]
  refine ⟨by rw [fs]; rfl, by rw [fs]; rfl, fun _ => by rw [fs]; rfl, fun i ne => ?_, bk,
    by rw [fs]; exact charge_setContents_le present fewer, .inr ⟨pages, empty⟩⟩
  rw [fs]
  simp [FileSystem.setContents, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
    Ne.symm ne]

theorem truncFrame_contents (k : KernelData) {c : FileContents}
    (present : k.fileSystem.contents.get? 7 = some c) :
    TruncFrame k (k.truncateFileContents 7 0) := by
  obtain ⟨back, pages, resize, fewer⟩ := truncate_zero k.backing c
  unfold KernelData.truncateFileContents
  rw [present]
  dsimp only
  simp only [back, resize]
  refine truncFrame_of_fs present fewer (sync_empty_frame _ 7 (pages := pages) ?_).1
    (sync_empty_frame _ 7 (pages := pages) ?_).2 <;>
    simp [FileSystem.setContents, Std.TreeMap.get?_eq_getElem?]

theorem truncFrame_file (k : KernelData) (cred : Credentials) {c : FileContents}
    (present : k.fileSystem.contents.get? 7 = some c)
    (mode : ∀ md, k.fileSystem.metadata.get? 7 = some md → md.mode = 0o444) :
    TruncFrame k (k.truncateFile 7 0 cred) := by
  have base := truncFrame_contents k present
  unfold KernelData.truncateFile
  rw [present]
  dsimp only
  refine ⟨base.dirs, base.next, fun i => ?_, base.others, base.backing, base.charge, base.model⟩
  by_cases atModel : i = 7
  · subst i
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify_self,
      ← Std.TreeMap.get?_eq_getElem?, base.metadata]
    cases found : k.fileSystem.metadata.get? 7 with
    | none => rfl
    | some md => simp only [Option.map_some, removePrivileges_444 md cred (mode md found)]
  · have same := base.metadata i
    simp only [Std.TreeMap.get?_eq_getElem?] at same ⊢
    simp [Std.TreeMap.getElem?_modify, Ne.symm atModel, same]

theorem truncate_choice_frame {k : KernelData} {rs : Open.Resources}
    (target : ∀ path, Open.prepare k rs Cleanup.truncateRequest = .ready path → ∀ file md,
      Open.lookup k rs Cleanup.truncateRequest path = .existing file md → file = 7 ∧
        md.kind = .regular ∧ k.fileSystem.isDeviceNode file = false ∧
        (k.fileSystem.contents.get? file).isSome = true)
    (mode : ∀ md, k.fileSystem.metadata.get? 7 = some md → md.mode = 0o444)
    (choice : Open.Choice k rs Cleanup.truncateRequest) :
    TruncFrame k (Open.effect k rs Cleanup.truncateRequest choice).kernel := by
  cases choice with
  | created _ _ _ _ _ _ lookup _ _ => exact (Cleanup.truncate_not_creatable lookup).elim
  | openedExisting fd path copied file md lookup checked opened after opening =>
    obtain ⟨rfl, regular, node, existsContents⟩ := target path copied file md lookup
    obtain ⟨contents, present⟩ := Option.isSome_iff_exists.mp existsContents
    have openedPair : OpenTarget.file 7 = opened ∧ k = after := by
      simpa [Open.openTarget, regular, show Cleanup.truncateRequest.pathOnly = false from rfl]
        using opening
    obtain ⟨rfl, rfl⟩ := openedPair
    have base := truncFrame_file k rs.credentials present mode
    refine base.congr ?_ ?_
    · show ((if Cleanup.truncateRequest.truncates (k.fileSystem.isDeviceNode 7) &&
          md.kind == .regular then k.truncateFile 7 0 rs.credentials else k).installOpenFile
          _ _ _ _).fileSystem = _
      rw [node, regular]
      rfl
    · show ((if Cleanup.truncateRequest.truncates (k.fileSystem.isDeviceNode 7) &&
          md.kind == .regular then k.truncateFile 7 0 rs.credentials else k).installOpenFile
          _ _ _ _).backing = _
      rw [node, regular]
      rfl
  | failed err why =>
    cases why <;> try exact TruncFrame.refl k
    case createdAfterLookup =>
      exact (Cleanup.truncate_not_creatable
        ‹Open.lookup _ _ Cleanup.truncateRequest _ = .creatable _ _ _›).elim
    case truncation path copied file md lookup _ _ _ state =>
      cases state with
      | unchanged => exact TruncFrame.refl k
      | sizeChanged =>
        obtain ⟨eq, _, _, some⟩ := target path copied file md lookup
        subst file
        obtain ⟨c, present⟩ := Option.isSome_iff_exists.mp some
        exact truncFrame_contents k present

/-- A PID-1 call is never the boot edge: at boot PID 1 runs in user mode with no call pending. -/
theorem history_of_call {h s w d u es c} (inv : Invariant installed h s w)
    (observed : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) : h ≠ [] := by
  cases inv.reached with
  | @boot b _ ok loaded =>
    obtain ⟨current, pending, t, task, phase⟩ :=
      (privconst% ProvableZdr.Gate.Proof.Files.Caller ProvableZdr.Gate.Proof.Files.boot_user) loaded
    have actor := (Files.actor_of_call observed).trans (congrArg some pid)
    have missing := Option.isNone_iff_eq_none.mp pending
    cases d <;> try contradiction
    case reply answers => simp [Edge.call, current, missing] at observed
    case resume tid answers =>
      change some tid = some pid1 at actor
      cases Option.some.inj actor
      simp [Edge.call, task, phase] at observed
  | snoc _ _ => simp

/-- The truncating handler, run once at the source kernel, keeps the `TruncFrame`. -/
theorem truncate_handler_frame {h s w} (inv : Invariant installed h s w) (hist : h ≠ [])
    {ctx last : Context} {value} (kernel : ctx.kernel = s.external)
    (current : s.external.current = some pid1)
    (present : ∀ md, s.external.fileSystem.metadata.get? 7 = some md →
      Cleanup.ModelContentsPresent s.external)
    (mode : ∀ md, s.external.fileSystem.metadata.get? 7 = some md → md.mode = 0o444)
    (ran : Cleanup.truncateRequest.execute.run ctx = .ok (value, last)) :
    TruncFrame s.external last.kernel := by
  obtain ⟨rs, choice, ⟨mid, raw⟩, actual, _⟩ := Files.open_run_effect ran
  obtain ⟨_, t, ht, _, fileId, space, table, _⟩ := Files.open_resources_of_ok raw
  rw [kernel] at ht space table
  have found : s.external.task? pid1 = some t := by
    simpa [KernelData.currentTask?, current] using ht
  have side := inv.endpoint.refined.machine.images.taskSpace t found
  have vm : s.external.space? ⟨0⟩ = some rs.space := by
    simpa [KernelData.currentSpace?, ht, side] using space
  have target : ∀ path, Open.prepare ctx.kernel rs Cleanup.truncateRequest = .ready path →
      ∀ file md, Open.lookup ctx.kernel rs Cleanup.truncateRequest path = .existing file md →
      file = 7 ∧ md.kind = .regular ∧ ctx.kernel.fileSystem.isDeviceNode file = false ∧
        (ctx.kernel.fileSystem.contents.get? file).isSome = true := by
    rw [kernel]
    intro path copied file md lookup
    obtain ⟨id, metadata, regular, node⟩ :=
      Cleanup.truncate_lookup_model inv hist vm (path := path) copied lookup
    exact ⟨id, regular, node, id ▸ present _ metadata⟩
  have frame := truncate_choice_frame target (by rw [kernel]; exact mode) choice
  rw [← actual, kernel] at frame
  exact frame

private theorem direct_result {α} {body : SysM α} {ctx last : Context} {value}
    (direct : body.run {ctx with failedGrowths := some []} = .ok (value, last)) :
    (growingStacks body).run ctx = .ok (value, {last with failedGrowths := ctx.failedGrowths}) := by
  unfold growingStacks
  dsimp only [StateT.run]
  conv => lhs; whnf
  rw [direct]

/-- The `OnlyModelFile` contract from a `TruncFrame` and a return that keeps the boot pages. -/
theorem onlyModelFile_of_truncFrame {h s w d u es c} {K : KernelData}
    (inv : Invariant installed h s w) (observed : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (writer : ModelWriter ⟨s, d, u, es⟩) (frame : TruncFrame s.external K)
    (returned : Files.PageFrame Files.BootPage K u.external) : OnlyModelFile ⟨s, d, u, es⟩ := by
  have shape := Files.shape_before_pid1_call inv observed pid
  have fixed := Files.boot_file_contents_of_history inv.reached
    (fun edge inHist => (inv.edges edge inHist).files)
  have root : K.fileSystem.root? = s.external.fileSystem.root? := by
    unfold FileSystem.root?; rw [frame.dirs]
  unfold OnlyModelFile
  dsimp only
  rw [returned.tree]
  refine ⟨.inr writer, ⟨shape.root, root.trans shape.root, ?_⟩, .inl frame.next, ?_,
    Nat.le_trans frame.charge shape.capacity, fun i _ => (frame.metadata i).symm,
    fun i ne => (frame.others i ne).symm, fun id _ => ?_, ?_, ?_⟩
  · simpa only [frame.dirs] using shape.directory
  · intro md got
    obtain ⟨kind, mode, owner, group, dir, old, entry⟩ :=
      shape.model md ((frame.metadata 7).symm.trans got)
    exact ⟨kind, mode, owner, group, dir, by rw [frame.dirs]; exact old, entry⟩
  · exact congrArg (fun dirs => Std.TreeMap.get? dirs id) frame.dirs.symm
  · intro dir found
    have prior : s.external.fileSystem.directories.get? 0 = some dir := frame.dirs ▸ found
    exact ⟨dir, prior, rfl, rfl, fun _ _ => rfl, shape.name dir prior⟩
  · intro id content ne found p mem off bound
    have atBoot := (fixed id ne).symm.trans found
    have page : p ∈ (bootRoot gateElf 0).tree.pages := List.mem_flatMap.mpr
      ⟨(id, content), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr atBoot, mem⟩
    exact (congrArg (fun b : BackingStore => b.read p off) frame.backing).symm.trans
      (returned.bytes p page off bound).symm

/-- The truncating reopen of `/m` by PID 1: a `TruncFrame` to the handler's kernel and a return
that keeps the boot pages. -/
theorem truncate_reply_frame {h s w u es answers c}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 2) (flags : c.args.arg2 = 0x80201) :
    ∃ K, TruncFrame s.external K ∧ Files.PageFrame Files.BootPage K u.external := by
  obtain ⟨tid, n, a, res⟩ := c
  dsimp only at pid nr flags
  subst pid
  obtain ⟨current, call, _, cnr, cargs⟩ := pending_of_reply observed
  dsimp only at cnr cargs current
  have number : Engine.syscallNumber call.entry.context = 2 :=
    BitVec.eq_of_toNat_eq (by rw [← cnr, nr]; rfl)
  obtain ⟨_, trunc⟩ := modelOpenArgs inv src call number
  obtain ⟨ptr, zero⟩ := trunc (cargs ▸ flags)
  rw [← cargs] at ptr zero
  have request : (Open.Arguments.decode a).toRequest = Cleanup.truncateRequest := by
    simp only [Open.Arguments.decode, ptr, flags, zero]
    rfl
  have hist := history_of_call inv observed rfl
  obtain ⟨r, dispatch, done⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step observed rfl
  rw [nr] at dispatch
  have tasks := (Files.open_dispatch_tables dispatch).1
  obtain ⟨_, value, last, _, _, direct⟩ :=
    Cleanup.truncate_dispatch_first_attempt inv step observed rfl nr request
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
    growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨v, after, space, post, run, out, sweep, eq⟩ := Files.dispatch_return which dispatch
  change (growingStacks (Open.Arguments.decode a).toRequest.execute).run _ = _ at run
  rw [request, direct_result (ctx := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩) direct] at run
  have lastEq := congrArg (fun p : BitVec 64 × Context => p.2.kernel) (Except.ok.inj run)
  have live : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.rseq = none := by
    intro t got
    have before : s.external.task? pid1 = some t := by
      simpa only [KernelData.task?, tasks] using got
    exact ⟨inv.endpoint.pid1Quiet.not_pending before, src.machine.childCalls.rseq pid1 t before⟩
  have returned : Files.PageFrame Files.BootPage r.kernel u.external :=
    Files.quiet_return_unregistered out live done
  have drv := Files.driver_frame sweep
  have toPost : Files.PageFrame Files.BootPage last.kernel r.kernel := by
    refine ⟨?_, fun p _ off _ => ?_⟩
    · rw [eq, drv.2.1]; exact congrArg (fun k : KernelData => k.fileSystem) lastEq.symm
    · rw [eq, drv.2.2]; exact congrArg (fun k : KernelData => k.backing.read p off) lastEq.symm
  have present : ∀ md, s.external.fileSystem.metadata.get? 7 = some md →
      Cleanup.ModelContentsPresent s.external := src.machine.file7.metadataContents
  have mode : ∀ md, s.external.fileSystem.metadata.get? 7 = some md → md.mode = 0o444 :=
    fun md got => ((Files.shape_before_pid1_call inv observed rfl).model md got).2.1
  have frame := truncate_handler_frame inv hist rfl current present mode direct
  exact ⟨_, frame, toPost.trans returned⟩

/-- The truncating reopen of `/m` by PID 1 keeps `OnlyModelFile`. -/
theorem truncateReply {h s w u es answers c}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 2) (flags : c.args.arg2 = 0x80201) (writer : ModelWriter ⟨s, .reply answers, u, es⟩) :
    OnlyModelFile ⟨s, .reply answers, u, es⟩ := by
  obtain ⟨_, frame, returned⟩ := truncate_reply_frame inv src step observed pid nr flags
  exact onlyModelFile_of_truncFrame inv observed pid writer frame returned

end ModelFile

/-! ### The writes (`write` on `/m`) -/

/-- Premise (blocked-call semantics; `Cleanup.WriterHistory.resumes` is
the same fact on a history). Resuming a blocked PID-1 call that `ModelWriter` classifies keeps
the contents entry of `/m`. Expected true: a blocked PID-1 call waits (`Coverage.SavedCtx`), the
call file of a resume is the first reference of its wait, and no wait references `/m`. -/
def Pid1ModelResumes : Prop :=
  ∀ {h s w u es tid answers}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s (.resume tid answers) = .next u es →
    ModelWriter ⟨s, .resume tid answers, u, es⟩ →
    s.external.fileSystem.contents.get? 7 = u.external.fileSystem.contents.get? 7

namespace ModelFile

open LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- PID 1, the namespace init, drops SIGXFSZ when its disposition is default or ignore. The proof
is that of the private `Receive.pid1_sigxfsz_dropped_of_defaultActions`
(`Contracts/Receive/WeightsReplyKernel.lean`), restated here to keep this file's imports small. -/
theorem sigxfsz_dropped {k : KernelData} (process : Pid1ProcessFacts k)
    (quiet : Cleanup.Pid1SignalsQuiet k) (defaults : Files.defaultActions k)
    (active : k.current = some pid1) (ctx : Context) (source : ctx.kernel = k) :
    SendSignal.sendFileSizeSignal ctx = .ok ((), ctx) := by
  obtain ⟨t, found, group, _, _⟩ := process.task
  obtain ⟨p, existsGroup, _, _, _⟩ := process.group
  have task : ctx.kernel.currentTask? = some t := by
    simp [source, KernelData.currentTask?, active, found]
  have proc : ctx.kernel.currentProcess? = some p := by
    rw [KernelData.currentProcess?, task]; change ctx.kernel.process? t.process = some p
    rwa [group, source]
  have init : ctx.kernel.unkillable .namespaceInit = true := source ▸ process.unkillable
  have mask : t.blockedSignals = 0 := (quiet.task t found).2.2
  have act : (p.action Signal.SIGXFSZ).handler = Signal.SIG_DFL ∨
      (p.action Signal.SIGXFSZ).handler = Signal.SIG_IGN :=
    defaults .namespaceInit p existsGroup Signal.SIGXFSZ
  have ordinary : (Signal.defaultAction Signal.SIGXFSZ == .stop ||
      Signal.SIGXFSZ == Signal.SIGCONT) = false := by decide
  have stop : (Signal.SIGXFSZ != Signal.SIGSTOP) = true := by decide
  have block : Signal.member t.blockedSignals Signal.SIGXFSZ = false := by rw [mask]; decide
  have unblockable : Signal.unblockable Signal.SIGXFSZ = false := by decide
  have notKill : Signal.SIGXFSZ ≠ Signal.SIGKILL := by decide
  have prep : SendSignal.prepare pid1 t Signal.SIGXFSZ Signal.SI_USER ctx =
      .ok (.dropped 0, ctx) := by
    cases exiting : t.exitWork.isSome <;> rcases act with hact | hact <;>
      simp [SendSignal.prepare, getCurrentTask, getProcess, task, proc, exiting,
        SendSignal.discardInitStop, stop, SendSignal.action, ordinary, unblockable, notKill, group,
        block, SendSignal.ignored, Signal.Action.ignores, init, hact, Signal.SIG_DFL,
        Signal.SIG_IGN, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure,
        StateT.pure, Except.bind, Except.pure]
  simp [SendSignal.sendFileSizeSignal, getCurrent, getCurrentTask, source ▸ active, task, prep,
    get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    Except.bind, pure, StateT.pure, Except.pure]

/-- `Files.weights_write_dispatch_tasks` with PID 1's default dispositions (`defaultActions`,
a `MachineInv` field) in place of the main proof's `defaulted` premise. -/
theorem write_tables_of_defaults {k : KernelData} {raw : RawArguments} {answers cpu r}
    {f : OpenFile} (process : Pid1ProcessFacts k) (quiet : Cleanup.Pid1SignalsQuiet k)
    (active : k.current = some pid1) (defaults : Files.defaultActions k)
    (target : f.target = .file 7) (desc : Files.WriteDescription k (raw.arg1.setWidth 32).toNat f)
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) : r.kernel.tasks = k.tasks := by
  have drops : ∀ c : Context, Files.writeSignalView c.kernel = Files.writeSignalView k →
      SendSignal.sendFileSizeSignal c = .ok ((), c) := by
    intro ctx same
    have tasks := congrArg Prod.fst same
    have procs := congrArg (fun v => v.2.1) same
    have current := congrArg (fun v => v.2.2.1) same
    have root := congrArg (fun v => v.2.2.2.1) same
    have reaper := congrArg (fun v => v.2.2.2.2) same
    have defaults' : Files.defaultActions ctx.kernel := fun pid p found =>
      defaults pid p (by
        change k.processes[pid]? = some p
        rw [← show ctx.kernel.processes = k.processes from procs]
        exact found)
    exact sigxfsz_dropped (process.of_tables root reaper tasks procs) (quiet.of_tables tasks procs)
      defaults' (current.trans active) ctx rfl
  obtain ⟨_, _, _, _, _, frame, _, sweep, eq⟩ := Files.write_dispatch_return
    (property := fun _ u => Files.writeSignalView u = Files.writeSignalView k) ran
    (fun step => (privconst% ProvableZdr.Gate.Proof.Files.WeightsWriteTasks
      ProvableZdr.Gate.Proof.Files.retry) _ target desc rfl drops step)
  rw [eq]
  exact (Files.driver_tasks sweep).trans (congrArg Prod.fst frame)

/-- The source tuple and step of an edge of the history. -/
theorem past_edge {h s w e} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (member : e ∈ h) :
    ∃ pre q, Invariant installed pre e.before q ∧ SourceFacts pre e.before ∧
      Engine.step P e.before e.decision = .next e.after e.events := by
  obtain ⟨pre, tail, split⟩ := List.append_of_mem member
  have ix : h[pre.length]? = some e := by rw [split]; simp
  obtain ⟨q, sourceAt⟩ := inv.prefix _ _ ix
  have pinv : Invariant installed pre e.before q := by simpa [split] using sourceAt
  exact ⟨pre, q, pinv, src.earlier split, Cleanup.reached_member_step inv.reached member⟩

end ModelFile

/-! ### No holes in `/m`: page-map facts -/

namespace ModelFile

open LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- `ModelFileWhole` on a file system. -/
def WholeFs (fs : FileSystem) : Prop :=
  ∀ size pages, fs.contents.get? 7 = some (.known size pages) →
    ∀ index < BackingStore.pageCount size, (pages.get? index).isSome

/-- `/m` keeps its contents entry, or becomes empty. -/
theorem WholeFs.of_lookup {fs fs' : FileSystem} (w : WholeFs fs)
    (same : fs'.contents.get? 7 = fs.contents.get? 7 ∨
      ∃ pages, fs'.contents.get? 7 = some (.known 0 pages)) : WholeFs fs' := by
  intro size pages found index lt
  rcases same with eq | ⟨p, zero⟩
  · exact w size pages (eq ▸ found) index lt
  · rw [zero] at found
    cases found
    have : BackingStore.pageCount 0 = 0 := rfl
    omega

/-- One byte of `KernelData.writeFile`'s loop. -/
def storeByte (b : BackingStore) (pages : Std.TreeMap Nat BackingStore.PageId compare) (pos : Nat)
    (v : UInt8) : BackingStore × Std.TreeMap Nat BackingStore.PageId compare :=
  let index := pos / BackingStore.pageSize
  let off := pos % BackingStore.pageSize
  match pages.get? index with
  | some p => (b.write p off v, pages)
  | none =>
    let (p, next) := b.allocate 1
    ((next.clearPages p 1).write p off v, pages.insert index p)

theorem storeByte_pages (b : BackingStore) (pages : Std.TreeMap Nat BackingStore.PageId compare)
    (pos : Nat) (v : UInt8) :
    (∀ i, (pages.get? i).isSome → ((storeByte b pages pos v).2.get? i).isSome) ∧
      ((storeByte b pages pos v).2.get? (pos / BackingStore.pageSize)).isSome := by
  unfold storeByte
  dsimp only
  split
  · rename_i p hit
    exact ⟨fun _ h => h, by rw [hit]; rfl⟩
  · rcases b.allocate 1 with ⟨p, next⟩
    dsimp only
    refine ⟨fun i h => ?_, ?_⟩
    · simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at h ⊢
      split <;> simp_all
    · simp [Std.TreeMap.get?_eq_getElem?]

theorem fold_pages (pos : Nat) :
    ∀ (l : List (UInt8 × Nat)) (st : BackingStore × Std.TreeMap Nat BackingStore.PageId compare),
      (∀ i, (st.2.get? i).isSome →
        ((l.foldl (fun state bv => storeByte state.1 state.2 (pos + bv.2) bv.1) st).2.get? i).isSome) ∧
      ∀ x ∈ l, ((l.foldl (fun state bv => storeByte state.1 state.2 (pos + bv.2) bv.1) st).2.get?
        ((pos + x.2) / BackingStore.pageSize)).isSome := by
  intro l
  induction l with
  | nil => intro st; exact ⟨fun _ h => h, by simp⟩
  | cons x xs ih =>
    intro st
    obtain ⟨keep1, hit1⟩ := storeByte_pages st.1 st.2 (pos + x.2) x.1
    obtain ⟨keep2, hit2⟩ := ih (storeByte st.1 st.2 (pos + x.2) x.1)
    simp only [List.foldl_cons]
    refine ⟨fun i h => keep2 i (keep1 i h), ?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact keep2 _ hit1
    · exact hit2 y rest

/-- Filling holes keeps a known file's size and its pages. -/
theorem fillHoles_keeps (K : KernelData) (indices : List Nat) {sz ps}
    (found : K.fileSystem.contents.get? 7 = some (.known sz ps)) :
    ∃ ps', (K.fillHoles 7 indices).fileSystem.contents.get? 7 = some (.known sz ps') ∧
      ∀ i, (ps.get? i).isSome → (ps'.get? i).isSome := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun (K' : KernelData) => ∃ ps',
    K'.fileSystem.contents.get? 7 = some (.known sz ps') ∧
      ∀ i, (ps.get? i).isSome → (ps'.get? i).isSome)
  · exact ⟨ps, found, fun _ h => h⟩
  · intro K' ⟨ps', f', keep⟩ index _
    dsimp only
    rw [f']
    dsimp only
    split
    · exact ⟨ps', f', keep⟩
    · rcases K'.allocate 1 with ⟨page, K''⟩
      dsimp only
      refine ⟨ps'.insert index page, by simp [Std.TreeMap.get?_eq_getElem?], fun i h => ?_⟩
      have h' := keep i h
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at h' ⊢
      split <;> simp_all

/-- Synchronising mappings keeps a known file's size and its pages. -/
theorem syncFile_keeps (K : KernelData) {sz ps}
    (found : K.fileSystem.contents.get? 7 = some (.known sz ps)) :
    ∃ ps', (K.syncFile 7).fileSystem.contents.get? 7 = some (.known sz ps') ∧
      ∀ i, (ps.get? i).isSome → (ps'.get? i).isSome := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact ⟨ps, found, fun _ h => h⟩
  · obtain ⟨ps', f', keep⟩ := fillHoles_keeps K _ found
    rw [f']
    exact ⟨ps', f', keep⟩

/-- A write that starts at or below the size of a whole `/m` leaves it whole. -/
theorem writeFile_whole {k : KernelData} {pos : Nat} {bytes : List UInt8} {size pages}
    (found : k.fileSystem.contents.get? 7 = some (.known size pages))
    (whole : WholeFs k.fileSystem) (le : pos ≤ size) :
    WholeFs (k.writeFile 7 pos bytes).fileSystem := by
  unfold KernelData.writeFile
  by_cases empty : bytes.isEmpty = true
  · simp only [empty, ↓reduceIte]; exact whole
  simp only [empty, Bool.false_eq_true, ↓reduceIte, found]
  have prior := whole size pages found
  generalize result : List.foldl _ _ bytes.zipIdx = state
  obtain ⟨b', pages'⟩ := state
  change bytes.zipIdx.foldl (fun state bv => storeByte state.1 state.2 (pos + bv.2) bv.1)
    (k.backing, pages) = (b', pages') at result
  obtain ⟨keeps, covers⟩ := fold_pages pos bytes.zipIdx (k.backing, pages)
  rw [result] at keeps covers
  dsimp only at keeps covers
  obtain ⟨ps, f', keep⟩ := syncFile_keeps
    ({ k with backing := b', fileSystem := (k.fileSystem.setContents 7
      (.known (max size (pos + bytes.length)) pages')) } : KernelData)
    (sz := max size (pos + bytes.length)) (ps := pages')
    (by simp [FileSystem.setContents, Std.TreeMap.get?_eq_getElem?])
  intro sz' ps' got index lt
  rw [f'] at got
  cases got
  apply keep
  by_cases low : index < BackingStore.pageCount size
  · exact keeps index (prior index low)
  · have o_lt : index * BackingStore.pageSize - pos < bytes.length := by
      unfold BackingStore.pageCount at lt low
      change index < (max size (pos + bytes.length) + 4096 - 1) / 4096 at lt
      change ¬ index < (size + 4096 - 1) / 4096 at low
      change index * 4096 - pos < bytes.length
      omega
    have mem : (bytes[index * BackingStore.pageSize - pos], index * BackingStore.pageSize - pos) ∈
        bytes.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [o_lt])
    have hit := covers _ mem
    have idx : (pos + (index * BackingStore.pageSize - pos)) / BackingStore.pageSize = index := by
      unfold BackingStore.pageCount at low
      change ¬ index < (size + 4096 - 1) / 4096 at low
      change (pos + (index * 4096 - pos)) / 4096 = index
      omega
    simpa only [idx] using hit

/-- The creating open leaves `/m` whole: it either keeps the file system or links a new inode
with empty contents. -/
theorem create_reply_whole {h s w u es answers c}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1)
    (nr : c.nr = 2) (flags : c.args.arg2 = 0x800c1) (whole : WholeFs s.external.fileSystem) :
    WholeFs u.external.fileSystem := by
  obtain ⟨tid, n, a, res⟩ := c
  dsimp only at pid nr flags
  subst pid
  obtain ⟨_, call, _, cnr, cargs⟩ := pending_of_reply observed
  dsimp only at cnr cargs
  have number : Engine.syscallNumber call.entry.context = 2 :=
    BitVec.eq_of_toNat_eq (by rw [← cnr, nr]; rfl)
  obtain ⟨create, _⟩ := modelOpenArgs inv src call number
  obtain ⟨ptr, mode⟩ := create (cargs ▸ flags)
  rw [← cargs] at ptr mode
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨_, _, _, _, _, vm, _⟩ := layout.source
  obtain ⟨t, task, _⟩ := inv.endpoint.pid1Process.task
  have current : s.external.current = some pid1 := Files.actor_of_call observed
  have active : s.external.currentTask? = some t := by
    simp [KernelData.currentTask?, current, task]
  obtain ⟨r, dispatch, complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step observed rfl
  rw [nr] at dispatch
  obtain ⟨rs, choice, _, _, _, kernel, out⟩ := Files.create_dispatch layout inv.endpoint.noKvm
    active (layout.taskSpace t task) vm ptr flags mode dispatch
  obtain ⟨tasks, _, _⟩ := Files.open_dispatch_tables dispatch
  have live (t') (got : r.kernel.task? pid1 = some t') :
      t'.signalPending = false ∧ t'.rseq = none := by
    have source : s.external.task? pid1 = some t' := by
      simpa only [KernelData.task?, tasks] using got
    exact ⟨inv.endpoint.pid1Quiet.not_pending source, src.machine.childCalls.rseq pid1 t' source⟩
  have returned : Files.PageFrame (fun _ => True) r.kernel u.external :=
    Files.quiet_return_unregistered out live complete
  rw [returned.tree, kernel]
  obtain ⟨_, unchanged | created⟩ := Files.create_choice_files s.external rs choice
  · rw [unchanged]; exact whole
  · obtain ⟨_, parent, name, _, _, _, _, _, md, _, _, _, _, changed⟩ := created
    rw [changed]
    apply whole.of_lookup
    have contents : (s.external.fileSystem.createRegular parent name md s.external.freshFile).contents =
        s.external.fileSystem.contents.insert s.external.freshFile (.known 0 {}) := rfl
    rw [contents]
    by_cases fresh : s.external.freshFile = 7
    · rw [fresh]
      exact .inr ⟨{}, by simp [Std.TreeMap.get?_eq_getElem?]⟩
    · exact .inl (by simp [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, fresh])

end ModelFile

end ProvableZdr.Gate.Proof.Pid1Entries
