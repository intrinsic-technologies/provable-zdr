import ProvableZdr.Gate.Proof.Sub.CatalogFrames.InodeRows
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.OtherFileReplies
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeGrowthEdges
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedMmaps
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Paths
import ProvableZdr.Gate.Proof.Files.WeightsSpace
import ProvableZdr.Llama2c.Deploy.Pages

/-! # `OtherWriterReplies`: the replies to rows 1, 2, 9 and 20 that are not model writes

The half of `FileRowReplies`. A reply runs its catalog row and the driver sweep
(`execute_fileEffect`); each row keeps the inodes (`Retry.FileEffect`) under facts its caller has:

* `write` and `writev` (`write_fileEffect`, `writev_fileEffect`): the edge's `permitted` clause
  keeps a tty and a regular file other than inode 7 out of the call's description, and a `write`
  through inode 7 by PID 1 is a `ModelWriter`; PID 1 never calls `writev`. The description is
  then a pipe, an eventfd, a socket or a driver (`sn_writeNoFile`).
* `open` (`open_fileEffect`): PID 1's four `open` wrappers pass `0x80000`, `0x80002`, and
  `0x800c1` or `0x80201` on the model path `/m` (a `ModelWriter`); the engine passes `0x8000`
  (`argsOk`); no gate child calls `open`. None of the first three creates or truncates
  (`snd_openRow`).
* `mmap` (`mmap_fileEffect`): it is private (`privateMmaps`), so `sealedFileRows` keeps the seal,
  and every file is whole (`AllWhole`: the boot files from the boot root, inode 7 from
  `ModelWhole`), so it changes no file (`mk_mmapRow`). -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet.Retry
open ProvableZdr.Gate.Proof.Sub.CatalogFrames

/-! ## The driver sweep -/

/-- A catalog row whose handler keeps the inodes keeps them across the driver sweep. -/
theorem execute_fileEffect {k : KernelData} {nr : BitVec 64} {raw answers cpu result}
    (ran : Syscalls.execute k nr raw answers cpu = .ok result)
    (body : ∀ handler, catalog.lookup nr = some handler → ∀ {ctx last : Context} {out},
      ctx.kernel = k → (handler raw).run ctx = .ok (out, last) → FileEffect k last.kernel) :
    FileEffect k result.kernel := by
  unfold Syscalls.execute at ran
  cases route : catalog.lookup nr with
  | none => rw [route] at ran; contradiction
  | some handler =>
    rw [route] at ran
    obtain ⟨last, whole, kernel⟩ := Walk.runOutcome_ok ran
    rw [kernel]
    unfold withDriverReleaseOnReturn at whole
    obtain ⟨out, mid, run, tail⟩ := run_bind_ok whole
    have h : FileEffect k mid.kernel := body handler route rfl run
    dsimp only at tail
    split at tail
    · obtain ⟨cur, ctx, read, release⟩ := run_bind_ok tail
      obtain ⟨rfl, _⟩ := run_getCurrentTask read
      obtain ⟨⟨⟩, after, sweep, done_⟩ := run_bind_ok release
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj done_)
      intro sealed free
      obtain ⟨frame, sealed, nk⟩ := h sealed free
      have skip := VM.releaseUnheld_run_of_allKvmReferenced cur.space ctx nk.allKvmReferenced
      change Kvm.releaseUnheld cur.space ctx = _ at sweep
      rw [skip] at sweep
      cases sweep
      exact ⟨frame, sealed, nk⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj tail)
      exact h

/-! ## `write` and `writev` -/

theorem write_fileEffect {k : KernelData} {raw answers cpu result}
    (ran : Syscalls.execute k 1 raw answers cpu = .ok result)
    (nf : NoFileFd (raw.arg1.setWidth 32).toNat k) : FileEffect k result.kernel := by
  refine execute_fileEffect ran fun handler route {ctx last out} kernel body => ?_
  subst kernel
  exact inodeFrame_write route raw body nf

theorem writev_fileEffect {k : KernelData} {raw answers cpu result}
    (ran : Syscalls.execute k 20 raw answers cpu = .ok result)
    (nf : NoFileFd (raw.arg1.setWidth 32).toNat k) : FileEffect k result.kernel := by
  refine execute_fileEffect ran fun handler route {ctx last out} kernel body => ?_
  subst kernel
  exact inodeFrame_writev route raw body nf

/-- The edge's `permitted` clause on a `write` or `writev` that is no `ModelWriter`: the call's
description is neither a tty nor a regular file. -/
theorem noFileTarget_of_permitted {e : Edge} {c : Call} (call : e.call = some c)
    (nr : c.nr = 1 ∨ c.nr = 20) (permitted : permittedCall installed e c)
    (writer : ¬ ModelWriter e) : ∀ f, e.callFile c = some f → NoFileTarget f.target := by
  intro f hf
  unfold permittedCall at permitted
  obtain ⟨numbers, -, -, -, -, -, -, writes⟩ := permitted
  obtain ⟨notTty, file⟩ := writes nr f hf
  refine ⟨fun id hid => ?_, notTty⟩
  obtain ⟨rfl, pid⟩ := file id hid
  rcases nr with n1 | n20
  · exact writer ⟨c, call, pid, .inr ⟨n1, f, hf, hid⟩⟩
  · rw [if_pos pid, n20] at numbers
    exact absurd numbers (by decide)

/-- The descriptor of a reply's `write` or `writev` names no regular file and no tty. -/
theorem noFileFd_of_permitted {e : Edge} {a} (d : e.decision = .reply a) {c : Call} {tid : Tid}
    (cur : e.before.external.current = some tid) (ctid : c.tid = tid) (call : e.call = some c)
    (nr : c.nr = 1 ∨ c.nr = 20) (permitted : permittedCall installed e c)
    (writer : ¬ ModelWriter e) : NoFileFd (c.args.arg1.setWidth 32).toNat e.before.external := by
  intro table entry opened tab found fileAt
  exact noFileTarget_of_permitted call nr permitted writer opened
    (callFile_of_table d cur ctid tab found fileAt)

/-! ## `open` -/

theorem open_fileEffect {k : KernelData} {raw answers cpu result}
    (ran : Syscalls.execute k 2 raw answers cpu = .ok result)
    (nc : (Files.Open.Arguments.decode raw).toRequest.creates = false)
    (nt : (Files.Open.Arguments.decode raw).toRequest.flags &&& Files.OpenFlags.O_TRUNC = 0)
    (dev : NoKvmDevice k) : FileEffect k result.kernel := by
  refine execute_fileEffect ran fun handler route {ctx last out} kernel body => ?_
  subst kernel
  exact inodeFrame_open route raw body nc nt dev

/-- The flags of a reply's `open` that is no `ModelWriter` neither create nor truncate. -/
theorem openFlags_of_reply {h s w u es answers tid c} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external tid)
    (hc : s.external.current = some tid) (pending : s.external.pendingSyscall? tid = some call)
    (nr : (Engine.syscallNumber call.entry.context).toNat = 2)
    (hit : (Edge.mk s (.reply answers) u es).call = some c) (ctid : c.tid = tid)
    (cargs : c.args = Engine.syscallArguments call.entry.context) (cnr : c.nr = 2)
    (writer : ¬ ModelWriter ⟨s, .reply answers, u, es⟩) :
    (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x80000, 0x80002, 0x8000] := by
  cases CallPolicy.source inv src.machine (MachineInv.callSites inv src.machine) hit with
  | parent pid _ =>
    have atInit : tid = pid1 := ctid ▸ pid
    subst atInit
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    obtain ⟨pc, _, ret, measured, _⟩ :=
      Coverage.pid1SiteNumbers_of_ctx src.machine.pid1Ctx _ _ found phase 2 nr
    have rows : ∀ p ∈ Coverage.syscallRows, p.2 = 2 → (Census.Prov.gateTable p.1).isSome := by
      decide +kernel
    have row : (Census.Prov.gateTable (Pid1Prov.savedIssueContext call.entry).RIP.toNat).isSome := by
      change (Census.Prov.gateTable (call.entry.returnPoint.rip - 2).toNat).isSome
      rw [ret]
      change (Census.Prov.gateTable (pc + 2 - 2).toNat).isSome
      rw [BitVec.add_sub_cancel]
      exact rows (pc.toNat, 2) measured rfl
    have facts := (src.extra.pid1Frames.2.2.2.2.2 _ found).2 call.entry (.inl phase) row
    have number : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq nr
    have flags := Sub.Pid1OpenSites.openFlags_of_table src.machine call number facts
    simp only [List.mem_cons, List.not_mem_nil, or_false] at flags ⊢
    rcases flags with f | f | f
    · exact .inl f
    · exact .inr (.inl f)
    · have model : (Engine.syscallArguments call.entry.context).arg2.toNat ∈ [0x800c1, 0x80201] := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using f
      have path := Sub.Pid1OpenSites.pid1ModelOpenPath_of_table inv src.machine call number model facts
      exact (writer ⟨c, hit, pid, .inl ⟨cnr, cargs ▸ model, cargs ▸ path⟩⟩).elim
  | child _ _ numbers =>
    rw [cnr] at numbers
    simp [childGateNumbers] at numbers
  | engine _ _ _ args =>
    rw [cnr, cargs] at args
    have flag : (Engine.syscallArguments call.entry.context).arg2 = Llama2c.openFlagsRO := by
      simpa [Llama2c.argsOk, Llama2c.SYS_read, Llama2c.SYS_write, Llama2c.SYS_open] using args
    rw [flag]
    decide

/-! ## `mmap` -/

theorem mmap_fileEffect {k : KernelData} {raw answers cpu result}
    (ran : Syscalls.execute k 9 raw answers cpu = .ok result) (priv : MmapPrivate raw)
    (aw : AllWhole k) (dev : NoKvmDevice k) : FileEffect k result.kernel := by
  refine execute_fileEffect ran fun handler route {ctx last out} kernel body => ?_
  subst kernel
  exact inodeFrame_mmap route raw body priv aw dev

/-- Every page index within a page map's count has a page. -/
theorem pageMap_whole (first count : Nat) :
    ∀ i < count, ((Llama2c.pageMap first count).get? i).isSome := by
  intro i lt
  rw [Std.TreeMap.get?_eq_getElem?, ProvableZdr.Llama2c.Deploy.pageMap_get, if_pos lt]
  rfl

/-- Whole files in a contents map. -/
def WholeContents (m : Std.TreeMap FileId FileContents compare) : Prop :=
  ∀ file size pages, m.get? file = some (.known size pages) →
    ∀ index < BackingStore.pageCount size, (pages.get? index).isSome

theorem WholeContents.empty : WholeContents ({} : Std.TreeMap FileId FileContents compare) := by
  intro file size pages found
  simp [Std.TreeMap.get?_eq_getElem?] at found

theorem WholeContents.insert {m : Std.TreeMap FileId FileContents compare} (w : WholeContents m)
    (id len first : Nat) :
    WholeContents (m.insert id (.known len (Llama2c.pageMap first (BackingStore.pageCount len)))) := by
  intro file size pages found
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; exact pageMap_whole _ _
  · exact w file size pages (by rw [Std.TreeMap.get?_eq_getElem?]; exact found)

/-- Every boot file is whole: the boot root lays each file over consecutive fresh pages. -/
theorem boot_whole (minor : Nat) : WholeContents (bootRoot gateElf minor).tree.contents :=
  ((((WholeContents.empty.insert 3 _ _).insert 4 _ _).insert 5 _ _).insert 6 _ _)

/-- Inode 7 is whole (`Pid1Entries.ModelFileWhole`, stated verbatim). -/
def ModelWhole (k : KernelData) : Prop :=
  ∀ size pages, k.fileSystem.contents.get? 7 = some (.known size pages) →
    ∀ index < BackingStore.pageCount size, (pages.get? index).isSome

/-- Every file is whole at a reached state where inode 7 is. -/
theorem allWhole_of_history {h s} (reached : Reached installed h s)
    (files : ∀ e ∈ h, OnlyModelFile e) (model : ModelWhole s.external) : AllWhole s.external := by
  intro file size pages found
  by_cases seven : file = 7
  · subst seven; exact model size pages found
  · have boot := Files.boot_file_contents_of_history reached files file seven
    rw [boot] at found
    exact boot_whole 0 file size pages found

/-! ## The replies -/

/-- The raw result of any non-model-writer reply to catalog rows 1, 2, 9 and 20.
Only the mmap case uses wholeness of inode 7. -/
theorem otherWriterDispatchFileEffect {h s w u es answers tid result}
    (call : KernelData.PendingSyscall s.external tid) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (whole : ModelWhole s.external) (hc : s.external.current = some tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (nr : (Engine.syscallNumber call.entry.context).toNat ∈ [1, 2, 9, 20])
    (step : Engine.step P s (.reply answers) = .next u es)
    (permitted : ∀ c, (Edge.mk s (.reply answers) u es).call = some c →
      permittedCall installed ⟨s, .reply answers, u, es⟩ c)
    (writer : ¬ ModelWriter ⟨s, .reply answers, u, es⟩)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result) :
    FileEffect s.external result.kernel := by
  obtain ⟨c, hit, ctid, cnr, cargs⟩ := reply_call (e := ⟨s, .reply answers, u, es⟩) rfl hc pending
  have dev : NoKvmDevice s.external := Fields.Pid1.Handler.noKvmDevice_of_history inv.reached
    (fun e m => (inv.edges e m).files)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at nr
  rcases nr with n | n | n | n
  · have e1 : Engine.syscallNumber call.entry.context = 1 := BitVec.eq_of_toNat_eq n
    rw [e1] at ran
    have nf := noFileFd_of_permitted (e := ⟨s, .reply answers, u, es⟩) rfl hc ctid hit
      (.inl (cnr.trans n)) (permitted c hit) writer
    rw [cargs] at nf
    exact write_fileEffect ran nf
  · have e2 : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq n
    have flags := openFlags_of_reply inv src call hc pending n hit ctid cargs (cnr.trans n) writer
    obtain ⟨nc, nt⟩ := openFlags_ok flags
    rw [e2] at ran
    exact open_fileEffect ran nc nt dev
  · have e9 : Engine.syscallNumber call.entry.context = 9 := BitVec.eq_of_toNat_eq n
    have priv := privateMmaps call inv src hc pending n step
    rw [e9] at ran
    exact mmap_fileEffect ran priv
      (allWhole_of_history inv.reached (fun e m => (inv.edges e m).files) whole) dev
  · have e20 : Engine.syscallNumber call.entry.context = 20 := BitVec.eq_of_toNat_eq n
    rw [e20] at ran
    have nf := noFileFd_of_permitted (e := ⟨s, .reply answers, u, es⟩) rfl hc ctid hit
      (.inr (cnr.trans n)) (permitted c hit) writer
    rw [cargs] at nf
    exact writev_fileEffect ran nf

/-- The accepted reply, including its return to the caller, preserves the inode
frame and page seal on an edge outside the model-file writer. -/
theorem otherWriterFileEffect {h s w u es answers tid}
    (call : KernelData.PendingSyscall s.external tid) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (whole : ModelWhole s.external) (hc : s.external.current = some tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (nr : (Engine.syscallNumber call.entry.context).toNat ∈ [1, 2, 9, 20])
    (step : Engine.step P s (.reply answers) = .next u es)
    (permitted : ∀ c, (Edge.mk s (.reply answers) u es).call = some c →
      permittedCall installed ⟨s, .reply answers, u, es⟩ c)
    (writer : ¬ ModelWriter ⟨s, .reply answers, u, es⟩) : FileEffect s.external u.external :=
  reply_files call hc pending step
    (fun ran => otherWriterDispatchFileEffect call inv src whole hc pending nr step permitted writer ran)

/-- The non-model half of the four replies, after syscall completion. -/
theorem otherWriterReplies_of
    (model : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → ModelWhole s.external) :
    OtherWriterReplies := by
  intro h s w u es answers tid call inv src _ hc pending nr step permitted sealed writer
  have frame := otherWriterFileEffect call inv src (model inv src) hc pending nr step permitted writer
  exact onlyModelFile_of_inodeFrame inv (frame sealed src.machine.pid1.noKvm).1

end ProvableZdr.Gate.Proof.Quiet.Handlers
