import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.WriteSNSock
import ProvableZdr.Gate.Proof.Machine.ChildIoctl

/-! # `write` and `writev` on a descriptor that is neither a regular file nor a tty keep the files

`SN` (the tree and the file bytes kept, the pages sealed, no KVM object) for the
targets of `write` and `writev` other than a regular file and a tty: a pipe, an eventfd, a socket
and a driver (only the null device writes). The subroutine walks follow `SealLib`, `SealSock`,
`SealSock2` and `SealWrite`, with `SN` for `SealKept`. A `write` or `writev` whose descriptor in
the current table names such a description keeps `SN` (`sn_writeNoFile`, `sn_writevNoFile`), and
so do the catalog rows around them (`sn_growingOf`: a stack growth keeps the descriptor). -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Sub.CatalogFrames

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-! ## The other write targets (as `SealWrite`) -/

/-- A driver's write method: only the null device has one, and it only computes. -/
theorem snw_driverWrite (d : DriverFile) (m : TransferRequest → SysM (BitVec 64))
    (h : d.write? = some m) (req : TransferRequest) : Walk.Act SN (m req) := by
  cases d <;> simp only [DriverFile.write?, reduceCtorEq, Option.some.injEq] at h
  subst h
  exact Walk.Act.of_from (R := SN) fun _ => Walk.From.ret _

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head_fvar; exact Walk.From.of_act (snw_driverWrite _ _ ‹_› _)))

theorem snw_requireHolds (r : Recorded Bool) (f : MissingFact) : Walk.Act SN (r.requireHolds f) :=
  Walk.Act.of_from fun _ => by unfold Recorded.requireHolds; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "requireHolds"; with_reducible exact Walk.From.of_act (snw_requireHolds _ _)))

/-- Raising an eventfd counter installs the eventfd's new state and notifies its epoll interests
(or lets a KVM IRQFD consume it): the descriptions change by eventfd targets only. -/
theorem SN.of_open {k u : KernelData} (fs : u.fileSystem = k.fileSystem) (back : u.backing = k.backing)
    (spaces : u.spaces = k.spaces) (opened : OpenOk k.openFiles u.openFiles)
    (vms : u.drivers.kvm.vms = k.drivers.kvm.vms) : SN k u :=
  SN.of_files fs back spaces (opened.noKvm vms)

theorem SN.raiseEventfd (k : KernelData) (f o st) : SN k (k.raiseEventfdCounter f o st) := by
  refine SN.of_open ?_ ?_ ?_ ?_ ?_ <;> first | (open_ok; done) | (fields_eq; done)

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "modifyKernel"; exact Walk.From.modifyKernel (R := SN) _ (fun _ => SN.raiseEventfd _ _ _ _)))

theorem snw_eventfdWrite (a b c d e) : Walk.Act SN (Eventfd.write a b c d e) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Eventfd.write"; with_reducible exact Walk.From.of_act (snw_eventfdWrite _ _ _ _ _)))

private theorem sn_of_stream_edit {k u : KernelData} (edit : Retry.Streams.Edit k u) : SN k u := by
  induction edit with
  | fields frame => exact SN.of_release frame
  | stores frame => exact SN.of_stores frame
  | @fatal ctx last pid status out ran =>
    exact snOfEdit (ExitEffects.fatal ctx.kernel pid status (ctx := ctx) (.tables rfl) ran)
  | trans _ _ a b => exact a.trans b

private theorem snw_writePass (file opened id buffers count written first) :
    Walk.Act SN ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first) := by
  intro ctx last out ran
  apply sn_of_stream_edit
  exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.StreamWait
    ProvableZdr.Gate.Proof.Quiet.Retry.Streams.writePass) file opened id buffers count written first
    (ctx := ctx) (.fields (.refl _) (.refl _)) ran

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "writePass"; exact Walk.From.of_act (snw_writePass _ _ _ _ _ _ _)))

theorem snw_pipeWrite (a b c d e) : Walk.Act SN (Pipe.write a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Pipe.write; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Pipe.write"; with_reducible exact Walk.From.of_act (snw_pipeWrite _ _ _ _ _)))

theorem snw_pipeVector (a b c d e) : Walk.Act SN (Pipe.vector a b c d e true) := by
  refine Walk.Act.of_from fun _ => ?_
  unfold Pipe.vector
  simp only [↓reduceIte]
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Pipe.vector"; with_reducible exact Walk.From.of_act (snw_pipeVector _ _ _ _ _)))

/-! ## The dispatch on a description that is no regular file and no tty -/

/-- A description that is neither a regular file nor a tty. -/
def NoFileTarget (t : OpenTarget) : Prop := (∀ id, t ≠ .file id) ∧ (∀ tty, t ≠ .tty tty)

theorem snw_fileOpsWrite {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space b c access) (nf : NoFileTarget d.openFile.target) (k : KernelData) (hk : SN k kernel) :
    Walk.From SN k (Files.FileOperations.write d space b c access) := by
  unfold Files.FileOperations.write
  split
  all_goals first
    | (exfalso; exact nf.1 _ (by assumption))
    | (exfalso; exact nf.2 _ (by assumption))
    | repeat' hwalk

theorem snw_fileOpsWritev {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space v c access) (nf : NoFileTarget d.openFile.target) (k : KernelData) (hk : SN k kernel) :
    Walk.From SN k (Files.FileOperations.writev d space v c access) := by
  unfold Files.FileOperations.writev
  split
  all_goals first
    | (exfalso; exact nf.1 _ (by assumption))
    | (exfalso; exact nf.2 _ (by assumption))
    | repeat' hwalk

/-! ## The handlers -/

/-- The description at `fd` in the current file table is no regular file and no tty. -/
def NoFileFd (fd : Nat) (k : KernelData) : Prop :=
  ∀ table entry opened, k.currentFileTable? = some table → table.descriptors.get? fd = some entry →
    k.openFiles.openFiles.get? entry.openFileId = some opened → NoFileTarget opened.target

theorem NoFileFd.grow {fd : Nat} {k : KernelData} (h : NoFileFd fd k) (id start count perms kind) :
    NoFileFd fd (StackGrowth.grow k id start count perms kind) := by
  unfold StackGrowth.grow
  split <;> exact h

theorem sn_writeNoFile {ctx last : Context} {v} (args : Files.Write.Arguments)
    (nf : NoFileFd args.descriptor.toNat ctx.kernel)
    (ran : (Files.Write.execute args).run ctx = .ok (v, last)) : SN ctx.kernel last.kernel := by
  unfold Files.Write.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, tableRun, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨tableSame, found⟩ := Transfers.run_getFileTable tableRun
  subst c1
  obtain ⟨space, c2, spaceRun, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨d, c3, fdRun, tail⟩ := Walk.run_bind_ok tail
  have kernel := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fdRun).trans
    (ProvableZdr.Gate.Proof.Walk.Reads.space spaceRun)
  cases d with
  | none => cases tail; rw [kernel]; exact SN.refl _
  | some d =>
    dsimp only at tail
    have fdEq := Transfers.run_descriptorContext fdRun
    have nfd := nf table d.entry d.openFile found (fdEq ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨choice, c4, checked, tail⟩ := Walk.run_bind_ok tail
    have k4 : c4.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ checked).trans kernel
    cases choice with
    | error err => cases tail; rw [k4]; exact SN.refl _
    | ok access =>
      change (Files.FileOperations.write d space args.buffer args.count access).run c4 =
        .ok (v, last) at tail
      exact snw_fileOpsWrite d space args.buffer args.count access nfd ctx.kernel (SN.refl _)
        (by rw [k4]; exact SN.refl _) tail

theorem sn_writevNoFile {ctx last : Context} {v} (args : Files.Writev.Arguments)
    (nf : NoFileFd args.descriptor.toNat ctx.kernel)
    (ran : (Files.Writev.execute args).run ctx = .ok (v, last)) : SN ctx.kernel last.kernel := by
  unfold Files.Writev.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, tableRun, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨tableSame, found⟩ := Transfers.run_getFileTable tableRun
  subst c1
  obtain ⟨space, c2, spaceRun, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨d, c3, fdRun, tail⟩ := Walk.run_bind_ok tail
  have kernel := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fdRun).trans
    (ProvableZdr.Gate.Proof.Walk.Reads.space spaceRun)
  cases d with
  | none => cases tail; rw [kernel]; exact SN.refl _
  | some d =>
    dsimp only at tail
    have fdEq := Transfers.run_descriptorContext fdRun
    have nfd := nf table d.entry d.openFile found (fdEq ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨choice, c4, checked, tail⟩ := Walk.run_bind_ok tail
    have k4 : c4.kernel = ctx.kernel := (Transfers.checkedWriteVector _ _ checked).trans kernel
    cases choice with
    | error err => cases tail; rw [k4]; exact SN.refl _
    | ok access =>
      change (Files.FileOperations.writev d space args.vector args.count access).run c4 =
        .ok (v, last) at tail
      exact snw_fileOpsWritev d space args.vector args.count access nfd ctx.kernel (SN.refl _)
        (by rw [k4]; exact SN.refl _) tail

/-- A body that keeps `SN` from every kernel with `J`, inside `growingStacks`, when every stack
growth keeps `J`. -/
theorem sn_growingOf {α : Type} {body : SysM α} (J : KernelData → Prop)
    (keep : ∀ k id start count perms kind, J k → J (StackGrowth.grow k id start count perms kind))
    (hb : ∀ {ctx last : Context} {v : α}, J ctx.kernel → body.run ctx = .ok (v, last) →
      SN ctx.kernel last.kernel)
    {ctx last : Context} {v : α} (j : J ctx.kernel) (ran : (growingStacks body).run ctx = .ok (v, last)) :
    SN ctx.kernel last.kernel := by
  suffices h : ∀ k0, SN k0 ctx.kernel → SN k0 last.kernel from h _ (SN.refl _)
  intro k0 prior
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran prior j
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  revert prior j
  induction fuel generalizing state answers with
  | zero => intro _ _; contradiction
  | succ fuel ih =>
    intro prior j
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · rename_i stack hit
        exact ih _ _ ran (prior.trans (SN.growAt _ _ _ _ _ stack hit)) (keep _ _ _ _ _ _ j)
      · contradiction
    · rename_i val mid ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact prior.trans (hb j ok)
    · contradiction

/-- `SN` gives the inode effect of a reply's handler. -/
theorem fileEffect_of_sn {k u : KernelData} (h : SN k u) : Retry.FileEffect k u :=
  fun sealed free => ⟨(h.1 sealed).1, (h.1 sealed).2, h.2 free⟩

end ProvableZdr.Gate.Proof.Quiet.Handlers
