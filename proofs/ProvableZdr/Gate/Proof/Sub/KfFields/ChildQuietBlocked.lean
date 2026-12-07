import ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuietResume
import ProvableZdr.Gate.Proof.Sub.KfChild.QuietBlocked
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOthersProof
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch
import ProvableZdr.Gate.Proof.Machine.ProcessExec
import ProvableZdr.Gate.Proof.Machine.ProcessExitGroup
import ProvableZdr.Gate.Proof.Files.VsockTransfer
import ProvableZdr.Gate.Proof.Files.Dispatch

/-! # A blocked gate-child call keeps the caller calm

The gate child (a task other than PID 1 not running the engine) issues only the numbers of
`childGateNumbers`; of those only `write` (1) and `pause` (34) can block: the others return
(`Files.dispatch_return`), install an image or fail (`execve`), or exit (`exit_group`).

The caller is the selected task, so its row is calm in the source (the G1,
`KfSigkill.gateQuiet`). A blocked `write` is walked by `CalmWalk` for `RowsResume (· = tid)`
(`ChildQuietResume.lean`): every descriptor of the caller is a `TransferTarget`
(`KernelFrame.callerTargets`), a regular file or a driver file never blocks, a pipe is
`calm_pipeWrite`, and a socket is the VSOCK `CalmWalk.send`. A `pause` is `block .pause`
(`CalmWalk.block`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket ProvableZdr.Gate.Proof Walk Transfers
open ProvableZdr.Gate.Proof.Sub.KfChild

section Walks
variable {F : KernelData → Prop} [CalmWalk.Property F]

local macro "calm_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact CalmWalk.read Walk.Reads.getState
  | with_reducible exact CalmWalk.read Walk.Reads.task
  | with_reducible exact CalmWalk.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret (base := (CalmWalk.State _))
  | with_reducible apply Files.WriteActions.KernelKeeps.stop (base := (CalmWalk.State _))
  | with_reducible apply Files.WriteActions.KernelKeeps.branch (base := (CalmWalk.State _))
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

/-- Copy of `TaskIO.socketSend` (`Sub/KfFields/TaskIODispatch.lean`), for `CalmWalk`. -/
theorem calm_socketSend (it : SocketTransfer) (addressed : Bool) :
    CalmWalk.Keeps F (Transfer.send it addressed) := by
  intro ctx last out h ran
  unfold Transfer.send at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol h.2.2.2 held
  dsimp only at tail
  try simp only [kind] at tail
  apply (show CalmWalk.Keeps F _ from ?_) h tail
  repeat' first
    | with_reducible apply CalmWalk.send
    | with_reducible apply CalmWalk.read (Reads.errors _)
    | calm_step

theorem gap_never (call : String) :
    BlockEntry.NeverBlocks (DriverFile.transferGap call : SysM Outcome) := by
  unfold DriverFile.transferGap
  exact BlockEntry.NeverBlocks.throws _

/-- A regular-file `write` never blocks. -/
theorem file_never {k : KernelData} {table : FileTable} (d : DescriptorContext k table)
    (space : AddressSpace) (buf count : BitVec 64) :
    BlockEntry.NeverBlocks (Write.executeFile d space buf count) := by
  unfold Write.executeFile
  repeat' nonblocking_step

/-- A blocked `write` on a `TransferTarget` keeps `CalmWalk.State`. -/
theorem blocked_writeTarget {k : KernelData} {table : FileTable}
    (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace)
    (buf count : BitVec 64) (access : WriteBuffer d buf.toNat count.toNat)
    {ctx last : Context} (h : CalmWalk.State F ctx.kernel)
    (ran : (FileOperations.write d space buf count access).run ctx = .ok (.blocked, last)) :
    CalmWalk.State F last.kernel := by
  unfold FileOperations.write at ran
  split at ran
  · exact BlockEntry.NeverBlocks.elim (file_never d space buf count) ran
  · exact (plain.1 _ (by assumption)).elim
  · exact (plain.2.1 _ (by assumption)).elim
  · exact calm_pipeWrite _ _ _ _ _ h ran
  · refine BlockEntry.NeverBlocks.elim ?_ ran
    repeat' (first | with_reducible apply gap_never | nonblocking_step)
  · exact calm_socketSend _ _ h ran
  · exact (plain.2.2 _ (by assumption)).elim
  · exact BlockEntry.NeverBlocks.elim (BlockEntry.NeverBlocks.throws _) ran
  · exact BlockEntry.NeverBlocks.elim (BlockEntry.NeverBlocks.throws _) ran

/-- A blocked `write` by a task whose descriptors are all `TransferTarget`s keeps
`CalmWalk.State`. -/
theorem blocked_write_calm {ctx last : Context} {args : Write.Arguments}
    (targets : CallerTargets ctx.kernel) (h : CalmWalk.State F ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (.blocked, last)) : CalmWalk.State F last.kernel := by
  unfold Write.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : CalmWalk.State F mid.kernel := same ▸ h
  cases d with
  | none => cases tail
  | some d =>
    dsimp only at tail
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent
      d.openFilePresent
    obtain ⟨checked, c1, check, r⟩ := run_bind_ok tail
    have same' := checkedWrite _ _ _ _ check
    have p : CalmWalk.State F c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r
    · exact blocked_writeTarget d plain space _ _ _ p r

end Walks

/-- A gate child (not the engine) whose pending call blocks keeps a calm row. -/
theorem gate_blocked_calm {h s w answers r} {tid : Tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (blocked : r.outcome = .blocked) : KfChild.CalmRow r.kernel tid := by
  have mi := src.machine
  obtain ⟨cur, callFound, _⟩ := pendingSyscall_lookup call
  have quiet := KfSigkill.gateQuiet KfSigkill.pid1ResumeOthers inv src
  have lone : LoneGroup s.external := by
    intro a ta b tb ra na rb nb
    obtain ⟨_, alone, _⟩ := KernelFrame.childApart mi ra na
    rcases alone b tb rb with same | init
    · subst same; rw [ra] at rb; cases rb; rfl
    · exact absurd init nb
  have row : CalmRow s.external tid := by
    intro t p found _ _ _ _
    rw [callFound] at found
    cases found
    exact quiet tid call.task cur child callFound (KfSigkill.pending_running call)
  have base : CalmWalk.State (RowsResume (· = tid)) s.external :=
    ⟨⟨fun q e => by subst e; exact row, lone, fun q e => by subst e; exact child⟩,
      Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩
  have listed := (mi.childCalls.gate.pending tid child call gate).allowed
  obtain ⟨_, facts⟩ := mi.procs
  have returning (n : BitVec 64) {body} (which : catalog.lookup n = some (Handler.returning body))
      (nr : Engine.syscallNumber call.entry.context = n) : False := by
    rw [nr] at ran
    obtain ⟨_, _, _, _, _, out, _⟩ := Files.dispatch_return which ran
    rw [blocked] at out
    cases out
  simp only [childGateNumbers, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with n | n | n | n | n | n | n | n
  · -- write
    rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
    let site (k : KernelData) := CallerTargets k ∧ CalmWalk.State (RowsResume (· = tid)) k
    have grow : ∀ k id st count pm kind, site k → site (StackGrowth.grow k id st count pm kind) := by
      intro k id st count pm kind h
      refine ⟨h.1.grow id st count pm kind, ?_⟩
      unfold StackGrowth.grow
      split <;> exact ⟨⟨h.2.1.1.setter (SetterFrame.of_tables rfl rfl),
        h.2.1.2.1.of_rows (fun _ t row => ⟨t, row, rfl⟩), h.2.1.2.2⟩,
        ⟨h.2.2.1.root, h.2.2.1.init, h.2.2.1.actions⟩, ⟨h.2.2.2.1.files, h.2.2.2.1.vms⟩, h.2.2.2.2⟩
    obtain ⟨ctx, last, ⟨_, targets, held⟩, body, kernel⟩ := blocked_catalog_body_at
      (op := fun a => Write.execute (Write.Arguments.decode a)) site
      ⟨KernelFrame.callerTargets mi call, base⟩ grow rfl ran blocked
    rw [kernel]
    exact (blocked_write_calm targets held body).1.1 tid rfl
  · exact (returning 33 rfl (BitVec.eq_of_toNat_eq n)).elim
  · -- pause
    rw [show Engine.syscallNumber call.entry.context = 34 from BitVec.eq_of_toNat_eq n] at ran
    have which : catalog.lookup 34 = some (fun _ => Pause.execute) := rfl
    exact (Walk.dispatch_rel (R := fun k => CalmRow k tid) (post := fun _ => True) which
      (fun body => ⟨(CalmWalk.block (F := RowsResume (· = tid)) .pause base body).1.1 tid rfl, trivial⟩)
      (fun old q => old.setter (SetterFrame.of_tables q.tasks q.processes)) ran).1
  · have res := (Procs.ExecCall.dispatch_descriptors mi facts call (BitVec.eq_of_toNat_eq n) ran).1
    rw [blocked] at res
    cases res
  · exact (returning 117 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 119 rfl (BitVec.eq_of_toNat_eq n)).elim
  · have exits := (Procs.ExitGroupCall.dispatchResult mi facts call (BitVec.eq_of_toNat_eq n) ran).1
    rw [blocked] at exits
    cases exits
  · exact (returning 302 rfl (BitVec.eq_of_toNat_eq n)).elim

end ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
