import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryMemory
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryRun
import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectHolder
import ProvableZdr.Gate.Proof.Files.WriteActionHandler

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler.Regular
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk Transfers
open ProvableZdr.Gate.Proof.Files.WriteActions
variable {base : KernelData}
/-- Regular I/O preserves the parent row and all held connect waits,
including when a file-size Transfers.limit queues a signal. -/
abbrev Trace (base k : KernelData) := Rows base k ∧ VsockConnect.Kept base k

local notation "Keeps" => KernelKeeps (Trace base)

theorem unchanged {α} {op : SysM α} (frame : Reads op) : Keeps op := fun h exec => frame exec ▸ h

theorem mapped {α β} (f : α → β) {op : SysM α} (body : Keeps op) : Keeps (f <$> op) := by
  intro c l v h ran
  rw [StateT.run_map] at ran
  cases act : op.run c with
  | error err => rw [act] at ran; contradiction
  | ok pair => obtain ⟨x,mid⟩ := pair; rw [act] at ran; cases ran; exact body h act

local macro "wait_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem signal : Keeps SendSignal.sendFileSizeSignal := by
  intro c last out h ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨tid,c1,cur,tail⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨task,c2,atTask,tail⟩ := run_bind_ok (a := getCurrentTask) tail
  obtain ⟨del,mid,prep,tail⟩ := run_bind_ok (a := SendSignal.prepare tid task Signal.SIGXFSZ Signal.SI_USER) tail
  have eq := io_prepare_kernel (Or.inr rfl) tid task Signal.SI_USER _ _ _ prep
  have old : Trace base mid.kernel := eq ▸ (run_getCurrentTask atTask).1 ▸ (run_getCurrent cur).1 ▸ h
  cases del with
  | dropped | fatal => cases tail; exact old
  | queued info =>
    cases tail
    have unchanged := Census.phaseExact_modifyTask_samePhase mid.kernel tid
      (fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) (fun _ => rfl) (fun _ => rfl)
    exact ⟨⟨fun off => unchanged.1.trans (old.1.phase off),old.1.disposition⟩,
      old.2.modify _ _ (fun t f row held => old.2 _ _ ⟨t,row,held⟩)⟩

private theorem quiet {k u : KernelData} (old : Trace base k) (q : Quiet k u) : Trace base u :=
  ⟨old.1.tables q.tasks q.processes,old.2.trans (.tables q.tasks)⟩

theorem write {k : KernelData} {table : FileTable} (old : Trace base k)
    (d : DescriptorContext k table) (space : AddressSpace) (addr count : BitVec 64) :
    Keeps (Write.executeFile d space addr count) := by
  intro c last v h run
  obtain ⟨_,_,post⟩ := file_kernel_result (post := fun _ => Trace base) d space addr count signal
    (fun _ _ s => s) (fun _ _ _ => quiet old (Quiet.removePrivileges ..))
    (fun _ _ _ choice => quiet old ((privconst% ProvableZdr.Gate.Proof.Machine.ChildTransfers
      ProvableZdr.Gate.Proof.Transfers.writeEffect) _ choice)) h run
  exact post

private theorem access (a : AddressSpace.Access) (buf : List Iovec) (n : Nat) : Keeps (checkIovecsAccess a buf n) := by
  induction buf generalizing n with
  | nil => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
  | cons b bs ih =>
    cases n with
    | zero => simp only [checkIovecsAccess]; exact KernelKeeps.ret _
    | succ n => simp only [checkIovecsAccess]; repeat' first | with_reducible apply KernelKeeps.access | with_reducible apply ih | wait_walk

local macro "regular_wait" : tactic => `(tactic| first
  | with_reducible apply KernelKeeps.access
  | with_reducible apply KernelKeeps.holds
  | with_reducible apply KernelKeeps.before_seal
  | with_reducible apply KernelKeeps.size_refusal_with signal
  | with_reducible apply KernelKeeps.limit
  | with_reducible apply Files.WriteActions.device
  | with_reducible apply Files.WriteActions.unsealed
  | with_reducible apply Files.WriteActions.direct
  | with_reducible apply Files.WriteActions.immutable
  | with_reducible apply access
  | with_reducible apply unchanged (Reads.importIovecs ..)
  | with_reducible apply mapped
  | wait_walk)

private theorem refusal {k : KernelData} (old : Trace base k) (call md cred file opened lim seals size pos n follows)
    (check : Nat → SysM Unit) (reads : ∀ i, Keeps (check i)) :
    Keeps (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact quiet old (Quiet.removePrivileges ..))
    | with_reducible apply reads
    | regular_wait

private theorem writevChoice {k : KernelData} {table : FileTable} (c : Writev.FileTarget.Context k table) :
    Keeps (Writev.Choice.read k (.file c)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show KernelKeeps (Trace base) (α := Writev.FileTarget.Choice k c) _
  unfold WriteError.read
  repeat' regular_wait

theorem writev {k : KernelData} {table : FileTable} (old : Trace base k) (d : DescriptorContext k table)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) : Keeps (Writev.executeFile d space addr n) := by
  unfold Writev.executeFile requireUnsealedWrite WriteIovecKnownContext.refusal?
  repeat' first
    | with_reducible exact KernelKeeps.effect (quiet old ((privconst%
        ProvableZdr.Gate.Proof.Machine.ChildTransfers ProvableZdr.Gate.Proof.Transfers.writevEffect) _ _))
    | (with_reducible apply refusal old; intro n; exact access ..)
    | with_reducible apply writevChoice
    | regular_wait

private theorem readChoice (call pos k ctx regular) : Keeps (readTransferChoice call pos k ctx regular) := by
  unfold readTransferChoice
  repeat' regular_wait

private theorem readEffect {k : KernelData} {table : FileTable} (old : Trace base k)
    (c : Read.FileTarget.Context k table) (ch : Read.FileTarget.Choice k c) : Keeps (Read.effect k (.file c) ch) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply KernelKeeps.effect; exact quiet old (Quiet.offset_after (Quiet.copy (by assumption)) c.openFilePresent _))
    | (apply KernelKeeps.effect; exact quiet old (Quiet.copy (by assumption)))
    | regular_wait

theorem read {k : KernelData} {table : FileTable} (old : Trace base k) (d : DescriptorContext k table)
    (space : AddressSpace) (buffer count : BitVec 64) : Keeps (Read.executeFile d space buffer count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first | with_reducible apply readEffect old | with_reducible apply readChoice | regular_wait

private theorem readvChoice {k : KernelData} {table : FileTable} (c : Readv.Context k table) (reg) :
    Keeps (Readv.Choice.read k c reg) := by
  unfold Readv.Choice.read
  repeat' regular_wait

private theorem readvEffect {k : KernelData} {table : FileTable} (old : Trace base k) (c : Readv.Context k table)
    (ch : Readv.Choice k c) : Keeps (Readv.effect k c ch) := by
  unfold Readv.effect
  repeat' first
    | (apply KernelKeeps.effect; exact quiet old (Quiet.offset_after (Quiet.iovecs (by assumption)) c.openFilePresent _))
    | (apply KernelKeeps.effect; exact quiet old (Quiet.iovecs (by assumption)))
    | regular_wait

theorem readv {k : KernelData} {table : FileTable} (old : Trace base k) (d : DescriptorContext k table)
    (space : AddressSpace) (addr : BitVec 64) (n : BitVec 32) : Keeps (Readv.executeFile d space addr n) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first | with_reducible apply readvEffect old | with_reducible apply readvChoice | regular_wait

end ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler.Regular
