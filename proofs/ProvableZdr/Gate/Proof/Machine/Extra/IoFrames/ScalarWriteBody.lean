import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.SocketSendBody
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ScalarTargets

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers

private theorem driver {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : ProvableZdr.Gate.Proof.Walk.Reads (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  rintro c last v ⟨⟩
  rfl

private theorem writeOps {k : KernelData} {table sid} (d : Files.DescriptorContext k table) (space : AddressSpace) (buf count : BitVec 64)
    (access : Files.WriteBuffer d buf.toNat count.toNat) (plain : Transfers.TransferTarget d.openFile.target)
    (regular : ∀ i, d.openFile.target ≠ .file i) (watched : ∀ i, d.openFile.target = .socket i → sid = some i) {c last : Context} {out}
    (vs : OnlyVsockSockets c.kernel) (source : c.kernel = k)
    (ran : (Files.FileOperations.write d space buf count access).run c = .ok (out,last)) :
    out ≠ .exits → SelectedFrame sid c.kernel last.kernel := by
  intro alive
  subst k
  unfold Files.FileOperations.write at ran
  split at ran
  all_goals first
    | exact (regular _ (by assumption)).elim
    | exact SelectedFrame.neutral _ (PipeEdit.scalar _ _ _ _ _ ran alive).transferFrame
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | contradiction
    | skip
  case h_5 file kind =>
    split at ran
    · obtain ⟨v,m,called,rest⟩ := Walk.run_bind_ok ran
      cases rest
      exact driver (by assumption) _ called ▸ SelectedFrame.neutral _ (.refl _)
    · contradiction
  case h_6 id kind =>
    obtain rfl := watched id kind
    exact VsockFrame.transferSend _ vs d.openFilePresent kind ran alive

theorem write_nonfile_body {c last : Context} {out} (args : Files.Write.Arguments)
    {sid : Option SocketId} (vs : OnlyVsockSockets c.kernel)
    (targets : ScalarTargets args.descriptor.toNat sid c.kernel) (other : Quiet.Handlers.NoFileFd args.descriptor.toNat c.kernel)
    (ran : (Files.Write.execute args).run c = .ok (out,last)) : out ≠ .exits → SelectedFrame sid c.kernel last.kernel := by
  intro alive
  unfold Files.Write.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, ft, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨startEq, found⟩ := Transfers.run_getFileTable ft
  subst c1
  obtain ⟨space, c2, sp, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨d, c3, fd, tail⟩ := Walk.run_bind_ok tail
  have kernel := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fd).trans
    (ProvableZdr.Gate.Proof.Walk.Reads.space sp)
  cases d with
  | none => cases tail; exact kernel ▸ SelectedFrame.neutral sid (.refl _)
  | some d =>
    dsimp only at tail
    have nr := Transfers.run_descriptorContext fd
    have kind := targets table d.entry d.openFile found (nr ▸ d.descriptorPresent) d.openFilePresent
    have noFile := other table d.entry d.openFile found (nr ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨choice,c4,checked,tail⟩ := Walk.run_bind_ok tail
    have same : c4.kernel = c.kernel := (Transfers.checkedWrite _ _ _ _ checked).trans kernel
    cases choice with
    | error e => cases tail; exact same ▸ SelectedFrame.neutral sid (.refl _)
    | ok access =>
      change (Files.FileOperations.write d space args.buffer args.count access).run c4 = .ok (out,last) at tail
      exact same ▸ writeOps d space _ _ access kind.1 noFile.1 kind.2 (same ▸ vs) same tail alive

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
