import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ScalarTargets

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers

private theorem driver {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : ProvableZdr.Gate.Proof.Walk.Reads (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  rintro c last v ⟨⟩
  rfl

private theorem readOps {k : KernelData} {table sid} (d : Files.DescriptorContext k table) (space : AddressSpace) (buf count : BitVec 64)
    (access : Files.ReadBuffer d buf.toNat count.toNat) (plain : Transfers.TransferTarget d.openFile.target)
    (watched : ∀ i, d.openFile.target = .socket i → sid = some i) {c last : Context} {out}
    (vs : OnlyVsockSockets c.kernel) (source : c.kernel = k)
    (ran : (Files.FileOperations.read d space buf count access).run c = .ok (out,last)) :
    SelectedFrame sid c.kernel last.kernel := by
  subst k
  have regular : Quiet.Handlers.Walk.From TransferFrame c.kernel (Files.Read.executeFile d space buf count) :=
    ReadOperations.regularRead (TransferFrame.refl c.kernel) d space buf count
  unfold Files.FileOperations.read at ran
  split at ran
  all_goals first
    | exact SelectedFrame.neutral _ (regular (TransferFrame.refl _) ran)
    | exact SelectedFrame.neutral _ (ReadOperations.pipeRead _ _ _ _ _ ran)
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | contradiction
    | skip
  case h_6 file kind =>
    split at ran
    · obtain ⟨v,m,called,rest⟩ := Walk.run_bind_ok ran
      cases rest
      exact driver (by assumption) _ called ▸ SelectedFrame.neutral _ (.refl _)
    · contradiction
  case h_7 id kind =>
    obtain rfl := watched id kind
    split at ran
    · cases ran; exact VsockFrame.neutral (.refl _)
    · apply VsockFrame.transferReceive _ vs d.openFilePresent kind ran

theorem read_body_selected {c last : Context} {out} (args : Files.Read.Arguments)
    {sid : Option SocketId} (vs : OnlyVsockSockets c.kernel)
    (targets : ScalarTargets args.descriptor.toNat sid c.kernel)
    (ran : (Files.Read.execute args).run c = .ok (out,last)) : SelectedFrame sid c.kernel last.kernel := by
  unfold Files.Read.execute at ran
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
    obtain ⟨choice,c4,checked,tail⟩ := Walk.run_bind_ok tail
    have same : c4.kernel = c.kernel := (Transfers.checkedRead _ _ _ _ checked).trans kernel
    cases choice with
    | error e => cases tail; exact same ▸ SelectedFrame.neutral sid (.refl _)
    | ok access =>
      change (Files.FileOperations.read d space args.buffer args.count access).run c4 = .ok (out,last) at tail
      exact same ▸ readOps d space _ _ access kind.1 kind.2 (same ▸ vs) same tail

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
