import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogIODispatch
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogRegularIO
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls

private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : Walk.Reads (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  rintro c last v ⟨⟩
  rfl

private theorem readOps {k : KernelData} {table} (d : Files.DescriptorContext k table)
    (space : AddressSpace) (buf count : BitVec 64) (access : Files.ReadBuffer d buf.toNat count.toNat)
    (plain : Transfers.TransferTarget d.openFile.target) {c last : Context} {out}
    (prior : RetryIO.StateAt c.kernel c.kernel) (source : c.kernel = k)
    (ran : (Files.FileOperations.read d space buf count access).run c = .ok (out,last)) :
    Same c.kernel last.kernel := by
  subst k
  unfold Files.FileOperations.read at ran
  split at ran
  all_goals first
    | exact regularRead rfl d _ _ _ rfl ran
    | exact (RetryIO.firstPipeRead _ _ _ _ _ prior ran).1
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | contradiction
    | skip
  case h_6 file kind =>
    split at ran
    · obtain ⟨_, _, called, rest⟩ := run_bind_ok ran
      cases rest
      rw [driverRead (by assumption) _ called]
    · contradiction
  case h_7 id kind =>
    split at ran
    · cases ran; rfl
    · exact (socketReceive _ _ prior ran).1

private theorem readBody {c last : Context} {out} (args : Files.Read.Arguments)
    (targets : Transfers.CallerTargets c.kernel) (prior : RetryIO.StateAt c.kernel c.kernel)
    (ran : (Files.Read.execute args).run c = .ok (out,last)) : Same c.kernel last.kernel := by
  unfold Files.Read.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := Transfers.front tail
  cases d <;> dsimp only at tail
  · cases tail; exact same ▸ rfl
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, next, check, tail⟩ := run_bind_ok tail
    have eq : next.kernel = c.kernel := (Transfers.checkedRead _ _ _ _ check).trans same
    cases checked <;> dsimp only at tail
    · cases tail; exact eq ▸ rfl
    · exact eq ▸ readOps d space _ _ _ plain (eq ▸ prior) eq tail

theorem read (q : FsContext → Prop) : RawRows q [0] := by
  intro h s w tid answers r call _ src _ member ran all
  rw [BitVec.eq_of_toNat_eq (y := 0#64) (List.mem_singleton.mp member)] at ran
  apply of_table_eq _ all
  exact ioDispatch (op := fun a => Files.Read.execute (.decode a)) src.machine rfl
    (KernelFrame.callerTargets src.machine call) (fun _ id start n perm kind held => held.grow id start n perm kind)
    (fun targets prior body => readBody _ targets prior body) ran

private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : Walk.Reads (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  rintro c last v ⟨⟩
  rfl

private theorem writeOps {k : KernelData} {table} (d : Files.DescriptorContext k table)
    (space : AddressSpace) (buf count : BitVec 64) (access : Files.WriteBuffer d buf.toNat count.toNat)
    (plain : Transfers.TransferTarget d.openFile.target) {c last : Context} {out}
    (prior : RetryIO.StateAt c.kernel c.kernel) (source : c.kernel = k)
    (ran : (Files.FileOperations.write d space buf count access).run c = .ok (out,last)) :
    Same c.kernel last.kernel := by
  subst k
  unfold Files.FileOperations.write at ran
  split at ran
  all_goals first
    | exact regularWrite d _ _ _ rfl ran
    | exact (RetryIO.firstPipeWrite _ _ _ _ _ prior ran).1
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | contradiction
    | skip
  case h_5 file kind =>
    split at ran
    · obtain ⟨_, _, called, rest⟩ := run_bind_ok ran
      cases rest
      rw [driverWrite (by assumption) _ called]
    · contradiction
  case h_6 id kind =>
    exact (socketSend _ _ prior ran).1

private theorem writeBody {c last : Context} {out} (args : Files.Write.Arguments)
    (targets : Transfers.CallerTargets c.kernel) (prior : RetryIO.StateAt c.kernel c.kernel)
    (ran : (Files.Write.execute args).run c = .ok (out,last)) : Same c.kernel last.kernel := by
  unfold Files.Write.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := Transfers.front tail
  cases d <;> dsimp only at tail
  · cases tail; exact same ▸ rfl
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, next, check, tail⟩ := run_bind_ok tail
    have eq : next.kernel = c.kernel := (Transfers.checkedWrite _ _ _ _ check).trans same
    cases checked <;> dsimp only at tail
    · cases tail; exact eq ▸ rfl
    · exact eq ▸ writeOps d space _ _ _ plain (eq ▸ prior) eq tail

theorem write (q : FsContext → Prop) : RawRows q [1] := by
  intro h s w tid answers r call _ src _ member ran all
  rw [BitVec.eq_of_toNat_eq (y := 1#64) (List.mem_singleton.mp member)] at ran
  apply of_table_eq _ all
  exact ioDispatch (op := fun a => Files.Write.execute (.decode a)) src.machine rfl
    (KernelFrame.callerTargets src.machine call) (fun _ id start n perm kind held => held.grow id start n perm kind)
    (fun targets prior body => writeBody _ targets prior body) ran

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
