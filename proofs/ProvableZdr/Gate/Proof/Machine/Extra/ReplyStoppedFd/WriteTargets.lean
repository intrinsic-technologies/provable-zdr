import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WriteRegular
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WriteSocket
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WritePipeSignal

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files
open ProvableZdr.Gate.Contracts.Wire (ok_bind)

def checkedWrite {k : KernelData} {table} (d : DescriptorContext k table) (sp : AddressSpace)
    (b n : BitVec 64) : SysM Outcome := do
  match ← checkWrite "write" d b.toNat n.toNat with
  | .error value => return .returns value
  | .ok access => FileOperations.write d sp b n access

private theorem supportedWrite {k : KernelData} {tab} (d : DescriptorContext k tab)
    (support : ∃ props, d.openFile.target.properties = some props ∧ props.writeSupport = .present)
    (b n : BitVec 64) (c : Context) :
    ∃ result, (checkWrite "write" d b.toNat n.toNat).run c = .ok (result,c) := by
  obtain ⟨props,found,yes⟩ := support
  cases writable : d.openFile.writable? <;> by_cases user : AddressSpace.isUserRange b.toNat n.toNat = true <;>
    simp [checkWrite,writable,transferSupport,found,yes,user,pure,StateT.pure,StateT.run,bind,
      StateT.bind,Except.bind,Except.pure]

theorem writeLookup {c : Context} (a : Write.Arguments) {tab sp}
    (table : c.kernel.currentFileTable? = some tab) (space : c.kernel.currentSpace? = some sp) :
    (Write.execute a).run c = .ok (.returns Errno.EBADF.result,c) ∨
    ∃ d : DescriptorContext c.kernel tab, d.descriptor = a.descriptor.toNat ∧
      (Write.execute a).run c = (checkedWrite d sp a.buffer a.count).run c := by
  have missing (lookup : (descriptorContext? c.kernel tab a.descriptor.toNat).run c = .ok (none,c)) :
      (Write.execute a).run c = .ok (.returns Errno.EBADF.result,c) := by
    simp only [Write.execute,getFileTable,getAddressSpace,StateT.run_bind,StateT.run_get,pure_bind,
      table,space,StateT.run_pure,lookup,ok_bind]
    rfl
  cases atFd : tab.descriptors.get? a.descriptor.toNat with
  | none => exact .inl (missing (VM.descriptorContext_run_none _ _ _ _ atFd))
  | some entry =>
    cases atFile : c.kernel.openFiles.openFiles.get? entry.openFileId with
    | none => exact .inl (missing (VM.descriptorContext_run_dangling _ _ _ _ _ atFd atFile))
    | some f =>
      let d : DescriptorContext c.kernel tab := ⟨a.descriptor.toNat,entry,f,atFd,atFile⟩
      have selected : (descriptorContext? c.kernel tab a.descriptor.toNat).run c = .ok (some d,c) :=
        VM.descriptorContext_run c.kernel tab a.descriptor.toNat entry f c atFd atFile
      right
      refine ⟨d,rfl,?_⟩
      simp only [Write.execute,getFileTable,getAddressSpace,StateT.run_bind,StateT.run_get,pure_bind,
        table,space,StateT.run_pure,selected,ok_bind,checkedWrite]
      cases checked : (checkWrite "write" d a.buffer.toNat a.count.toNat).run c with
      | error e => rfl
      | ok pair => obtain ⟨access,mid⟩ := pair; cases access <;> rfl


theorem scalarWriteAttempt {c : Context} {t tab sp} (a : Write.Arguments)
    (row : c.kernel.currentTask? = some t) (clean : VM.NoKvm c.kernel)
    (table : c.kernel.currentFileTable? = some tab) (space : c.kernel.currentSpace? = some sp)
    (method : ∀ d : DescriptorContext c.kernel tab, d.descriptor = a.descriptor.toNat →
      AttemptResult c ((checkedWrite d sp a.buffer a.count).run c)) :
    AttemptResult c ((Write.execute a).run c) := by
  rcases writeLookup a table space with miss | ⟨d,number,hit⟩
  · rw [miss]; exact ⟨t,row,clean⟩
  rw [hit]
  exact method d number

private theorem checkedSupported {c : Context} {t tab sp} (d : DescriptorContext c.kernel tab) (b n : BitVec 64)
    (row : c.kernel.currentTask? = some t) (clean : VM.NoKvm c.kernel)
    (support : ∃ props, d.openFile.target.properties = some props ∧ props.writeSupport = .present)
    (method : ∀ access, AttemptResult c ((FileOperations.write d sp b n access).run c)) :
    AttemptResult c ((checkedWrite d sp b n).run c) := by
  obtain ⟨result,act⟩ := supportedWrite d support b n c
  unfold checkedWrite
  rw [StateT.run_bind,act,ok_bind]
  cases result with
  | error value => exact ⟨t,row,clean⟩
  | ok access => exact method access

theorem checkedWriteNsm {c : Context} {t tab sp node} (d : DescriptorContext c.kernel tab) (b n : BitVec 64)
    (row : c.kernel.currentTask? = some t) (clean : VM.NoKvm c.kernel) (target : d.openFile.target = .driver (.nsm node)) :
    AttemptResult c ((checkedWrite d sp b n).run c) := by
  have reject : ∃ value, (checkWrite "write" d b.toNat n.toNat).run c = .ok (.error value,c) := by
    cases can : d.openFile.writable? <;>
      simp [checkWrite,can,transferSupport,target,OpenTarget.properties,DriverFile.writeSupport,
        pure,StateT.pure,StateT.run,bind,StateT.bind,Except.bind,Except.pure]
  obtain ⟨v,hit⟩ := reject
  unfold checkedWrite
  rw [StateT.run_bind,hit,ok_bind]
  exact ⟨t,row,clean⟩

theorem checkedWritePipe {c : Context} {t tab sp id} (d : DescriptorContext c.kernel tab) (b n : BitVec 64)
    (row : c.kernel.currentTask? = some t) (clean : VM.NoKvm c.kernel) (target : d.openFile.target = .pipe id)
    (method : AttemptResult c ((Pipe.write d.entry.openFileId d.openFile id b n).run c)) :
    AttemptResult c ((checkedWrite d sp b n).run c) := by
  apply checkedSupported d b n row clean (by rw [target]; exact ⟨_,rfl,rfl⟩)
  intro a
  unfold FileOperations.write
  split <;> rename_i tgt <;> rw [target] at tgt <;> try (cases tgt; done)
  cases tgt
  exact method

theorem checkedWriteSocket {c : Context} {t tab sp id} (d : DescriptorContext c.kernel tab) (b n : BitVec 64)
    (row : c.kernel.currentTask? = some t) (clean : VM.NoKvm c.kernel) (target : d.openFile.target = .socket id)
    (method : AttemptResult c ((Socket.Transfer.send (Socket.Stream.scalar d.entry.openFileId
      (Socket.Message.effectiveFlags d.openFile 0) b (min n.toNat maxRwCount))).run c)) :
    AttemptResult c ((checkedWrite d sp b n).run c) := by
  apply checkedSupported d b n row clean (by rw [target]; exact ⟨_,rfl,rfl⟩)
  intro a
  unfold FileOperations.write
  split <;> rename_i tgt <;> rw [target] at tgt <;> try (cases tgt; done)
  cases tgt
  exact method

theorem checkedWriteFile {c : Context} {t tab sp id} (d : DescriptorContext c.kernel tab) (b n : BitVec 64)
    (row : c.kernel.currentTask? = some t) (clean : VM.NoKvm c.kernel) (target : d.openFile.target = .file id)
    (method : AttemptResult c ((Write.executeFile d sp b n).run c)) :
    AttemptResult c ((checkedWrite d sp b n).run c) := by
  apply checkedSupported d b n row clean (by rw [target]; exact ⟨_,rfl,rfl⟩)
  intro a
  unfold FileOperations.write
  split <;> rename_i tgt <;> rw [target] at tgt <;> try (cases tgt; done)
  cases tgt
  exact method

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
