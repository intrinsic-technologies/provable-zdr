import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Proof.Machine.ExtraDefs
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files ForkHistory

private theorem pairWords {s t addr n} (bytes : Extra.taskBytes s t addr
    (Extra.leBytes 4 n ++ Extra.leBytes 4 (n+1))) :
    Extra.taskBytes s t addr (Extra.leBytes 4 n) ∧ Extra.taskBytes s t (addr+4) (Extra.leBytes 4 (n+1)) := by
  have len : (Extra.leBytes 4 n).length = 4 := by simp [Extra.leBytes]
  constructor
  · intro j small
    have b := bytes j (by rw [List.length_append]; omega)
    simpa only [List.getElem_append_left small] using b
  · intro j small
    have b := bytes (4+j) (by rw [List.length_append,len]; omega)
    have right : ¬ 4+j < (Extra.leBytes 4 n).length := by omega
    simpa only [List.getElem_append_right (Nat.le_of_not_gt right),len,Nat.add_sub_cancel_left,
      Nat.add_assoc] using b

/-- The actual two lowest-free decisions, including the reservation made for the read end. -/
def PipePairChoice (tbl : FileTable) (rd wr : Nat) : Prop :=
  ∃ limit ent, tbl.LowestFree limit 0 rd ∧ (tbl.insert rd ent).LowestFree limit 0 wr

/-- The kernel supplies the descriptor numbers even when the caller has no prior
description of the free slots. Both copied words and both installations use those numbers. -/
theorem forkPipeChoice_after_install {h s w raw answers cpu r}
    (inv : Invariant installed h s w) (call : KernelData.PendingSyscall s.external pid1)
    (buf : raw.arg1 = 0x451080 ∨ raw.arg1 = 0x451088 ∨ raw.arg1 = 0x451090)
    (flags : raw.arg2.setWidth 32 = OpenFlags.O_CLOEXEC)
    (ran : Syscalls.execute s.external 293 raw answers cpu = .ok r) (ok : r.outcome = .returns 0) :
    ∃ tbl rd wr, s.external.fileTable? call.task.fileTable = some tbl ∧ PipePairChoice tbl rd wr ∧
      ∃ space backing, s.external.space? ⟨0⟩ = some space ∧
        space.writeBytes s.external.backing raw.arg1.toNat (littleEndianBytes rd 4 ++ littleEndianBytes wr 4) = some backing ∧
        let id := s.external.freshPipe
        let k := {s.external with backing := backing}
        let first := k.installOpenFile call.task.fileTable rd ⟨.pipe id,0,OpenFlags.O_RDONLY⟩ true
        r.kernel = {(first.installOpenFile call.task.fileTable wr ⟨.pipe id,0,OpenFlags.O_WRONLY⟩ true)
          with pipes := s.external.pipes.insert id {}} := by
  have bss : ∀ j < 8, Pid1BssAddress (raw.arg1.toNat+j) := by
    intro j small
    have bounds : 0x408000 ≤ raw.arg1.toNat ∧ raw.arg1.toNat+8 ≤ 0x554728 := by
      rcases buf with a | a | a <;> rw [a] <;> decide
    exact ⟨by omega,by omega⟩
  have which : catalog.lookup 293 = some (Handler.returning fun a =>
      growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) := rfl
  obtain ⟨v,last,asid,post,grown,out,sweep,result⟩ := Files.dispatch_return which ran
  obtain rfl := Outcome.returns.inj (out.symm.trans ok)
  obtain ⟨mid,body,sameKernel⟩ := growing_direct
    ((privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1 ProvableZdr.Gate.Proof.ForkHistory.pipe2_noGrow)
      inv call.selected bss) grown
  rw [flags] at body
  have page : raw.arg1.toNat + 8 ≤ (raw.arg1.toNat / BackingStore.pageSize + 1) * BackingStore.pageSize := by
    rcases buf with a | a | a <;> rw [a] <;> decide
  have lo := (bss 0 (by decide)).1
  have hi := (bss 7 (by decide)).2
  have spec := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.pipe_create_bss_outcome)
    inv (call := call) raw.arg1 (by omega) (by omega) page ⟨s.external,answers,[],some [],cpu⟩ rfl rfl
  obtain ⟨_,err | good⟩ := spec.2 _ mid body
  · exact Bool.noConfusion (show false = true from err.1)
  obtain ⟨_,space,ft,limit,rd,wr,ent,backing,fileR,fileW,id,mapped,tbl_,lowR,lowW,rfl,rfl,rfl,copy,kernel⟩ := good
  let k := {s.external with backing := backing}
  have safe0 : VM.NoKvm k := ⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩
  have safe1 := (privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1 ProvableZdr.Gate.Proof.ForkHistory.noKvm_installOpenFile_pipe)
    safe0 call.task.fileTable rd s.external.freshPipe OpenFlags.O_RDONLY true
  have safe2 := (privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1 ProvableZdr.Gate.Proof.ForkHistory.noKvm_installOpenFile_pipe)
    safe1 call.task.fileTable wr s.external.freshPipe OpenFlags.O_WRONLY true
  have noKvm : VM.NoKvm last.kernel := by rw [← sameKernel,kernel]; exact ⟨safe2.files,safe2.vms⟩
  change Kvm.releaseUnheld asid last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ noKvm.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  exact ⟨ft,rd,wr,tbl_,⟨limit,ent,lowR,lowW⟩,space,backing,mapped,copy,result.trans (sameKernel.symm.trans kernel)⟩

end ProvableZdr.Gate.Proof.Pid1Prov
