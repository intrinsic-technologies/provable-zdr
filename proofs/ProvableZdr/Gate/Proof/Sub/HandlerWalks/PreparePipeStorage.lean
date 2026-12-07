import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyStorage
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Proof.Machine.ChildPipe
import ProvableZdr.Gate.Proof.Files.WriteActions

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Files.WriteActions Walk

private abbrev FilesUnchanged (fs : FileSystem) {α : Type} (op : SysM α) :=
  KernelKeeps (fun k => k.fileSystem = fs) op

private theorem files_read {fs α op} (reads : @Reads α op) : FilesUnchanged fs op := by
  intro c last v pre ran
  rw [reads ran]
  exact pre

private theorem files_store {fs addr bytes full} : FilesUnchanged fs (writeUserBytes addr bytes full) := by
  intro c last v pre ran
  rcases ForkHistory.writeUserBytes_effect ran with ⟨_,same⟩ | ⟨n,_,copy,_⟩
  · rw [same]; exact pre
  · unfold KernelData.copyToUser at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨t,_,sp,_,b,_,eq⟩ := copy
    rw [← eq]
    exact ((privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.copyFilePages_fs)
      c.kernel t.space addr.toNat (bytes.take n).length).trans pre

/-- Allocating descriptors can update the pipe and open-file tables. The inode
backing is identical across every allocation or copy failure. -/
theorem pipe_create_files {c last : Context} {v buf flags}
    (ran : (Pipe.create buf flags).run c = .ok (v,last)) : last.kernel.fileSystem = c.kernel.fileSystem := by
  suffices keep : FilesUnchanged c.kernel.fileSystem (Pipe.create buf flags) from keep rfl ran
  unfold Pipe.create
  simp only [List.forIn_cons,List.forIn_nil,bind_assoc,pure_bind]
  repeat' (try dsimp only) <;> first
    | with_reducible apply files_read Reads.table
    | with_reducible apply files_read (Reads.limit _)
    | with_reducible apply files_read Reads.task
    | with_reducible apply files_read Reads.getState
    | with_reducible apply files_read Reads.answer
    | with_reducible apply files_read (Reads.reservation ..)
    | with_reducible apply files_read Reads.allocation
    | with_reducible apply files_store
    | with_reducible apply KernelKeeps.ret
    | with_reducible apply KernelKeeps.stop
    | with_reducible apply KernelKeeps.branch
    | (rintro ctx _ _ pre ⟨⟩; exact pre)
    | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
    | split

/-- A single successful or partial write of a descriptor pair changes only its
BSS pages. The kernel's file-descriptor updates are independent of the copy. -/
theorem pipe_pair_memory {s : KernelState} {u : KernelData} {sp bytes b addr}
    (space : s.external.space? ⟨0⟩ = some sp)
    (write : sp.writeBytes s.external.backing addr bytes = some b)
    (bss : ∀ j < bytes.length, Pid1BssAddress (addr+j))
    (spaces : u.spaces = s.external.spaces) (back : u.backing = b)
    (files : u.fileSystem = s.external.fileSystem) : CopyMemory s.external u := by
  refine ⟨spaces,back ▸ VM.writeBytes_nextPage write,files,?_⟩
  intro page away off inside
  rw [back]
  exact (privconst% ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel ProvableZdr.Gate.Proof.ReadParts.writeBytes_read_omit_range)
    (fun j bound => away sp space (addr+j) (bss j bound)) inside write

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
