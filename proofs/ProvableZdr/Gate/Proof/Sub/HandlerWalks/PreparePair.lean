import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PreparePipeStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WrapperStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepareSource
import ProvableZdr.Gate.Proof.Pid1Prov.ForkAllocation

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open ProvableZdr.Gate.Proof.Launch (Pipe2Which)
open ForkHistory

/-- The two descriptor installations on a successful pipe2, following the BSS copy. -/
def installPair (k : KernelData) (ft : FileTableId) (rd wr : Nat) (b : BackingStore) : KernelData :=
  let readEnd : OpenFile := ⟨.pipe k.freshPipe,0,OpenFlags.O_RDONLY⟩
  let writeEnd : OpenFile := ⟨.pipe k.freshPipe,0,OpenFlags.O_WRONLY⟩
  let copied := {k with backing := b}
  let first := copied.installOpenFile ft rd readEnd true
  {(first.installOpenFile ft wr writeEnd true) with pipes := k.pipes.insert k.freshPipe {}}

private theorem which_bounds (which : Pipe2Which) :
    0x408000 ≤ which.fildes.toNat ∧ which.fildes.toNat + 8 ≤ 0x554728 ∧
      which.fildes.toNat + 8 ≤ (which.fildes.toNat / BackingStore.pageSize + 1) * BackingStore.pageSize := by
  cases which <;> decide

/-- The read end is still present after installing the distinct write descriptor. -/
theorem read_end_of_pair {s u : KernelState} {p : KernelData.PendingSyscall s.external pid1}
    {b table rd wr} (found : s.external.fileTable? p.task.fileTable = some table)
    (choices : Pid1Prov.PipePairChoice table rd wr)
    (after : u.external = (installPair s.external p.task.fileTable rd wr b).setTask pid1 {p.task with phase := .user}) :
    descriptorFile? u pid1 rd = some ⟨.pipe s.external.freshPipe,0,OpenFlags.O_RDONLY⟩ := by
  obtain ⟨_, _, _,low⟩ := choices
  have different : wr ≠ rd := by
    have free := (lowestFree_spec low).1
    rw [occupied_insert] at free
    rintro rfl
    simp at free
  let r : OpenFile := ⟨.pipe s.external.freshPipe,0,OpenFlags.O_RDONLY⟩
  let w : OpenFile := ⟨.pipe s.external.freshPipe,0,OpenFlags.O_WRONLY⟩
  let k := {s.external with backing := b}
  let first := k.installOpenFile p.task.fileTable rd r true
  let both := first.installOpenFile p.task.fileTable wr w true
  have old : k.task? pid1 = some p.task := Option.get_mem p.present
  have table1 : first.fileTable? p.task.fileTable = some (table.insert rd ⟨k.freshOpenFile,true⟩) :=
    fileTable?_installed k found rd r true
  have row : u.external.task? pid1 = some {p.task with phase := .user} := by simp [after,task?_setTask]
  have view : descriptorFile? u pid1 rd = descriptorFile? {s with external := both} pid1 rd := by
    have tabs : u.external.fileTables = both.fileTables := by rw [after]; rfl
    have opens : u.external.openFiles = both.openFiles := by rw [after]; rfl
    have parent : both.task? pid1 = some p.task := old
    simp only [descriptorFile?,row,parent,Option.bind_eq_bind,Option.bind_some,KernelData.fileTable?,tabs,opens]
  rw [view,descriptorFile?_installed s first old table1 wr w true rd,ite_eq_right (Ne.symm different)]
  rw [descriptorFile?_installed s k old found rd r true rd,ite_eq_left rfl]

/-- Recover the four-byte read descriptor from the actual eight-byte write, even
when the two descriptors are not consecutive. -/
theorem pair_word {h s w u t sp rd wr b} (inv : Invariant installed h s w) (which : Pipe2Which)
    (found : u.external.task? pid1 = some t) (home : t.space = ⟨0⟩) (mapped : s.external.space? ⟨0⟩ = some sp)
    (space : u.external.space? ⟨0⟩ = some sp) (backing : u.external.backing = b)
    (write : sp.writeBytes s.external.backing which.fildes.toNat (littleEndianBytes rd 4 ++ littleEndianBytes wr 4) = some b) :
    memory u pid1 which.fildes.toNat 4 = some (octets (littleEndianBytes rd 4)) := by
  let addr := which.fildes.toNat
  have ⟨lo,hi,one⟩ := which_bounds which
  obtain ⟨sp',_,_,view,page,bp,_,read,allocated,_,_,_,_,_⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.bss_page_props)
      inv addr 8 lo hi (by decide) one
  cases Option.some.inj (view.symm.trans mapped)
  have bytes (j : Nat) (lt : j < 4) : sp.readByte? b .read (addr+j) =
      some ((littleEndianBytes rd 4)[j]'(show j < 4 from lt)) := by
    have self := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.writeBytes_readByte_self)
      (inv.endpoint.refined.machine.separateBacking sp mapped) page bp read allocated (by exact one) write j
        (show j < 8 by omega)
    apply self.trans
    exact congrArg some (List.getElem_append_left' (show j < (littleEndianBytes rd 4).length from lt) (littleEndianBytes wr 4)).symm
  have user (j : Nat) (lt : j < 4) : AddressSpace.isUserAddress (addr+j) = true := by
    change decide (addr+j < 2^47 - BackingStore.pageSize) = true
    apply decide_eq_true
    change addr+8 ≤ 0x554728 at hi
    unfold BackingStore.pageSize
    omega
  have parsed : (sp.readPrefix b .read addr 4).bytes = littleEndianBytes rd 4 := by
    have b0 := bytes 0 (by decide)
    have u0 := user 0 (by decide)
    simp only [Nat.add_zero] at b0 u0
    simp only [AddressSpace.readPrefix,u0,user 1 (by decide),user 2 (by decide),user 3 (by decide),
      Bool.not_true,Bool.false_eq_true,ite_false,b0,bytes 1 (by decide),bytes 2 (by decide),bytes 3 (by decide),
      show addr+1+1=addr+2 by omega,show addr+2+1=addr+3 by omega]
    simp [littleEndianBytes,List.range,List.range.loop]
  change memory u pid1 addr 4 = _
  unfold memory
  simp only [found,home,space,backing,parsed,Option.bind_eq_bind,Option.bind_some]
  simp [littleEndianBytes,guard,pure]

/-- The observer's pipe id, the reader OFD and the empty output queue all come
from this allocation edge. -/
theorem created_pair {h s w answers u es t sp rd wr b} (inv : Invariant installed h s w)
    (target : MachineInv u) (which : Pipe2Which) {pending : KernelData.PendingSyscall s.external pid1}
    {c : Call} (who : c.tid = pid1) (nr : c.nr = 293) (addr : c.args.arg1 = which.fildes)
    (result : c.result = some 0) (tbl : s.external.fileTable? pending.task.fileTable = some t)
    (choices : Pid1Prov.PipePairChoice t rd wr) (vm : s.external.space? ⟨0⟩ = some sp)
    (write : sp.writeBytes s.external.backing which.fildes.toNat (littleEndianBytes rd 4 ++ littleEndianBytes wr 4) = some b)
    (after : u.external = (installPair s.external pending.task.fileTable rd wr b).setTask pid1 {pending.task with phase := .user}) :
    let e := Edge.mk s (.reply answers) u es
    let id := s.external.freshPipe
    createdPipe e c = some id ∧ ∃ r bytes, memory u pid1 c.args.arg1.toNat 4 = some bytes ∧
      descriptorId u pid1 (little bytes) = some r ∧ Llama2c.pipeBytes u id = [] := by
  dsimp only
  have read := read_end_of_pair tbl choices after
  have short : rd < 8 := by
    rcases Nat.lt_or_ge rd 8 with small | large
    · exact small
    · have bad := target.fds.1.2.2.2.2.2.2.2.2 rd large
      rw [read] at bad
      cases bad
  have task : u.external.task? pid1 = some {pending.task with phase := .user} := by simp [after,task?_setTask]
  have home := inv.endpoint.refined.machine.images.taskSpace pending.task (Option.get_mem pending.present)
  have space : u.external.space? ⟨0⟩ = some sp := by rw [after]; exact vm
  have back : u.external.backing = b := by rw [after]; rfl
  have data := pair_word inv which task home vm space back write
  have scalar := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.little_littleEndianBytes_4)
    (show rd < 2^32 by omega)
  constructor
  · simp [createdPipe,nr,result,who,addr,data,scalar,read,guard,bind,Option.bind]
  · have file := read
    simp only [descriptorFile?,task,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at file
    obtain ⟨tab,has,ent,atRd,_⟩ := file
    refine ⟨ent.openFileId,_,addr ▸ data,?_,?_⟩
    · simp only [descriptorId,task,scalar,has,atRd,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    · simp [Llama2c.pipeBytes,KernelData.pipe?,after,installPair,KernelData.setTask]

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
