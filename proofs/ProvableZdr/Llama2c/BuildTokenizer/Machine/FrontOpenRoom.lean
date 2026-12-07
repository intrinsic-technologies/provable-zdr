import ProvableZdr.Llama2c.BuildTokenizer.BuildMainPath

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio
open Llama2c.Calls

/-- The tokenizer's pending open retains the chosen descriptor table and
    the readable /t pathname through each table malloc, including accepted
    timer expiries inside the allocator. -/
theorem openRoomAfterTable {c : HeapCall} {o J ptr}
    (post : HeapPost c o J)
    (apart : ∀ k ∈ c.keep, ∀ r ∈ c.H.regions, NumDisjoint (keepRange k) r.range)
    (keep : FileHeap.Covered c.keep ptr 8) (read : Readable c.call.mem ptr 8)
    (before : OpenEntry.KernelRoom c.call.mem ptr true) :
    Nonempty (OpenEntry.KernelRoom o.store ptr true) := by
  have kernel := post.frame.kernel
  obtain ⟨task,phase,oldTask,newTask⟩ := kernel.currentTask
  obtain ⟨space,selected,_⟩ := post.sys.space
  have spaces : Memory.space c.call.mem = before.space := by simp [Memory.space,before.selected]
  have path := Build.mainPathAfterMalloc post apart keep read (spaces ▸ before.path)
  simp only [Memory.space,selected,Option.getD_some] at path
  have contexts := KernelKept.field_eq KernelData.fsContexts (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) kernel
  have cwd : o.store.currentFsContext? = c.call.mem.currentFsContext? := by
    unfold KernelData.currentFsContext? KernelData.fsContext?
    rw [oldTask,newTask,contexts]
    rfl
  have host := KernelKept.field_eq KernelData.hostFacts (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) kernel
  exact ⟨⟨_,before.proc,before.limit,space,before.table,before.ctx,newTask,
    kernel.currentProcess.trans before.process,before.descriptorLimit,selected,
    kernel.currentFileTable.trans before.descriptors,cwd.trans before.cwd,
    (congrArg (·.fileIdentitiesMapped) host).trans before.mapped,post.sys.ready.kvm,path,
    fun table found => before.available table (kernel.currentFileTable.symm.trans found)⟩⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
