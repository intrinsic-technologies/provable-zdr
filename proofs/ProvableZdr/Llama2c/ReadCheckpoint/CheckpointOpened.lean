import ProvableZdr.Llama2c.ReadCheckpoint.OpenedFile
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointRefillKernel
import ProvableZdr.Llama2c.Musl.Stdio.FdopenPublic

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng

private theorem heapSysAfterTimers {k m} (times : TimersExpired k m) (sys : HeapSys k) : HeapSys m := by
  induction times with
  | refl => exact sys
  | expire tm hf ht hs _ ih => exact ih (sys.expiredKernel tm hf ht hs)

private theorem openedAfterTimers {k m p old kind} (h : Fdopen.Opened k p old kind)
    (times : TimersExpired k m) : Fdopen.Opened m p old kind := by
  have word (addr : Ptr) (bits : Nat) := Musl.memLoad_of_memory times.memory.1 times.memory.2.1 addr bits
  have cell (ptr : Ptr) (off bits : Nat) : field m ptr off bits = field k ptr off bits := word _ _
  have rep := h.rep.ofFields (congrArg (·.getD {}) times.memory.1) (fun _ _ _ => cell _ _ _)
  exact ⟨rep,(cell ..).trans h.flags,(cell ..).trans h.mode,(cell ..).trans h.rpos,(cell ..).trans h.rend,
    (cell ..).trans h.wbase,(cell ..).trans h.wpos,(cell ..).trans h.wend,(cell ..).trans h.lbf,
    (word ..).trans h.head,(cell ..).trans h.prev,(cell ..).trans h.next,fun nz => (cell ..).trans (h.back nz)⟩

/-- The successful outer fopen return retains the initialized FILE, the
    same allocation and the process geometry established at the first malloc. -/
theorem checkpointOpenedAllocation {a : Fdopen.Context} {v mid nominal J} {o : Fdopen.Out}
    (hp : HeapPost (a.heap v) mid J 720)
    (init : Fdopen.InitializedAt a mid nominal J)
    (ptr : word o.values 0 = word nominal.values 0)
    (nz : word o.values 0 ≠ 0) (times : TimersExpired nominal.store o.store) :
    Fdopen.Opened o.store (word o.values 0) a.old a.kind ∧
    FileHeap.owns J o.store (word o.values 0) allocationBytes ∧
    OpenAllocation a.E o.store (word o.values 0) := by
  rw [ptr] at nz ⊢
  rcases init.2.2 with denied | ok
  · exact (nz denied.1).elim
  · obtain ⟨own,_,opened,k,xs,writes,_,inserted⟩ := ok
    obtain ⟨_,links⟩ := inserted.frame
    have fr := writes.trans links
    have kept := hp.sys.of_kept fr
    have sys := heapSysAfterTimers times kept
    obtain ⟨rd,wr⟩ := FileHeap.allocationAccess hp.inv own
    have view := (congrArg (·.getD {}) times.memory.1).trans fr.space
    refine ⟨openedAfterTimers opened times,own,?_,?_,hp.inv.1.allocBelowTaskSize own,
      hp.inj.of_space view,sys,fun _ foreign => alloc_foreign hp.inv own foreign⟩
    · exact ⟨rd.1,Accessible.of_space' view rd.2⟩
    · exact ⟨wr.1,Accessible.of_space' view wr.2.1,fun x hx => Apart.of_space' view (wr.2.2 x hx)⟩

end ProvableZdr.Llama2c.ReadCheckpoint
