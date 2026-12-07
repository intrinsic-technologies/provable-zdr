import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosedField

namespace ProvableZdr.Llama2c.ReadCheckpoint.FileReader
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Composition Mallocng StackWords

private theorem tableKept {m m' : KernelData} {ws} (h : KeptBytes m m' ws) :
    m'.currentFileTable? = m.currentFileTable? := by
  obtain ⟨back,rfl⟩ := h.eq
  rfl

/-- The timer-aware fclose post carries the descriptor-table erase through the
release free and the trailing timer history. -/
theorem timerTable {a tid o rs} (out : Fclose.Timer.Outcome a tid o rs) :
    o.store.currentFileTable? =
      a.caller.mem.currentFileTable?.map (·.erase (BitVec.ofNat 32 a.kind.fd).toNat) := by
  obtain ⟨_,_,_,mid,records,_,w,inner,result,H',_,closed,hook,heap,time,repaired,_,_,_⟩ := out
  obtain ⟨_,freeFrame⟩ := Fclose.releaseFrame hook
  have endTable : result.store.currentFileTable? = inner.mem.currentFileTable? :=
    heap.frame.currentFileTable
  obtain ⟨f,cb,flush,close,_,post⟩ := closed.calls
  obtain ⟨start, nominal, before, nominalPost, after_, eq⟩ := post
  obtain ⟨abi, zero, site, ans, id, args, k, m, log, cur, phase, made, arg, allowed,
      outcome, phase2, table, ttys, fs, space, backing, midStore, record, df⟩ := nominalPost
  have preTable : cb.mem.currentFileTable? = a.caller.mem.currentFileTable? := by
    rw [close.mem]
    apply (tableKept (KeptBytes.store _ _ _)).trans
    apply (tableKept ((Fflush.pushFrame f).trans (Fflush.clearFrame _ _))).trans
    rw [flush.mem]
    exact tableKept ((Fflush.pushFrame a.caller).trans (KeptBytes.store _ _ _))
  have initial := (Close.phase_table phase (phase.current.symm.trans cur)).trans
    ((expiredSelection before).1.trans ((tableKept (Close.spillFrame cb)).trans preTable))
  have innerTable : inner.mem.currentFileTable? = mid.store.currentFileTable? := tableKept freeFrame
  have outTable : o.store.currentFileTable? = mid.store.currentFileTable? :=
    (expiredSelection time).1.trans (endTable.trans innerTable)
  have midTable := (expiredSelection after_).1
  rw [outTable,midTable,midStore]
  apply (tableKept (KeptBytes.store m (cb.rsp-16) (0x40ef27 : Ptr))).trans
  exact table.trans (congrArg (fun tab : Option FileTable =>
    tab.map (·.erase (BitVec.ofNat 32 a.kind.fd).toNat)) initial)

/-- Availability is preserved when a close returns to the pre-open table. -/
theorem availableOfSameTable {a k : KernelData}
    (before : OpenLookup.Available a 3)
    (tables : k.currentFileTable? = a.currentFileTable?) :
    OpenLookup.Available k 3 := by
  intro table selected
  rw [tables] at selected
  exact before table selected

end ProvableZdr.Llama2c.ReadCheckpoint.FileReader
