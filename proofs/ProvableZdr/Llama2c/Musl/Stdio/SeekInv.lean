import ProvableZdr.Llama2c.Musl.Stdio.SeekCall
import ProvableZdr.Llama2c.Musl.Stdio.InvMemory
import ProvableZdr.Llama2c.Musl.Stdio.Heap

namespace ProvableZdr.Llama2c.Musl.Stdio.Seek
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

private theorem descriptorPhase {k m tid} (phase : PhaseChanged k m tid) (cur : k.current = some tid)
    {fd target} (h : DescriptorIs k fd target) : DescriptorIs m fd target := by
  obtain ⟨table,entry,opened,selected,slot,found,kind⟩ := h
  have files := congrArg KernelData.openFiles phase.eq_tasks
  change m.openFiles = k.openFiles at files
  exact ⟨table,entry,opened,(Close.phase_table phase cur).trans selected,slot,files ▸ found,kind⟩

private theorem descriptorAfter {k} (d : Description k) (w : BitVec 64) {fd target}
    (h : DescriptorIs k fd target) : DescriptorIs (resulting d w) fd target := by
  unfold resulting
  split
  · exact h
  · obtain ⟨table,entry,opened,selected,slot,found,kind⟩ := h
    by_cases eq : d.file.entry.openFileId = entry.openFileId
    · have same : d.file.openFile = opened := Option.some.inj ((eq ▸ d.file.openFilePresent).symm.trans found)
      refine ⟨table,entry,{ d.file.openFile with offset := d.size },selected,slot,?_,same ▸ kind⟩
      simp [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?,eq]
    · refine ⟨table,entry,opened,selected,slot,?_,kind⟩
      simp only [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert]
      split
      · rename_i same
        exact False.elim (eq (Std.LawfulEqCmp.eq_of_compare same))
      · exact found

/-- The two release seeks preserve every call-boundary FILE, the linked list and
allocations, the gateway queue, and the pending-output budget. -/
theorem preserve {a o rs session H files phase} (call : Post a o rs)
    (inv : StdioInv session (FileHeap.owns H) files phase a.caller.mem) :
    StdioInv session (FileHeap.owns H) files phase o.store := by
  obtain ⟨_,space,backing,before,tid,args,enter,cur,_,_,_,_,_,_,_,leave⟩ := call
  let d := a.desc.afterPhase enter cur
  have running := enter.current.trans cur
  have finishCurrent := (resultingMemory d args.arg3).1.trans running
  apply inv.ofMemory space backing
  · intro fd target live
    exact descriptorPhase leave finishCurrent (descriptorAfter d args.arg3 (descriptorPhase enter cur live))
  · have beforeTty := congrArg KernelData.ttys enter.eq_tasks
    have afterTty := congrArg KernelData.ttys leave.eq_tasks
    have stays : (resulting d args.arg3).ttys = before.external.ttys := by unfold resulting; split <;> rfl
    change o.store.ttys.get? _ = a.caller.mem.ttys.get? _
    exact congrArg (fun ts => ts.get? session.pty) (afterTty.trans (stays.trans beforeTty))
  · exact fun _ _ owned => owned

end ProvableZdr.Llama2c.Musl.Stdio.Seek
