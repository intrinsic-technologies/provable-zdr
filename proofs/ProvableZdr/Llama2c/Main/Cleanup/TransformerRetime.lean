import ProvableZdr.Llama2c.Main.Cleanup.TransformerRetained

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.Calls Llama2c.RunState

/-- Reuse the planned post of a deterministic destructor block at its actual
    timer-shifted store. The source of the preserved bytes stays fixed. -/
theorem Retained.retime {l source base keep pages fileOpen m z H}
    (old : Retained l source base keep pages fileOpen m H) (timers : TimersExpired m z) :
    Retained l source base keep pages fileOpen z H := by
  have same := Close.expirySame timers
  have mem := CallMem.of_timers timers (old.heap.sys.space.imp (fun _ h => h.1)) (fun _ => False) []
  have kernel := mem.kernel
  have h := old.heap.same same (Musl.CallsReady.expiryKeeps.along timers old.heap.sys.ready) kernel.currentProcess
  have frame {R} (low : ∀ r∈R, r.1.toNat+r.2≤Memory.userLimit) : BytesKept m z R := by
    intro r member i hi
    have addr := toNat_add_ofNat (low r member) hi
    exact mem.bytes _ (by rw [addr]; have := low r member; omega) (fun h => h) (by intro w hw; cases hw)
  have kept := kernelAfterKept (z:={source with external:=z}) old.kernel old.current kernel h.sys (by
    change LaunchState.LowPages (Memory.space z); rw [same.mspace]; exact old.kernel.low)
  refine ⟨h,old.warm,old.charge,kernel.current.trans old.current,
    .ofState (s:={source with external:=z}) (old.timers _ timers),kept,
    ByteFrame.keptTrans old.words (frame (fun r member =>
      Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right 1 r.2) _) (old.heap.keepMapped r member).1)),
    ByteFrame.keptTrans old.allocations (frame (fun _ member => (Musl.Stdio.FileHeap.allocationAccess old.heap.inv member).1.1)),
    ⟨mem.files.1.trans old.files.1,fun p member i hi =>
      (mem.files.2 p (old.files.1 ▸ member) i hi).trans (old.files.2 p member i hi)⟩,
    old.permissions.trans (.ofSpace same.mspace),
    old.image.trans ⟨frame (fun r hr => Nat.le_trans (imageTop r hr) (by decide)),h.window.injective⟩,
    fun found => old.pipeBefore (by unfold KernelData.pipe? at found ⊢; rwa [kernel.pipes] at found),?_⟩
  intro open_
  obtain ⟨tab,fd,f,table,slot,found,target⟩ := old.checkpoint open_
  exact ⟨tab,fd,f,kernel.currentFileTable.trans table,slot,kernel.openFile_static found (.inl ⟨_,target⟩),target⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
