import ProvableZdr.Llama2c.ReadCheckpoint.SlotGeometry
import ProvableZdr.Llama2c.Calls.SlotLayout
import ProvableZdr.Llama2c.Calls.FcloseSite
import ProvableZdr.Llama2c.Calls.Retained

/-! # Memory shared by the checkpoint stream and the allocator

The stack window is above the release image. The allocator treats the executable
segments, builtin TLS and this stack range as foreign. The size of the window
depends on the call: 1,120 bytes at fopen and 2,208 bytes at fclose. -/

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- A foreign range remains outside the regions of the heap returned by malloc.
    Its separation from the fixed mallocng globals is independent of that heap. -/
theorem foreignOff {E m H H' x} (old : OffHeapRange H x) (inv : HeapInv E m H')
    (fixed : FileHeap.Foreign E x.1 x.2) : OffHeapRange H' x := by
  obtain ⟨r,mem,lo,hi⟩ := fixed
  exact ⟨old.low,fun y hy => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ⟨lo,hi⟩
    (inv.1.regionsForeign y hy r mem),old.ctx,old.statics⟩

namespace StdioLayout
variable {E : HeapEnv} {tp rsp : Ptr} {below above : Nat} (h : StdioLayout E tp rsp below above)

include h

theorem data : FileHeap.Foreign E (BitVec.ofNat 64 dataBase) dataLen :=
  ⟨(0x416fa0, 0x1220), h.dataSeg, by decide, by decide⟩

theorem dataOut {p : Ptr} {n : Nat} (hi : p.toNat + n ≤ dataBase + dataLen) : Outside rsp below above p n := by
  have b := h.stackBase
  have end_ : dataBase + dataLen ≤ 0x419000 := by decide
  exact ⟨Nat.le_trans hi (by decide), .inl (by omega)⟩

omit h in
/-- The FILE header is a prefix of the allocation registered by fdopen. -/
theorem fileApart {H : HeapState} {m : KernelData} {p q : Ptr} {n : Nat}
    (inv : HeapInv E m H) (own : FileHeap.owns H m p allocationBytes) (f : FileHeap.Foreign E q n) :
    NumDisjoint (q, n) (p, Musl.Stdio.fileBytes) := by
  have d := (alloc_foreign inv own f).symm
  apply NumDisjoint.within (show Within (q,n) (q,n) from ⟨Nat.le_refl _, Nat.le_refl _⟩) _ d
  exact ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩

theorem tpFile {H : HeapState} {m : KernelData} {p : Ptr} (inv : HeapInv E m H)
    (own : FileHeap.owns H m p allocationBytes) : NumDisjoint (tp, 8) (p, Musl.Stdio.fileBytes) := by
  apply fileApart inv own
  rw [h.tpEq]
  exact ⟨(0x416fa0, 0x1220), h.dataSeg, by decide, by decide⟩

theorem fileOut {kind : Musl.Stdio.FileKind} {H : HeapState} {m : KernelData} {p : Ptr} (inv : HeapInv E m H)
    (own : FileHeap.owns H m p allocationBytes) (rep : FileRep m p kind)
    (w : Window m rsp below above) : Outside rsp below above p Musl.Stdio.fileBytes := by
  have d := fileApart inv own h.stackForeign
  unfold NumDisjoint at d
  dsimp only at d
  rw [w.base] at d
  exact ⟨rep.readable.1, by have := w.low; omega⟩

/-- The list head can be written without touching mallocng metadata or the
thread-pointer word, even when mallocng owns several disjoint regions. -/
theorem headSafe {H : HeapState} {m : KernelData} (inv : HeapInv E m H) :
    HeapSafe H tp (ListAdd.head, 8) := by
  have off : OffHeapRange H (ListAdd.head, 8) := by
    refine ⟨by decide, ?_, by unfold NumDisjoint; decide, ?_⟩
    · intro r hr
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩
        (by unfold Within; decide : Within (ListAdd.head, 8) ((0x416fa0 : Ptr), 0x1220)) (inv.1.regionsForeign r hr _ h.dataSeg)
    · unfold NumDisjoint
      decide +kernel
  exact ⟨off.low, fun _ hf => fieldApart inv.1.layout off hf, by rw [h.tpEq]; unfold NumDisjoint; decide⟩

end StdioLayout
end ProvableZdr.Llama2c.ReadCheckpoint
