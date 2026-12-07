import ProvableZdr.Llama2c.RunState.Machine.ReturnWindow

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Mallocng Musl.Stdio
open Llama2c.Main Constructor

theorem fieldBytes {p J m} (entry : Entry p) (field : MemoryAt p J m) :
    BytesKept p.call.mem m p.fixed :=
  ByteFrame.keptTrans (ByteFrame.keptMono entry.prelude (fun _ hr => List.mem_append_left _ hr))
    (ByteFrame.keptMono field.retained (fun _ hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))

theorem fieldPipes {a b : KernelData} (path : KernelPath a b) : b.pipes=a.pipes := by
  induction path with
  | refl => rfl
  | stores _ edit ih => obtain ⟨_,rfl⟩ := edit.eq; exact ih
  | returned _ post ih => exact post.frame.pipes.trans ih

/-- Shutdown globals and the launch TID survive each completed calloc. This
    holds on both null and allocated results, before the final guard is tested. -/
theorem globalsAtField {l ds H session J m} (cut : CutState l .state ds H)
    (entry : Entry (callerAt l (atPrefix l ds) H session))
    (field_ : MemoryAt (callerAt l (atPrefix l ds) H session) J m) :
    CallLegs.ExitReads m ∧ memLoad m 0x4180a8 32=BitVec.ofNat 32 l.tid.val := by
  let s := atPrefix l ds
  let base := reg s .rsp+8
  have h (p : BitVec 64) (n : Nat)
      (inside : (p,n)∈([(0x416fa8,8),(0x416fe0,8),(0x417328,4),(0x417320,1),(0x418078,8),(0x4180a8,4)] : List Range)) :
      (p,n)∈retained s base := List.mem_append_right _ (List.mem_append_right FileHeap.staticRanges inside)
  have fields : BytesKept s.external m (retained s base) := fieldBytes entry field_
  have fini := h 0x416fa8 8 (by decide)
  have weak := h 0x416fe0 8 (by decide)
  have lock := h 0x417328 4 (by decide)
  have tid := h 0x4180a8 4 (by decide)
  have flag := h 0x417320 1 (by decide)
  have access := @keptRangeAtField l s H session J m field_
  exact ⟨⟨⟨(access fini).read,(FileHeap.fieldKept fields fini (off:=0) (bits:=64) (by decide)).trans cut.shutdown.fini.2⟩,
    ⟨(access weak).read,(FileHeap.fieldKept fields weak (off:=0) (bits:=64) (by decide)).trans cut.shutdown.weak.2⟩,
    ⟨(access lock).read,(FileHeap.fieldKept fields lock (off:=0) (bits:=32) (by decide)).trans cut.shutdown.lock.2⟩,
    (access tid).read,(access flag).read⟩,
    (FileHeap.fieldKept fields tid (off:=0) (bits:=32) (by decide)).trans (cut.tid (by decide))⟩

end ProvableZdr.Llama2c.RunState.Machine
