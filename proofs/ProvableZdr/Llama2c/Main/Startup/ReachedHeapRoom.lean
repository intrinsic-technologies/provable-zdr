import ProvableZdr.Llama2c.Main.Startup.ReachedAux
import ProvableZdr.Llama2c.Calls.HeapHere

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls

/-- Every named mallocng static field lies below the launch stack window and
    outside errno. Check both properties directly for the linked release. -/
private theorem staticFields : (rodataFields ++ globalFields).all (fun f => decide
    (f.range.1.toNat + f.range.2 ≤ 0x419000 ∧
      (f.range.1.toNat + f.range.2 ≤ 0x418078 ∨ 0x418080 ≤ f.range.1.toNat) ∧
      (f.range.1.toNat + f.range.2 ≤ 0x4180ac ∨ 0x4180b0 ≤ f.range.1.toNat))) = true := by
  decide +kernel

/-- At main, mallocng's full caller geometry covers the 32 KiB below launch
    RSP. The memory argument for later calls is the same store as the heap,
    FILE state, TLS pointer and auxiliary vector. -/
theorem MainInput.heapHere {s c o rs d tid input launch}
    (load : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) (h : Input s c)
    (init : Initialized s c o rs) (main : MainInput s o d) (sys : HeapSys d.mem)
    (foreign : List Range) (mapped : RangesMapped s.external foreign) :
    HeapHere ⟨Img.code,foreign⟩ (emptyHeap (spaceDataPages (Memory.space s.external))) 0x418078 []
      d.mem (Boot.initialRsp s) 32768 0 := by
  let raw := Boot.initialRsp s
  have win := (main.stackWindow h init).shrink (by decide : 32768 ≤ 65536) (Nat.le_refl 0)
  let w := windowRange raw 32768 0
  have high : 0x415de8+65536 ≤ raw.toNat := h.high
  have top : raw.toNat+464 ≤ Memory.userLimit := h.tables.range
  have pos : w.1.toNat = raw.toNat-32768 := win.base
  have end_ : w.1.toNat+w.2 ≤ raw.toNat := by change w.1.toNat + 32768 ≤ _; omega
  have above : 0x419000 ≤ w.1.toNat := by omega
  have fields (f : Field) (hf : f ∈ rodataFields ++ globalFields) :=
    of_decide_eq_true (List.all_eq_true.mp staticFields f hf)
  refine ⟨win,main.heap load h init foreign mapped,sys,main.errno load h init foreign,
    ⟨by decide,Or.inl ?_⟩,⟨Nat.le_trans end_ (by omega),?_,Or.inl ?_,?_⟩,
    ⟨by decide,?_,by unfold NumDisjoint; decide,?_⟩,
    ⟨by decide,?_,by unfold NumDisjoint; decide,?_⟩,fun _ => main.coldAuxvRanges h init load w above end_,by simp,by simp⟩
  · change 0x418080 ≤ raw.toNat-32768; omega
  · simp [emptyHeap]
  · exact Nat.le_trans (by decide) above
  · intro f hf; exact Or.inl (Nat.le_trans (fields f hf).1 above)
  · simp [emptyHeap]
  · intro f hf; exact (fields f hf).2.1
  · simp [emptyHeap]
  · intro f hf; exact (fields f hf).2.2

end ProvableZdr.Llama2c.Main.Startup
