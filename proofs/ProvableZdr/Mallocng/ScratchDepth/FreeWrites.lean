import ProvableZdr.Mallocng.Free.SlowFrame

namespace ProvableZdr.Mallocng.Free

open X86 X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range)

/-- From free's entry to the bottom of the nonrecursive release and munmap
windows: 48 bytes to CALL and at most 64 below its callee's entry. -/
def mappedFreeScratch : Nat := 112

theorem mapped_stack_inside {c : HeapCall} {offset n : Nat}
    (room : mappedFreeScratch ≤ c.call.rsp.toNat) (cap : offset ≤ mappedFreeScratch) (width : n ≤ offset) :
    Within (c.call.rsp - BitVec.ofNat 64 offset,n) (scratchBase c mappedFreeScratch,mappedFreeScratch) := by
  have a := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans cap room)
  have b := ProvableZdr.Llama2c.rsp_sub_toNat room
  simp only [Within,scratchBase,a,b]
  omega

theorem mapped_save_inside {c : HeapCall} {v m w} (pre : HeapPre c v m freeScratch none)
    (mem : w ∈ saveWrites c.call.rsp) : Within w (scratchBase c mappedFreeScratch,mappedFreeScratch) := by
  have room : mappedFreeScratch ≤ c.call.rsp.toNat := Nat.le_trans (by decide : mappedFreeScratch ≤ freeScratch) pre.stack.1
  simp only [saveWrites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;>
    exact mapped_stack_inside room (by decide) (by decide)

theorem mapped_deep_write {c : HeapCall} {v m g w} (pre : HeapPre c v m freeScratch none)
    (mapped : g.maplen ≠ 0) (h : DeepWrite c g w) : LocalWrite c mappedFreeScratch w := by
  apply h.imp _ id
  intro sub
  apply sub.trans
  have room : mappedFreeScratch ≤ c.call.rsp.toNat := Nat.le_trans (by decide : mappedFreeScratch ≤ freeScratch) pre.stack.1
  have len : childDepth g = 64 := by simp [childDepth,ntfScratch,mapped]
  have base : childSP c.call - BitVec.ofNat 64 64 = c.call.rsp - BitVec.ofNat 64 112 := by
    unfold childSP; bv_omega
  simp only [childStack,len,base]
  exact mapped_stack_inside room (by decide) (by decide)

end ProvableZdr.Mallocng.Free
