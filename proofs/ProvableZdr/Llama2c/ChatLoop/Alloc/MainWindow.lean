import ProvableZdr.Llama2c.ChatLoop.Alloc.Stack
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapPre

namespace ProvableZdr.Llama2c.ChatLoop.Alloc
open X86 X86Proofs LinuxUser LinuxUserProofs Llama2c.Calls

theorem insideMainWindow {top : BitVec 64} {c : Call} (sp : c.rsp=top-976)
    {r : Range} (mem : r ∈ Alloc.writes c) : InWindow top 32712 56 r := by
  obtain ⟨slot,member,rfl⟩ := List.mem_map.mp mem
  have checked : (Alloc.saves c ++ Alloc.fields c).all (fun s => decide (s.off+s.bits/8 ≤ 3408)) = true := by simp [Alloc.saves,Alloc.fields]
  have fit := of_decide_eq_true (List.all_eq_true.mp checked _ member)
  refine ⟨4384-slot.off,by omega,by change slot.bits/8 ≤ 4384-slot.off+56; omega,?_⟩
  change Alloc.bottom c + BitVec.ofNat 64 slot.off = _
  rw [←BitVec.ofNat_sub_ofNat_of_le 4384 slot.off (by omega) (by omega)]
  unfold Alloc.bottom; rw [sp]; bv_omega

end ProvableZdr.Llama2c.ChatLoop.Alloc
