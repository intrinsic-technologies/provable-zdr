import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointItem
import ProvableZdr.Llama2c.ReadCheckpoint.RegularWrites
import ProvableZdr.Llama2c.Musl.Stdio.FreadModeInv

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

theorem HeaderRoom.modeParts {c above} (h : HeaderRoom c above) :
    ∀ x∈Fread.modePhysical c, CheckpointWrite (Fread.fp c) c.rsp above x := by
  have stack (k : Nat) (hk : k≤2208) (hi : 8≤k+above) :
      CheckpointWrite (Fread.fp c) c.rsp above (c.rsp-BitVec.ofNat 64 k,8) :=
    .inl (HeapHere.within h.window ⟨k,hk,hi,rfl⟩)
  have file (off len : Nat) (end_ : off+len≤1264) (small : off<1264) (side : off+len≤104 ∨ 120≤off) :
      CheckpointWrite (Fread.fp c) c.rsp above (Fread.fp c+BitVec.ofNat 64 off,len) := by
    right; left
    have at_ := toNat_add_ofNat h.allocated.1 (i:=off) small
    change ((Fread.fp c).toNat≤(Fread.fp c+BitVec.ofNat 64 off).toNat ∧
      (Fread.fp c+BitVec.ofNat 64 off).toNat+len≤(Fread.fp c).toNat+1264) ∧ _
    dsimp only [Prod.fst,Prod.snd]; rw [at_]; omega
  intro x hx
  simp only [Fread.modePhysical,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stack 80 (by decide) (by omega)
  · rw [show Fread.childSlot c-8=c.rsp-88 by unfold Fread.childSlot; bv_omega]
    exact stack 88 (by decide) (by omega)
  · exact file 136 4 (by decide) (by decide) (by decide)
  · exact file 56 8 (by decide) (by decide) (by decide)
  · exact file 32 16 (by decide) (by decide) (by decide)
  · exact file 8 16 (by decide) (by decide) (by decide)

end ProvableZdr.Llama2c.ReadCheckpoint
