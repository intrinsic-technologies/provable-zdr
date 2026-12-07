import ProvableZdr.Llama2c.Musl.Stdio.RefillInv

namespace ProvableZdr.Llama2c.Musl.Stdio.FileHeap
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- A word can lie inside a larger kept range, including the adjacent
stderr, stdin and stdout pointer cells in the default static keep list. -/
def Covered (keep : List Range) (p : Ptr) (n : Nat) : Prop :=
  ∃ base size off, (base,size)∈keep ∧ p=base+BitVec.ofNat 64 off ∧ off+n≤size

theorem staticWordsCovered {p bits} (member : (p,bits)∈Refill.globalWords) : Covered staticRanges p (bits/8) := by
  simp only [Refill.globalWords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
  rcases member with h|h|h|h|h|h|h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := h
  all_goals first
    | exact ⟨0x416fc0,24,0,by decide,rfl,by decide⟩
    | exact ⟨0x416fc0,24,8,by decide,rfl,by decide⟩
    | exact ⟨0x416fc0,24,16,by decide,rfl,by decide⟩
    | exact ⟨0x417108,8,0,by decide,rfl,by decide⟩
    | exact ⟨0x417208,8,0,by decide,rfl,by decide⟩
    | exact ⟨0x417008,8,0,by decide,rfl,by decide⟩
    | exact ⟨0x417361,1,0,by decide,rfl,by decide⟩
    | exact ⟨0x417363,1,0,by decide,rfl,by decide⟩
    | exact ⟨0x4177b8,4,0,by decide,rfl,by decide⟩
    | exact ⟨0x4177c0,8,0,by decide,rfl,by decide⟩

end ProvableZdr.Llama2c.Musl.Stdio.FileHeap
