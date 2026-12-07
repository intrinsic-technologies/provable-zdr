import ProvableZdr.Llama2c.ReadCheckpoint.RefillHistory
import ProvableZdr.Llama2c.Musl.Stdio.FreadContentPost

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng ReadRequest

theorem HeaderRoom.destBeforeMode {c above} (h : HeaderRoom c above) {n : Nat} (bound : n≤(Fread.size c).toNat)
    {m} (view : Memory.space m=Memory.space c.mem) {r} (hr : r∈Fread.modePhysical c) :
    Apart m (Fread.dst c) n r.1 r.2 := by
  have win := h.window.of_space view
  have dl := h.destLow
  have lim := h.destWrite.1
  have floor := win.low
  have stack (k : Nat) (fits : 8≤k ∧ k≤2208) : Apart m (Fread.dst c) n (c.rsp-BitVec.ofNat 64 k) 8 := by
    apply win.injective.apart (by omega) (win.readAt fits.2 (by omega)).1
    right; change (c.rsp-BitVec.ofNat 64 k).toNat+8≤(Fread.dst c).toNat; rw [win.at_ fits.2]; omega
  have within : Within (Fread.dst c,n) (windowRange c.rsp 2208 above) := by
    change (c.rsp-BitVec.ofNat 64 2208).toNat≤(Fread.dst c).toNat ∧ (Fread.dst c).toNat+n≤(c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above)
    rw [win.base]; have := h.destHigh; omega
  have field (off len : Nat) (fits : off+len≤1264 ∧ off<1264) : Apart m (Fread.dst c) n (Fread.fp c+BitVec.ofNat 64 off) len := by
    have addr := toNat_add_ofNat h.allocated.1 fits.2
    have sub : Within (Fread.fp c+BitVec.ofNat 64 off,len) (Fread.fp c,allocationBytes) := by
      unfold Within; dsimp only; rw [addr]; change _ ∧ _≤(Fread.fp c).toNat+1264; omega
    apply win.injective.apart (by omega) _ (NumDisjoint.within within sub h.offStack.symm)
    have := h.allocated.1; change (Fread.fp c).toNat+1264≤Memory.userLimit at this; rw [addr]; omega
  have link : Fread.childSlot c-8=c.rsp-88 := by unfold Fread.childSlot; bv_omega
  simp only [Fread.modePhysical,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact stack 80 (by decide)
  · exact link ▸ stack 88 (by decide)
  · exact field 136 4 (by decide)
  · exact field 56 8 (by decide)
  · exact field 32 16 (by decide)
  · exact field 8 16 (by decide)

/-- The prefix already copied to the header stays intact through mode
changes and every admissible callback, including a failing syscall. -/
theorem RefillState.destRoom {c above initial inode pages body}
    (start : RefillState c above initial inode pages body c.mem) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes)) : Fread.DestRoom c := by
  refine ⟨h.destWrite.1,?_,?_⟩
  · intro n m log past r hr
    obtain ⟨bound,here⟩ := start.history h whole en below statics past
    exact h.destBeforeMode bound here.view hr
  intro n m log past o mode v loop a child ready r hr
  obtain ⟨bound,here⟩ := start.history h whole en below statics past
  have lt : n.toNat<(Fread.size c).toNat := by
    apply Nat.lt_of_le_of_ne bound; intro eq
    have same := BitVec.eq_of_toNat_eq eq
    apply ready.input.positive
    rw [child.count,same,BitVec.sub_self]; rfl
  have live := here.oriented h mode child
  have win := h.window.of_space live.view
  have buf : a.buf=checkpointBuf c := by
    have e := ready.input.buffer
    rw [child.file,live.file.buf] at e; exact e.symm
  have err := (callbackPreparedTls (buf:=checkpointBuf c) child win ((callbackFS loop child) ▸ live.tls)).1.errnoOut
  have dl := h.destLow
  have dh := h.destHigh
  have upper := win.high
  have floor := win.low
  have byteLim := h.destWrite.1
  have fileLim : (Fread.fp c).toNat+1264≤Memory.userLimit := h.allocated.1
  have gap := h.offStack
  change (Fread.fp c).toNat+1264≤(c.rsp-BitVec.ofNat 64 2208).toNat ∨
    (c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above)≤(Fread.fp c).toNat at gap
  rw [win.base] at gap
  apply win.injective.apart (by omega)
  all_goals rcases callbackFootprintFrom h child lt r (buf ▸ hr) with stack|dest|file|rfl
  all_goals first | change (Fread.dst c).toNat+n.toNat≤_ ∨ _≤(Fread.dst c).toNat | skip
  all_goals first | change (Fread.fp c).toNat≤r.1.toNat ∧ r.1.toNat+r.2≤(Fread.fp c).toNat+1264 at file | skip
  all_goals first | omega | (have := err.1; have := err.2; dsimp only [Prod.fst,Prod.snd]; omega)

end ProvableZdr.Llama2c.ReadCheckpoint
