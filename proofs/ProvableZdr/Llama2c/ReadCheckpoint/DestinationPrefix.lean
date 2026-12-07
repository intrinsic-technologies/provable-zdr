import ProvableZdr.Llama2c.ReadCheckpoint.CallbackTail

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls ReadRequest Mallocng

/-- The two toread stack slots and the four changed FILE fields are
    physically disjoint from the bytes already delivered. -/
theorem RegularFileRoom.modePrefix {c above kind m n} (h : RegularFileRoom c above kind)
    (view : Memory.space m=Memory.space c.mem) (bound : n≤(Fread.size c).toNat)
    (r : Range) (member : r∈Fread.modePhysical c) : Apart m (Fread.dst c) n r.1 r.2 := by
  have win := h.window.of_space view
  have ⟨stack,file⟩ := h.destGaps
  have dlo := h.destWrite.1
  have flo := h.allocated.1
  change (Fread.fp c).toNat+1264≤Memory.userLimit at flo
  have field (off len : Nat) (ho : off<1264) (hl : off+len≤1264) :
      Apart m (Fread.dst c) n (Fread.fp c+BitVec.ofNat 64 off) len := by
    have at_ := toNat_add_ofNat h.allocated.1 ho
    apply win.injective.apart (by omega) (by rw [at_]; omega)
    change (Fread.dst c).toNat+n≤_ ∨ _≤(Fread.dst c).toNat
    rw [at_]; omega
  have push (k : Nat) (lo : 8≤k) (hi : k≤2208) :
      Apart m (Fread.dst c) n (c.rsp-BitVec.ofNat 64 k) 8 := by
    have addr := win.at_ hi
    have top := win.high
    apply win.injective.apart (by omega) (by rw [addr]; omega)
    change (Fread.dst c).toNat+n≤_ ∨ _≤(Fread.dst c).toNat
    rw [addr]; omega
  simp only [Fread.modePhysical,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact push 80 (by decide) (by decide)
  · have link : Fread.childSlot c-8=c.rsp-88 := by unfold Fread.childSlot; rw [BitVec.sub_sub]; rfl
    change Apart m _ _ (Fread.childSlot c-8) 8; rw [link]; exact push 88 (by decide) (by decide)
  · exact field 136 4 (by decide) (by decide)
  · exact field 56 8 (by decide) (by decide)
  · exact field 32 16 (by decide) (by decide)
  · exact field 8 16 (by decide) (by decide)

/-- The direct iovec begins after the supplied prefix, and the extra copied
    byte goes at the final destination address. The remaining writes touch
    only callback stack, the stream or errno. -/
theorem RegularFileRoom.callbackPrefix {c above kind d n v m} (h : RegularFileRoom c above kind)
    (child : Fread.DataChild c n v m d) (view : Memory.space d.mem=Memory.space c.mem)
    (lt : n.toNat<(Fread.size c).toNat) (tls : Tls d.mem (word d.args 53) c.rsp 2208 above)
    (errno : NumDisjoint (Fread.dst c,(Fread.size c).toNat) (Musl.errnoSlot d.mem (word d.args 53),4))
    (r : Range) (hr : r∈ReadFile.footprint d (regularBuf c)) : Apart d.mem (Fread.dst c) n.toNat r.1 r.2 := by
  have win := h.window.of_space view
  have ⟨stack,file⟩ := h.destGaps
  have low := h.destWrite.1
  have high := win.high
  have flo := h.allocated.1
  change (Fread.fp c).toNat+1264≤Memory.userLimit at flo
  rcases h.callbackTail child lt r hr with below|dest|inside|rfl
  · apply win.injective.apart (by omega) (by omega)
    change (Fread.dst c).toNat+n.toNat≤r.1.toNat ∨ r.1.toNat+r.2≤(Fread.dst c).toNat; omega
  · exact win.injective.apart (by omega) (by omega) (.inl dest.1)
  · change (Fread.fp c).toNat≤r.1.toNat ∧ r.1.toNat+r.2≤(Fread.fp c).toNat+1264 at inside
    apply win.injective.apart (by omega) (by omega)
    change (Fread.dst c).toNat+n.toNat≤r.1.toNat ∨ r.1.toNat+r.2≤(Fread.dst c).toNat; omega
  · dsimp only [Prod.fst,Prod.snd]
    rw [(callbackPreparedTls child win tls).2]
    exact win.injective.apart (by omega) tls.errnoWrite.1
      (NumDisjoint.within (show Within (Fread.dst c,n.toNat) (Fread.dst c,(Fread.size c).toNat) from
        ⟨Nat.le_refl _,Nat.add_le_add_left (Nat.le_of_lt lt) _⟩) ⟨Nat.le_refl _,Nat.le_refl _⟩ errno)

end ProvableZdr.Llama2c.ReadCheckpoint
