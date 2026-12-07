import ProvableZdr.Llama2c.ReadCheckpoint.CallbackScratch

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls ReadRequest Mallocng

/-- Every callback write falls in a deeper stack slot, the unwritten suffix of the current
destination, the FILE allocation, or the TLS errno slot outside the stack. -/
theorem FreadFileRoom.callbackFields {c above kind d n v m} (h : FreadFileRoom c above kind)
    (bound : (Fread.dst c).toNat+(Fread.size c).toNat≤Memory.userLimit)
    (child : Fread.DataChild c n v m d) (lt : n.toNat<(Fread.size c).toNat)
    (r : Range) (hr : r∈ReadFile.footprint d (regularBuf c)) :
    (c.rsp.toNat-176≤r.1.toNat ∧ r.1.toNat+r.2≤c.rsp.toNat-72) ∨
    ((Fread.dst c).toNat+n.toNat≤r.1.toNat ∧ r.1.toNat+r.2≤(Fread.dst c).toNat+(Fread.size c).toNat) ∨
    (Within r (Fread.fp c,allocationBytes) ∧ (r.1.toNat+r.2≤(Fread.fp c).toNat+104 ∨ (Fread.fp c).toNat+120≤r.1.toNat)) ∨
    r=(Musl.errnoSlot (prepared d (regularBuf c)) (word d.args 53),4) := by
  have low := h.window.low
  have deep (k : Nat) (lo : 80≤k) (hi : k≤176) :
      c.rsp.toNat-176≤(c.rsp-BitVec.ofNat 64 k).toNat ∧ (c.rsp-BitVec.ofNat 64 k).toNat+8≤c.rsp.toNat-72 := by
    rw [h.window.at_ (by omega)]; omega
  obtain ⟨dst,_,direct,final⟩ := callbackPositions child bound lt
  have bf : (regularBuf c).toNat=(Fread.fp c).toNat+240 := toNat_add_ofNat h.allocated.1 (by decide : 240<allocationBytes)
  have first : (word d.args 7+8).toNat=(Fread.fp c).toNat+8 := by
    rw [child.file]; exact toNat_add_ofNat h.allocated.1 (by decide : 8<allocationBytes)
  have link : ReadFile.linkSlot d=c.rsp-144 := callbackSlot child 64
  rcases List.mem_append.mp hr with prior|usr
  · rcases List.mem_append.mp prior with spilled|kernel
    · obtain ⟨i,rfl⟩ := callbackSpills child r spilled
      exact .inl (deep _ (by omega) (by have := i.isLt; omega))
    · rcases List.mem_cons.mp kernel with rfl|kernel
      · right; left; change (Fread.dst c).toNat+n.toNat≤(word d.args 6).toNat ∧ (word d.args 6).toNat+directLength d≤(Fread.dst c).toNat+(Fread.size c).toNat
        omega
      · obtain rfl := List.mem_singleton.mp kernel
        right; right; left
        refine ⟨?_,Or.inr ?_⟩
        · change (Fread.fp c).toNat≤(regularBuf c).toNat ∧ (regularBuf c).toNat+1024≤(Fread.fp c).toNat+1264; omega
        · change (Fread.fp c).toNat+120≤(regularBuf c).toNat; omega
  · rcases List.mem_append.mp usr with priorWrites|flags
    · rcases List.mem_append.mp priorWrites with fill|scratch
      · simp only [ReadFile.fillWrites,List.mem_cons,List.not_mem_nil,or_false] at fill
        rcases fill with rfl|rfl|rfl|rfl
        · rw [link]; exact .inl (deep 144 (by decide) (by decide))
        · right; right; left; refine ⟨?_,Or.inl ?_⟩
          · change (Fread.fp c).toNat≤(word d.args 7+8).toNat ∧ (word d.args 7+8).toNat+16≤(Fread.fp c).toNat+1264; omega
          · change (word d.args 7+8).toNat+16≤(Fread.fp c).toNat+104; omega
        · right; right; left; refine ⟨?_,Or.inl ?_⟩
          · change (Fread.fp c).toNat≤(word d.args 7+8).toNat ∧ (word d.args 7+8).toNat+8≤(Fread.fp c).toNat+1264; omega
          · change (word d.args 7+8).toNat+8≤(Fread.fp c).toNat+104; omega
        · right; left; change (Fread.dst c).toNat+n.toNat≤(ReadReply.lastByte d).toNat ∧ (ReadReply.lastByte d).toNat+1≤(Fread.dst c).toNat+(Fread.size c).toNat; omega
      · rcases callbackScratchPieces child scratch with ⟨k,hk,rfl⟩|err
        · have lim : 80≤k ∧ k≤176 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
          exact .inl (deep _ lim.1 lim.2)
        · exact .inr (.inr (.inr err))
    · obtain rfl := List.mem_singleton.mp flags
      right; right; left
      refine ⟨?_,Or.inl ?_⟩
      · change (Fread.fp c).toNat≤(word d.args 7).toNat ∧ (word d.args 7).toNat+4≤(Fread.fp c).toNat+1264
        rw [child.file]; omega
      · change (word d.args 7).toNat+4≤(Fread.fp c).toNat+104
        rw [child.file]; omega

theorem RegularFileRoom.callbackFields {c above kind d n v m} (h : RegularFileRoom c above kind)
    (child : Fread.DataChild c n v m d) (lt : n.toNat<(Fread.size c).toNat)
    (r : Range) (hr : r∈ReadFile.footprint d (regularBuf c)) :
    (c.rsp.toNat-176≤r.1.toNat ∧ r.1.toNat+r.2≤c.rsp.toNat-72) ∨
    ((Fread.dst c).toNat+n.toNat≤r.1.toNat ∧ r.1.toNat+r.2≤(Fread.dst c).toNat+(Fread.size c).toNat) ∨
    (Within r (Fread.fp c,allocationBytes) ∧ (r.1.toNat+r.2≤(Fread.fp c).toNat+104 ∨ (Fread.fp c).toNat+120≤r.1.toNat)) ∨
    r=(Musl.errnoSlot (prepared d (regularBuf c)) (word d.args 53),4) :=
  h.toFreadFileRoom.callbackFields h.destWrite.1 child lt r hr

theorem RegularFileRoom.callbackTail {c above kind d n v m} (h : RegularFileRoom c above kind)
    (child : Fread.DataChild c n v m d) (lt : n.toNat<(Fread.size c).toNat)
    (r : Range) (hr : r∈ReadFile.footprint d (regularBuf c)) :
    (c.rsp.toNat-176≤r.1.toNat ∧ r.1.toNat+r.2≤c.rsp.toNat-72) ∨
    ((Fread.dst c).toNat+n.toNat≤r.1.toNat ∧ r.1.toNat+r.2≤(Fread.dst c).toNat+(Fread.size c).toNat) ∨ Within r (Fread.fp c,allocationBytes) ∨
    r=(Musl.errnoSlot (prepared d (regularBuf c)) (word d.args 53),4) := by
  rcases h.callbackFields child lt r hr with below|dest|file|err
  · exact .inl below
  · exact .inr (.inl dest)
  · exact .inr (.inr (.inl file.1))
  · exact .inr (.inr (.inr err))

end ProvableZdr.Llama2c.ReadCheckpoint
