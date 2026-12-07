import ProvableZdr.Llama2c.ReadCheckpoint.BufferCursor

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng ReadRequest

/-- The prefix is the first part of the item. If it is short, copying it empties the FILE. -/
theorem BufferCursor.prefix {c inode bytes pos} (at_ : BufferCursor c.mem (Fread.fp c) inode bytes pos) :
    InodeSlice bytes pos (Fread.prefixBytes c) ∧
    ((Fread.takeCount c).toNat<(Fread.size c).toNat → AtOffset c.mem inode (pos+(Fread.takeCount c).toNat)) := by
  have take := Fread.clipped_length (Fread.last c-Fread.first c) (Fread.size c)
  change (Fread.takeCount c).toNat=_ at take
  have old : AtOffset c.mem inode (pos+(Fread.last c-Fread.first c).toNat) := at_.offset
  constructor
  · intro i hi
    simp only [Fread.prefixBytes,List.length_ofFn] at hi
    simpa only [Fread.prefixBytes,List.getElem_ofFn] using
      congrArg UInt8.toBitVec (at_.contents i (show i<(Fread.last c-Fread.first c).toNat from by omega))
  · intro short
    rwa [show (Fread.takeCount c).toNat=(Fread.last c-Fread.first c).toNat from by omega]

theorem HeaderRoom.unreadBounds {c above i} (h : HeaderRoom c above) (hi : i<(Fread.last c-Fread.first c).toNat) :
    (Fread.fp c).toNat+240≤(Fread.first c+BitVec.ofNat 64 i).toNat ∧
    (Fread.first c+BitVec.ofNat 64 i).toNat<(Fread.fp c).toNat+1264 := by
  rcases h.rep.readBounds with ⟨zero,last⟩|⟨base,order,limit⟩
  · change Fread.first c=0 at zero; change Fread.last c=0 at last
    rw [zero,last,BitVec.sub_self] at hi; exact (Nat.not_lt_zero _ hi).elim
  · change (checkpointBuf c).toNat≤(Fread.first c).toNat at base
    change (Fread.first c).toNat≤(Fread.last c).toNat at order
    change (Fread.last c).toNat≤(checkpointBuf c).toNat+1024 at limit
    have b : (checkpointBuf c).toNat=(Fread.fp c).toNat+240 := toNat_add_ofNat h.allocated.1 (by decide : 240<allocationBytes)
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr order)] at hi
    have low := h.allocated.1
    change (Fread.fp c).toNat+1264≤Memory.userLimit at low
    rw [toNat_add_ofNat (n:=(Fread.last c).toNat-(Fread.first c).toNat) (by omega) hi]; omega

private theorem bufferPreserved {c above i m} (h : HeaderRoom c above) (copied : Fread.Buffered c m)
    (hi : i<(Fread.last c-Fread.first c).toNat) :
    memByte m (Fread.first c+BitVec.ofNat 64 i)=memByte c.mem (Fread.first c+BitVec.ofNat 64 i) := by
  obtain ⟨left,right⟩ := h.unreadBounds hi
  let p := Fread.first c+BitVec.ofNat 64 i
  change (Fread.fp c).toNat+240≤p.toNat at left
  change p.toNat<(Fread.fp c).toNat+1264 at right
  have low := h.allocated.1
  change (Fread.fp c).toNat+1264≤Memory.userLimit at low
  apply copied.frame.bytes _ (show p.toNat<Memory.userLimit from by omega)
  intro r hr; obtain ⟨a,member,rfl⟩ := List.mem_map.mp hr
  apply h.window.injective.apart (show p.toNat+1≤Memory.userLimit from by omega) (h.reads a).1
  rcases h.bufferRegions member with stack|⟨change_,_⟩
  · exact NumDisjoint.within (show Within (p,1) (Fread.fp c,allocationBytes) from ⟨show (Fread.fp c).toNat≤p.toNat from by omega,show p.toNat+1≤(Fread.fp c).toNat+1264 from by omega⟩) stack h.offStack
  · rcases change_ with rfl|rfl
    · have eq := toNat_add_ofNat h.allocated.1 (by decide : 8<allocationBytes)
      right; change (Fread.fp c+8).toNat+8≤p.toNat; change (Fread.fp c+8).toNat=_ at eq; omega
    · have eq := toNat_add_ofNat h.allocated.1 (by decide : 136<allocationBytes)
      right; change (Fread.fp c+136).toNat+4≤p.toNat; change (Fread.fp c+136).toNat=_ at eq; omega

theorem BufferCursor.buffered {c above m inode bytes pos} (at_ : BufferCursor c.mem (Fread.fp c) inode bytes pos)
    (h : HeaderRoom c above) (copied : Fread.Buffered c m) :
    BufferCursor m (Fread.fp c) inode bytes (pos+(Fread.takeCount c).toNat) := by
  have take := Fread.clipped_length (Fread.last c-Fread.first c) (Fread.size c)
  change (Fread.takeCount c).toNat=_ at take
  have upper : (Fread.takeCount c).toNat≤(Fread.last c-Fread.first c).toNat := by omega
  have span : (field m (Fread.fp c) 16 64-field m (Fread.fp c) 8 64).toNat=
      (Fread.last c-Fread.first c).toNat-(Fread.takeCount c).toNat := by
    rw [copied.end_,copied.pos,show Fread.last c-(Fread.first c+Fread.takeCount c)=(Fread.last c-Fread.first c)-Fread.takeCount c from by bv_omega,
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr upper)]
  have sum : pos+(Fread.takeCount c).toNat+(field m (Fread.fp c) 16 64-field m (Fread.fp c) 8 64).toNat=pos+(Fread.last c-Fread.first c).toNat := by omega
  refine ⟨sum ▸ at_.valid,sum ▸ at_.offset.kept copied.frame,?_⟩
  intro i hi
  rw [span] at hi
  have index : (Fread.takeCount c).toNat+i<(Fread.last c-Fread.first c).toNat := by omega
  rw [copied.pos,BitVec.add_assoc,show Fread.takeCount c+BitVec.ofNat 64 i=BitVec.ofNat 64 ((Fread.takeCount c).toNat+i) from by simp [BitVec.ofNat_add]]
  rw [bufferPreserved h copied index,at_.contents _ index,Nat.add_assoc]

/-- Advance the stream at a successful item boundary, also when the entire item was already buffered. -/
theorem RefillState.completedCursor {c above initial inode pages body m log pos n}
    (start : RefillState c above initial inode pages body c.mem) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (fits : pos+(Fread.size c).toNat≤(Spec.Llama2c.ckptBytes body).length)
    (cursor : BufferCursor c.mem (Fread.fp c) inode (Spec.Llama2c.ckptBytes body) pos)
    (history : Fread.History c n m log) (finish : n=Fread.size c) :
    BufferCursor m (Fread.fp c) inode (Spec.Llama2c.ckptBytes body) (pos+(Fread.size c).toNat) := by
  cases history with
  | start copied => exact finish ▸ cursor.buffered h copied
  | @next n m prior a o log earlier step positive =>
    obtain ⟨bound,live⟩ := start.history h whole en below statics earlier
    obtain ⟨_,_,_,_,child⟩ := step.oriented
    have lt : n.toNat<(Fread.size c).toNat := by
      apply Nat.lt_of_le_of_ne bound
      intro eq; apply step.ready.input.positive
      rw [child.count,BitVec.eq_of_toNat_eq eq,BitVec.sub_self]; rfl
    obtain ⟨bs,actual,_⟩ := earlier.contents (start.destRoom h whole en below statics)
    have off := (start.delivered h whole en below statics fits cursor.prefix.1 cursor.prefix.2 actual).2.2.2 lt
    apply BufferCursor.fromFill live h step lt off
    rw [child.count,←finish]; bv_omega

end ProvableZdr.Llama2c.ReadCheckpoint
