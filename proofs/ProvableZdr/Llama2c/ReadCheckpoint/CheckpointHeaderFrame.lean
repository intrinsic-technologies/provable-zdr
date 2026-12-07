import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Fread
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointTimerItem

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Calls Mallocng

/-- The FILE, destination, errno and stack bounds come from this header
    item, including when the callback reports a fault or a short read. -/
theorem TimerItem.frameAtReturn {c above initial id pages body pos o rs}
    (it : TimerItem c above initial id pages body pos) (post : Fread.Timer.regularSpec.post c o rs) :
    Basic.Frame.Survives c.mem o.store (Basic.Frame.freadWrites c) := by
  let w := it.room.window
  have tls := it.state.tls
  apply Basic.Frame.timerFreadSurvives it.ready post (Nat.le_trans (by decide : 256≤2208) w.low)
    it.room.allocated.1 it.room.destWrite.1
  intro r hr
  simp only [Basic.Frame.freadWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact w.outApart tls.fsOut ⟨256,by decide,Nat.le_add_right ..,rfl⟩
  · exact w.injective.apart tls.fsRead.1 it.room.allocated.1 it.state.tpFile
  · apply w.injective.apart tls.fsRead.1 it.room.destWrite.1
    have lo := it.room.destLow
    have hi := it.room.destHigh
    have depth := w.low
    rcases tls.fsOut.2 with low|high
    · left; change (word c.args 53).toNat+8≤(Fread.dst c).toNat; omega
    · exact .inr (Nat.le_trans hi high)
  · exact w.injective.apart tls.fsRead.1 tls.errnoWrite.1 it.state.tpErrno

/-- Every load in the static data interval survives a whole header fread,
    with the TLS-derived errno slot separated from the static data. -/
theorem TimerItem.staticLoad {c above initial id pages body pos o rs} (it : TimerItem c above initial id pages body pos)
    (post : Fread.Timer.regularSpec.post c o rs) {p : Ptr} {bits : Nat}
    (rd : Readable c.mem p (bits/8))
    (inside : Within (p,bits/8) (BitVec.ofNat 64 dataBase,dataLen))
    (errno : dataBase+dataLen ≤ (Musl.errnoSlotOf c.args c.mem).toNat) :
    memLoad o.store p bits=memLoad c.mem p bits := by
  apply (it.frameAtReturn post).load (Basic.Frame.Mapped.of_readable rd)
  intro r hr
  simp only [Basic.Frame.freadWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  have hi : p.toNat+bits/8 ≤ dataBase+dataLen := inside.2
  have win := it.room.window
  rcases hr with rfl|rfl|rfl|rfl
  · apply win.injective.apart rd.1 (win.readAt (k:=256) (n:=256) (by decide) (Nat.le_add_right ..)).1
    left; change p.toNat+bits/8 ≤ (c.rsp-BitVec.ofNat 64 256).toNat
    rw [win.at_ (by decide)]; have := it.below; omega
  · exact win.injective.apart rd.1 it.room.allocated.1
      (NumDisjoint.within inside ⟨Nat.le_refl _,Nat.le_refl _⟩ it.statics)
  · apply win.injective.apart rd.1 it.room.destWrite.1
    left; change p.toNat+bits/8 ≤ (Fread.dst c).toNat
    have := it.below; have := it.room.destLow; omega
  · exact win.injective.apart rd.1 it.state.tls.errnoWrite.1 (.inl (Nat.le_trans hi errno))

end ProvableZdr.Llama2c.ReadCheckpoint
