import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointTimerItem
import ProvableZdr.Llama2c.ReadCheckpoint.VersionSite

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

theorem TimerItem.word32 {c above initial inode pages body pos o rs} (it : TimerItem c above initial inode pages body pos)
    (width : Fread.size c=4) (post : Fread.Timer.regularSpec.post c o rs) (ok : word o.values 0=1) {value : BitVec 32}
    (encoding : ∀ i : Fin 4, storedByte (((Spec.Llama2c.ckptBytes body)[pos+i.val]?).getD 0).toBitVec 0=storedByte value i.val) :
    Readable o.store (Fread.dst c) 4 ∧ memLoad o.store (Fread.dst c) 32=value := by
  have live := it.returnedState post
  have win := it.room.window.of_space live.view
  have len : (Fread.size c).toNat=4 := width ▸ rfl
  have ds := it.room.destLow
  have de := it.room.destHigh
  have part := it.state.timerCompleteBytes it.room it.whole it.ready.entry it.below it.statics it.fits it.cursor.prefix.1
    it.cursor.prefix.2 post ok
  constructor
  · apply win.read.sub
    · rw [win.base]; omega
    · rw [win.base]; have := win.low; omega
  · apply memLoad_eq_of_memByte (by decide)
    intro i hi
    have bound : i<4 := hi
    have b := storedByte_memLoad o.store (Fread.dst c+BitVec.ofNat 64 i) (n:=8) 0 (by decide)
    rw [part i (len ▸ bound)] at b
    rw [show Fread.dst c+BitVec.ofNat 64 i+BitVec.ofNat 64 0=Fread.dst c+BitVec.ofNat 64 i from by bv_omega] at b
    exact b.symm.trans (encoding ⟨i,bound⟩)

theorem TimerItem.wordAfterTest {c above initial inode pages body pos o rs w off val}
    (it : TimerItem c above initial inode pages body pos) (at_ : LocalWord off c)
    (post : Fread.Timer.regularSpec.post c o rs) (ok : word o.values 0=1) (test : RegistersKeptBut [19] o.values w)
    (enc : ∀ i : Fin 4, storedByte (((Spec.Llama2c.ckptBytes body)[pos+i.val]?).getD 0).toBitVec 0=storedByte val i.val) :
    Readable o.store (word w 4+BitVec.ofNat 64 off) 4 ∧ memLoad o.store (word w 4+BitVec.ofNat 64 off) 32=val := by
  have sp : word w 4=c.rsp+8 := (congrArg (X86Proofs.Lift.Value.get 64) (test.get 4 (by decide) (by decide))).trans (returnedABI post).1.2.1
  have addr : word w 4+BitVec.ofNat 64 off=Fread.dst c := by
    rw [sp,at_.2,BitVec.add_assoc,BitVec.ofNat_add]; rfl
  rw [addr]; exact it.word32 at_.1 post ok enc


theorem TimerItem.magicAfterTest {c above initial inode pages body o rs w}
    (it : TimerItem c above initial inode pages body 0) (loc : LocalWord 20 c)
    (post : Fread.Timer.regularSpec.post c o rs) (ok : word o.values 0=1)
    (test : RegistersKeptBut [19] o.values w) :
    Readable o.store (word w 4+20) 4 ∧ memLoad o.store (word w 4+20) 32=0x616b3432 :=
  it.wordAfterTest loc post ok test (headerEncoding (pos:=0) (value:=0x616b3432) (by decide +kernel) (by decide +kernel))

theorem TimerItem.versionAfterTest {c above initial inode pages body o rs w}
    (it : TimerItem c above initial inode pages body 4) (loc : LocalWord 24 c)
    (post : Fread.Timer.regularSpec.post c o rs) (ok : word o.values 0=1)
    (test : RegistersKeptBut [19] o.values w) :
    Readable o.store (word w 4+24) 4 ∧ memLoad o.store (word w 4+24) 32=2 :=
  it.wordAfterTest loc post ok test (headerEncoding (pos:=4) (value:=2) (by decide +kernel) (by decide +kernel))

theorem TimerItem.groupAfterTest {c above initial inode pages body o rs w}
    (it : TimerItem c above initial inode pages body 37) (loc : LocalWord 28 c)
    (post : Fread.Timer.regularSpec.post c o rs) (ok : word o.values 0=1)
    (test : RegistersKeptBut [19] o.values w) :
    Readable o.store (word w 4+28) 4 ∧ memLoad o.store (word w 4+28) 32=64 :=
  it.wordAfterTest loc post ok test (headerEncoding (pos:=37) (value:=64) (by decide +kernel) (by decide +kernel))
end ProvableZdr.Llama2c.ReadCheckpoint
