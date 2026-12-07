import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSiteStages
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointItemBytes
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointShortConsumed

namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites

open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete Mallocng Musl.Stdio Img Llama2c.Calls Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.ReadCheckpoint.CheckpointSiteStages

theorem classifierByte {c above initial inode pages body o rs}
    (it : TimerItem c above initial inode pages body 36)
    (size : Fread.size c = 1) (dst : Fread.dst c = c.rsp + 27)
    (post : Fread.Timer.regularSpec.post c o rs) (one : word o.values 0 = 1) :
    memLoad o.store (c.rsp + 27) 8 = 0 := by
  have got := it.state.timerCompleteBytes it.room it.whole it.ready.entry it.below it.statics
    it.fits it.cursor.prefix.1 it.cursor.prefix.2 post one 0 (by rw [size]; decide)
  have enc : ((Spec.Llama2c.ckptBytes body)[36]?).getD 0 = 0 := by
    rw [Spec.Llama2c.ckptBytes, List.getElem?_append_left (by decide +kernel)]
    decide +kernel
  simpa only [dst, Nat.add_zero, BitVec.add_zero, enc, show (0 : UInt8).toBitVec = (0 : BitVec 8) by decide] using got

theorem groupWord {c above initial inode pages body o rs}
    (it : TimerItem c above initial inode pages body 37) (loc : LocalWord 28 c)
    (post : Fread.Timer.regularSpec.post c o rs) (one : word o.values 0 = 1) :
    memLoad o.store (c.rsp + 36) 32 = 64 := by
  rw [←show Fread.dst c = c.rsp + 36 from loc.2]
  exact (it.word32 loc.1 post one
    (headerEncoding (pos := 37) (value := 64) (by decide +kernel) (by decide +kernel))).2

theorem shortPin {l : Launch} {ds0 H0 ds c above pages pos o rs w x}
    (item : TimerItem c above l.initial l.ports.model pages l.body pos)
    (post : Fread.Timer.regularSpec.post c o rs) (short : word o.values 0 ≠ 1)
    (regs : ReaderCallEntry l ds0 c.args)
    (keep : RegistersKeptBut [19] o.values w) {H}
    (atBlock : AtThread l ds0 H0 (.fileOpen (Fread.fp c) H) ds x
      (Llama2c.ReadCheckpoint.block 24 (Fn.read_checkpoint.b24 place_read_checkpoint) w o.store [])) :
    diagnostic 24 l ds := by
  obtain ⟨abi,df⟩ := TimerItem.returnedABI post
  refine ⟨ds0,H0,_,w,o.store,_,x,.short (item.shortConsumed post short),atBlock,?_,?_,?_⟩
  · have h := congrArg (Value.get 64) (keep.get 4 (by decide) (by decide))
    change word w 4 = word o.values 4 at h
    rw [h,abi.2.1,show c.rsp = readerSp l ds0 - 96 from regs.rsp]
    bv_omega
  · exact (congrArg (Value.get 64) (keep.get 53 (by decide) (by decide))).trans
      ((congrArg Prod.fst abi.2.2.2.2.2.2.2.2).trans regs.fs)
  · exact (congrArg (Value.get 1) (keep.get 22 (by decide) (by decide))).trans df

end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
