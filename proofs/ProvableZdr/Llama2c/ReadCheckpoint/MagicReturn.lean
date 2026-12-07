import ProvableZdr.Llama2c.ReadCheckpoint.HeaderBytes

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng ReadRequest

/-- The block-3 return carries the magic word needed at block 4. -/
def MagicReadResult (before : State) : State := fun v m rs => FirstReadResult before v m rs ∧
  (word v 0=1 → Readable m (word v 4+20) 4 ∧ memLoad m (word v 4+20) 32=0x616b3432)

theorem MagicReadResult.afterTest {before v m rs w} (out : MagicReadResult before v m rs)
    (ok : word v 0=1) (test : RegistersKeptBut [19] v w) :
    Readable m (word w 4+20) 4 ∧ memLoad m (word w 4+20) 32=0x616b3432 := by
  rw [show word w 4=word v 4 from congrArg (X86Proofs.Lift.Value.get 64) (test.get 4 (by decide) (by decide))]
  exact out.2 ok

theorem FirstHeader.magicCall {S : Callees} (plan : Plan S) {before : State} {w args m rs above}
    (move : Fread1Args w args) (hdr : FirstHeader (firstCall w args m) above)
    {initial inode pages body}
    (start : RefillState (firstCall w args m) above initial inode pages body (firstCall w args m).mem)
    (whole : Writable code (firstCall w args m).mem (Fread.fp (firstCall w args m)) allocationBytes)
    (below : dataBase+dataLen≤(firstCall w args m).rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp (firstCall w args m),allocationBytes))
    (offset : AtOffset (firstCall w args m).mem inode 0)
    (call : Calls plan Fread.regularSpec args (firstCall w args m).mem 0x401faf (FirstReadResult before) rs) :
    Calls plan Fread.regularSpec args (firstCall w args m).mem 0x401faf (MagicReadResult before) rs := by
  let d := firstCall w args m
  obtain ⟨ctx,site⟩ := call
  have same : ctx=d := by
    obtain ⟨vr,mr⟩ := site.pre.1
    cases ctx with
    | mk vals store =>
      change args=vals at vr
      change (firstCall w args m).mem=store at mr
      rw [←vr,←mr]
  subst ctx
  refine ⟨d,site.size,site.pre,?_,site.exit,site.fault,site.faultMap⟩
  intro o suffix post
  obtain ⟨pc,history⟩ := site.post o suffix post
  refine ⟨pc,history,?_⟩
  intro one
  have addr : word o.values 4+20=Fread.dst d := by
    rw [post.1.2.1]; change word args 4+8+20=word args 7
    rw [move.1,move.2.2.2.2.2.1]; bv_omega
  rw [addr]
  refine ⟨?_,hdr.magic start whole below statics offset post one⟩
  have success : Fread.History d (Fread.size d) o.store suffix := by
    cases post.2.1 with
    | full past _ => exact past
    | sticky _ _ _ zero => exact ((by decide : (1 : Ptr)≠0) (one.symm.trans zero)).elim
    | stopped _ _ _ _ _ zero => exact ((by decide : (1 : Ptr)≠0) (one.symm.trans zero)).elim
  have state := (start.history hdr.room whole site.pre.2.entry below statics success).2
  have win := hdr.room.window.of_space state.view
  have dl := hdr.room.destLow
  have dh := hdr.room.destHigh
  have hi : (Fread.size d).toNat=4 := hdr.size ▸ rfl
  dsimp only [d] at hi ⊢
  apply win.read.sub
  · rw [win.base]; omega
  · rw [win.base]; have := win.low; omega

end ProvableZdr.Llama2c.ReadCheckpoint
