import ProvableZdr.Llama2c.ReadCheckpoint.HeaderSequence
import ProvableZdr.Llama2c.ReadCheckpoint.SeekEntry

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- The real fseek callback, its fixed inode/size, its reply suffix, and
the preceding reader state at block 14. -/
def SoughtStream (s : HeaderSequence) : State := fun v m rs =>
  ∃ v₀ m₀ prior w args suffix, ∃ desc : Seek.Description (Fseek.Public.prepared (seekCall w args m₀)),
    s.groupSize v₀ m₀ prior ∧ word v₀ 0=1 ∧ RegistersKeptBut [19] v₀ w ∧ FseekArgs w args ∧
    Fseek.Public.Ready ⟨seekCall w args m₀,_,desc⟩ ∧ desc.file.file=s.inode ∧ desc.size=(Spec.Llama2c.ckptBytes s.body).length ∧
    rs=prior++suffix ∧ Fseek.Public.spec.post ⟨seekCall w args m₀,_,desc⟩ ⟨v,some ⟨64,0x40206f⟩,m⟩ suffix

/-- The successful group-size read leaves DF clear through the test,
the call frame and the returning SEEK_END. -/
theorem SoughtStream.df {s v m rs} (state : SoughtStream s v m rs) : v[22].get 1=0 := by
  obtain ⟨_,_,_,w,args,_,_,prev,_,test,move,_,_,_,_,post⟩ := state
  obtain ⟨c,_,_,_,_,_,fread⟩ := prev
  rw [post.2,move.2.2.2.2.get 22 (by decide) (by decide),test.get 22 (by decide) (by decide)]
  exact fread.2.2

/-- Block 14 reads group size 64, stores it to GS and passes the same FILE
to fseek with zero offset and SEEK_END. -/
theorem groupToSeek {S : Callees} (plan : Plan S) {s : HeaderSequence} {v m rs}
    (out : s.groupSize v m rs) (ok : word v 0=1) {w} (test : RegistersKeptBut [19] v w)
    (global : ∀ first k prior, s.opened first k prior → word first 0≠0 → Writable code k 0x417324 4) :
    Readable m (word w 4+28) 4 ∧ Writable code m 0x417324 4 ∧ Writable code m (slot w) 8 ∧
    ∀ args, FseekArgs w args → Calls plan Fseek.Public.spec args (seekCall w args m).mem 0x40206f (SoughtStream s) rs := by
  have value := groupAfterTest out ok test
  obtain ⟨first,k,earlier,open_,nz,same⟩ := s.groupMap out ok
  let old := out
  obtain ⟨c,prior,suffix,_,it,_,post⟩ := out
  have regs : HeaderRegs v w := HeaderRegs.tests test (changed:=[]) (fun _ _ => rfl) (by decide)
  refine ⟨value.1,Musl.Stdio.Exit.writableOfSpace same (global first k earlier open_ nz),(it.returnSlot post ok regs).2,?_⟩
  intro args move
  let d := seekCall w args m
  obtain ⟨desc,ready,ino,len,ret⟩ := it.seekReady post ok regs move
  refine ⟨⟨d,_,desc⟩,Nat.zero_le _,⟨⟨rfl,rfl⟩,ready⟩,?_,fun _ _ _ f => f.elim,fun _ _ _ _ f => f.elim, Or.inl rfl⟩
  intro o log result
  have tag := result.1.1.1.trans (congrArg (fun pc => some (⟨64,pc⟩ : X86Proofs.Lift.Value)) ret)
  obtain ⟨vals,what,store⟩ := o
  change what=_ at tag; subst what
  exact ⟨rfl,v,m,rs,w,args,log,desc,old,ok,test,move,ready,ino,len,rfl,result⟩

end ProvableZdr.Llama2c.ReadCheckpoint
