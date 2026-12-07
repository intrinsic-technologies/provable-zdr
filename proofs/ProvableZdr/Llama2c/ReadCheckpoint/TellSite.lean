import ProvableZdr.Llama2c.ReadCheckpoint.TellEntry

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- The replies up to ftell include the SEEK_END and the actual SEEK_CUR.
RAX is the checkpoint length and DF remains clear at the file-size store. -/
def ToldStream (s : HeaderSequence) : State := fun v m rs =>
  ∃ priorV priorM prior args suffix, ∃ desc : Seek.Description (Ftell.Public.prepared (tellCall priorV args priorM)),
    SoughtStream s priorV priorM prior ∧ FileArgs priorV args ∧
    Ftell.Public.Ready ⟨tellCall priorV args priorM,_,desc⟩ ∧ desc.file.file=s.inode ∧
    rs=prior++suffix ∧ Ftell.Public.spec.post ⟨tellCall priorV args priorM,_,desc⟩ ⟨v,some ⟨64,0x402077⟩,m⟩ suffix ∧
    word v 0=BitVec.ofNat 64 (Spec.Llama2c.ckptBytes s.body).length ∧ v[22].get 1=0

theorem seekToTell {S : Callees} (plan : Plan S) {s v m rs} (out : SoughtStream s v m rs) :
    Writable code m (slot v) 8 ∧ ∀ args, FileArgs v args →
      Calls plan Ftell.Public.spec args (tellCall v args m).mem 0x402077 (ToldStream s) rs := by
  obtain ⟨wr,ready⟩ := out.tellReady
  refine ⟨wr,?_⟩
  intro args move
  let d := tellCall v args m
  obtain ⟨desc,h,inode,pos,len,pc,zero⟩ := ready args move
  refine ⟨⟨d,_,desc⟩,Nat.zero_le _,⟨⟨rfl,rfl⟩,h⟩,?_,fun _ _ _ f => f.elim,fun _ _ _ _ f => f.elim, Or.inl rfl⟩
  intro o suffix post
  have tag := post.1.1.1.trans (congrArg (fun pc => some (⟨64,pc⟩ : X86Proofs.Lift.Value)) pc)
  have size : word o.values 0=BitVec.ofNat 64 (Spec.Llama2c.ckptBytes s.body).length := by
    rw [post.1.2.1,Ftell.logical,ite_eq_left zero,pos]
  have dir : o.values[22].get 1=0 := by
    rw [post.2,show d.args[22]=v[22] from move.2.2.get 22 (by decide) (by decide)]
    exact out.df
  obtain ⟨regs,what,store⟩ := o
  change what=_ at tag; subst what
  exact ⟨rfl,v,m,rs,args,suffix,desc,out,move,h,inode,rfl,post,size,dir⟩

end ProvableZdr.Llama2c.ReadCheckpoint
