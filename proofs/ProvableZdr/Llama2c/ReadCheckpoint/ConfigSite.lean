import ProvableZdr.Llama2c.ReadCheckpoint.ConfigRoom

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- The version comparison, register moves and actual call to read the config. -/
def ConfigSite (before : State)
    (d : Call) (prior : Replies) : Prop :=
  ∃ v m w x args, before v m prior ∧ word v 0=1 ∧ RegistersKeptBut [19] v w ∧
    RegistersKeptBut [2,19] w x ∧ FreadArgs (word x 12) 28 x args ∧ d=laterCall 0x40200a x args m

abbrev ConfigItem (before : State) (above : Nat) (initial : KernelState) (inode : FileId)
    (pages : ReadFileVector.Pages) (body : List UInt8) : State :=
  ItemResult above initial inode pages body 8 0x40200a (fun c prior =>
    (Fread.size c=28 ∧ Fread.dst c=word c.args 12) ∧ ConfigSite before c prior)

theorem versionToConfig {S : Callees} (plan : Plan S) {before above initial inode pages body v m rs}
    (out : VersionWord (FirstWord before above initial inode pages body) above initial inode pages body v m rs)
    (ok : word v 0=1) (cap : 28≤plan.limit)
    (initialRoom : ∀ e log, FirstSite before e log → ConfigRoom e (word e.args 12) above)
    {w} (test : RegistersKeptBut [19] v w) :
    Readable m (word w 4+24) 4 ∧ memLoad m (word w 4+24) 32=2 ∧
    ∀ x, RegistersKeptBut [2,19] w x → Writable code m (slot x) 8 ∧
      ∀ args, FreadArgs (word x 12) 28 x args →
      Calls plan Fread.regularSpec args (laterCall 0x40200a x args m).mem 0x40200a
        (ConfigItem (VersionWord (FirstWord before above initial inode pages body) above initial inode pages body)
          above initial inode pages body) rs := by
  have version := versionAfterTest out ok test
  let previous := out
  obtain ⟨c,prior,suffix,⟨loc,origin⟩,it,_,post⟩ := out
  obtain ⟨read,value⟩ := version
  refine ⟨read,value,?_⟩
  intro x again_
  have regs := HeaderRegs.tests test again_ (by decide)
  obtain ⟨_,wr⟩ := it.returnSlot post ok regs
  refine ⟨wr,?_⟩
  intro args move
  have cfg := origin.config initialRoom
  have r12 : word x 12=word c.args 12 :=
    (congrArg (X86Proofs.Lift.Value.get 64) ((again_.get 12 (by decide) (by decide)).trans
      (test.get 12 (by decide) (by decide)))).trans post.1.2.2.2.2.1
  have width : (Fread.size c).toNat=4 := loc.1 ▸ rfl
  have fit : 4+(Fread.size c).toNat+(28 : Ptr).toNat≤(Spec.Llama2c.ckptBytes body).length := by
    rw [width]; simp only [Spec.Llama2c.ckptBytes,List.length_append]
    exact Nat.le_trans (by decide +kernel : 36≤Spec.Llama2c.header.length) (Nat.le_add_right ..)
  obtain ⟨ret,next⟩ := it.next post ok regs move (pc:=0x40200a) (by decide) (by decide) (by decide) fit
    (r12 ▸ cfg.lower) (r12 ▸ cfg.upper) (r12 ▸ cfg.write)
  rw [width] at next
  apply next.call plan ret (by change (word args 6).toNat≤_; rw [move.2.1]; exact cap)
  refine ⟨⟨move.2.1,?_⟩,v,m,w,x,args,previous,ok,test,again_,move,rfl⟩
  change word args 7=word args 12
  rw [move.1]; exact (congrArg (X86Proofs.Lift.Value.get 64) (move.2.2.2.2.2.get 12 (by decide) (by decide))).symm

end ProvableZdr.Llama2c.ReadCheckpoint
