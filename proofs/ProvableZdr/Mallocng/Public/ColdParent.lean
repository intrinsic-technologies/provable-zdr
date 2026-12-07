import ProvableZdr.Mallocng.Public.ParentRank

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word)
open AllocSlot hiding blk

/-- The public empty-parent continuation uses at most three recursive frame ranks. -/
theorem parent_fresh_game : ParentFreshGame (parentLevelCost 2) := by
  intro x d v H sc activation need s K L tid task α obs acc
  let y : ParentInvocation := ⟨x.c,sc,⟨x.args,nestedCallMem x.v x.m⟩,H,parentClass (unitsAt x.m sc),16*unitsAt x.m sc+12,1⟩
  have inp := activation.input
  have bound : frameBound y.sc≤2+1 := by
    have level := inp.levels
    change 1+frameBound y.sc≤4 at level;omega
  have seg := parent_fresh_level (x:=y) (parent_run 2) inp bound need s (L:=L) task (obs:=obs) acc
  apply ProvableZdr.Llama2c.Calls.mapEnd seg
  intro history u finish
  rcases finish.returnOrStop with ⟨o,zs,ret,⟨trace,J,result⟩,entries⟩|stop
  · exact CallsEnd.of_returnThread ret (parent_public_post activation result trace) entries
  · exact .inr stop

/-- The sole producer of the block-101 cut retains the register identities from the executed path. -/
theorem parent_activation_at : ParentActivationAt := by
  rintro x args m ⟨start,hp,rfl,rfl,regs⟩
  cases start with
  | @mk sc d v m H w before h nested _ _ parent req rank sp dx bx kept =>
    exact ⟨d,v,H,sc,hp,h,nested,parent,req,dx,bx,kept,regs,
      cold_entry_at hp h nested regs parent req rank sp dx,at133_replies before⟩

/-- The cold recursive parent at block 101 satisfies the public fresh-group call contract. -/
theorem coldParent : SatisfiesCalls image "alloc_slot" parentSpec :=
  coldParent_of_fresh parent_activation_at parent_fresh_game

end ProvableZdr.Mallocng.Malloc.Public
