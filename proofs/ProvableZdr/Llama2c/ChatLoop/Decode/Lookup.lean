import ProvableZdr.Llama2c.ChatLoop.Decode.Byte
import ProvableZdr.Llama2c.Img.Evals134
import ProvableZdr.Llama2c.Img.Evals135

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Lookup
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open Compute.Greedy (Site)
open ForwardSite (lookup)
set_option maxRecDepth 12000

inductive Phase | index | load | bos | plain

def label : Site → Phase → Nat
  | .initial,.index => 69 | .initial,.load => 70 | .initial,.bos => 83 | .initial,.plain => 71
  | .subsequent,.index => 56 | .subsequent,.load => 57 | .subsequent,.bos => 94 | .subsequent,.plain => 58

noncomputable def body : Site → Phase → Body KernelData
  | .initial,.index => b69 Img.place_chat | .initial,.load => b70 Img.place_chat
  | .initial,.bos => b83 Img.place_chat | .initial,.plain => b71 Img.place_chat
  | .subsequent,.index => b56 Img.place_chat | .subsequent,.load => b57 Img.place_chat
  | .subsequent,.bos => b94 Img.place_chat | .subsequent,.plain => b58 Img.place_chat

noncomputable def block (s : Site) (p : Phase) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"chat",label s p,0,⟨v,body s p,m⟩,[]⟩

def previous (s : Site) (v : Regs) : BitVec 32 :=
  (match s with | .initial => word v 5 | .subsequent => word v 15).setWidth 32

def branch (previous : BitVec 32) : Phase := if previous==1 then .bos else .plain

private theorem offset {i : Nat} (bound : i<32000) :
    (((BitVec.ofNat 64 i).setWidth 32).signExtend 64 <<< 3)=BitVec.ofNat 64 (8*i) := by
  rw [BitVec.setWidth_ofNat_of_le (by decide : 32≤64),Compute.Matmul.signExtendIndex (by omega),
    BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 3=BitVec.ofNat 64 8 by rfl,← BitVec.ofNat_mul,Nat.mul_comm]

private theorem index {v m i} (s : Site) (selected : s.index v=BitVec.ofNat 64 i) (bound : i<32000) :
    ∃ w, StepsLe Img.image 2 (block s .index v m) (block s .load w m) ∧
      word w 0=BitVec.ofNat 64 (8*i) ∧ ByteFrame s v w ∧ previous s w=previous s v := by
  have step : ∃ w, (block s .index v m).blockStep Img.image=.next (block s .load w m) ∧
      word w 0=BitVec.ofNat 64 (8*i) ∧ ByteFrame s v w ∧ previous s w=previous s v := by
    cases s <;> simp only [Site.index,word] at selected <;> simp only [block,label,body,Thread.blockStep_enter lookup]
    all_goals first | rw [b69_eval] | rw [b56_eval]
    all_goals
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      refine ⟨_,rfl,?_,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,fun _ => rfl⟩,rfl⟩
      exact (congrArg (fun x : BitVec 64 => (x.setWidth 32).signExtend 64 <<< 3) selected).trans (offset bound)
  obtain ⟨w,go,rest⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> decide),rest⟩

private theorem load {v m base tok ptr i} (s : Site) (stride : word v 0=BitVec.ofNat 64 (8*i))
    (slot : Readable m (word v 4+32) 8) (fromSlot : memLoad m (word v 4+32) 64=tok)
    (object : Readable m tok 8) (vocab : memLoad m tok 64=base)
    (cell : Readable m (base+BitVec.ofNat 64 (8*i)) 8) (piece : memLoad m (base+BitVec.ofNat 64 (8*i)) 64=ptr) :
    ∃ w, StepsLe Img.image 5 (block s .load v m) (block s (branch (previous s v)) w m) ∧
      Filter.pointer s w=ptr ∧ ByteFrame s v w := by
  have step : ∃ w, (block s .load v m).blockStep Img.image=.next (block s (branch (previous s v)) w m) ∧
      Filter.pointer s w=ptr ∧ ByteFrame s v w := by
    simp only [word] at slot fromSlot stride
    cases s <;> simp only [block,label,body,previous,word,Thread.blockStep_enter lookup]
    all_goals first | rw [b70_eval] | rw [b57_eval]
    all_goals rw [ite_eq_left slot,fromSlot,ite_eq_left object,vocab,stride,ite_eq_left cell,cmpSpec_ZF]
    all_goals unfold branch
    all_goals split <;> rename_i h <;> simp only [h,Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    all_goals
      refine ⟨_,rfl,?_,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_⟩⟩
      · exact piece
      · intro eq; cases eq <;> rfl
  obtain ⟨w,go,rest⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> decide),rest⟩

/-- At either inlined decode, use the sampled token to read its pointer
    from the 32,000-entry vocabulary. The previous token selects the BOS branch. -/
theorem select {v m base tok ptr} (s : Site) (bound : (s.index v).toNat<32000)
    (slot : Readable m (word v 4+32) 8) (fromSlot : memLoad m (word v 4+32) 64=tok)
    (object : Readable m tok 8) (vocab : memLoad m tok 64=base) (table : Readable m base 256000)
    (piece : memLoad m (base+BitVec.ofNat 64 (8*(s.index v).toNat)) 64=ptr) :
    ∃ w, StepsLe Img.image 7 (block s .index v m) (block s (branch (previous s v)) w m) ∧
      Filter.pointer s w=ptr ∧ ByteFrame s v w := by
  let i := (s.index v).toNat
  have cell := (show Compute.Forward.Fits (8*i) 8 256000 from ⟨by decide,by dsimp [i]; omega⟩).read table
  obtain ⟨u,go,stride,first,prev⟩ := index (v:=v) (m:=m) (i:=i) s (by simp [i]) bound
  have sp : word u 4=word v 4 := congrArg (Value.get 64) first.kept.2.1
  obtain ⟨w,next,pointer,last⟩ := load s stride (sp ▸ slot) (sp ▸ fromSlot) object vocab cell piece
  rw [prev] at next
  exact ⟨w,go.trans next,pointer,first.kept.trans last.kept,last.df.trans first.df,fun eq => (last.token eq).trans (first.token eq)⟩

end ProvableZdr.Llama2c.ChatLoop.Decode.Lookup
