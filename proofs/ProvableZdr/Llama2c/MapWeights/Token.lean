import ProvableZdr.Llama2c.MapWeights.Dequantize
import ProvableZdr.Llama2c.MapWeights.MallocSites

namespace ProvableZdr.Llama2c.MapWeights.Token
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Img.Fn.memory_map_weights
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 16000

def tokenStores (v : Regs) (m : KernelData) :=
  memStore (memStore (memStore m (word v 4+8) ((word v 14).setWidth 32)) (word v 0) (word v 3))
    (word v 4+32) (word v 0)

structure DescriptorArgs (v w : Regs) (map : BitVec 64) : Prop where
  bytes : word w 7=524288000
  count : word w 0=131072000
  complete : word w 13=131072000
  gs : word w 5=64
  desc : word w 6=word v 0
  quant : word w 3=qAddr map .tokens 0
  scale : word w 8=scaleAddr map .tokens 0
  sp : word w 4=word v 4
  weights : word w 12=word v 12
  kept : RegistersKeptBut [0,5,6,7,8,13] v w

/-- The first malloc returns one two-word token descriptor. Block 3 installs
    its quant pointer and computes both the scale pointer and embedding size. -/
theorem descriptor {v m map} (s : Frames) (gs : Readable m 0x417324 4)
    (groupSize : memLoad m 0x417324 32=64) (elements : word v 14=131072000)
    (quant : word v 3=qAddr map .tokens 0) (spill : Writable Img.image.code m (word v 4+8) 4)
    (table : Writable Img.image.code m (word v 0) 8) (save : Writable Img.image.code m (word v 4+32) 8) :
    ∃ w, StepsLe Img.image 9 (block 3 (b3 π) v m s) (block 4 (b4 π) w (tokenStores v m) s) ∧ DescriptorArgs v w map := by
  have addr : π.pc code 37+6+BitVec.signExtend 64 (π.rel32 code 1)=0x417324 := by decide +kernel
  have go : ∃ w, (block 3 (b3 π) v m s).blockStep Img.image=.next (block 4 (b4 π) w (tokenStores v m) s) ∧ DescriptorArgs v w map := by
    unfold word at spill table save
    unfold block; rw [Thread.blockStep_enter lookup,b3_eval]; dsimp only
    simp only [addr,writable_memStore_iff,gs,spill,table,save,ite_true,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨_,rfl,⟨?bytes,?count,?total,?gs,rfl,quant,?scale,rfl,rfl,?kept⟩⟩
    case kept => program_kept_but
    case bytes => change ((word v 14).setWidth 32).signExtend 64 <<< 2=524288000; rw [elements]; decide
    case count => change ((word v 14).setWidth 32).signExtend 64=131072000; rw [elements]; decide
    case total => change ((word v 14).setWidth 32).signExtend 64=131072000; rw [elements]; decide
    case gs => change (memLoad m 0x417324 32).setWidth 64=64; rw [groupSize]; decide
    case scale => change word v 3+((word v 14).setWidth 32).signExtend 64=scaleAddr map .tokens 0; rw [elements,quant]; rfl
  obtain ⟨w,step,args⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide),args⟩

def installed (v : Regs) (m : KernelData) := memStore m (word v 12+8) (word v 0)

structure EmbeddingSeed (v : Regs) (m : KernelData) (q scale : BitVec 64) : Prop where
  elements : Readable m (word v 4+8) 4 ∧ memLoad m (word v 4+8) 32=131072000
  savedScale : Readable m (word v 4+48) 8 ∧ memLoad m (word v 4+48) 64=scale
  heads : Readable m (word v 4+56) 4
  slot : Writable Img.image.code m (word v 12+8) 8
  source : word v 3=q
  gs : word v 5=64
  size : word v 13=131072000
  controls : mxcsrControlBits (v[39].get 32)=mxcsrControlBits 0x1f80

/-- After storing the new embedding pointer, the positive signed element
    count selects block 6 and the fall-through initializes iteration zero. -/
theorem embeddingStartWithPrefixes {v m q scale} (seed : EmbeddingSeed v m q scale) (s : Frames) :
    ∃ w, MapperSteps 11 (block 5 (b5 π) v m s) (block 7 (b7 π) w (installed v m) s) ∧
      Embedding.Cursor w q scale (word v 0) 0 ∧ RegistersKeptBut [1,2,6,7,8,19,20,21] v w ∧
      word w 6=(memLoad (installed v m) (word v 4+56) 32).setWidth 64 := by
  obtain ⟨⟨elements,count⟩,⟨saved,scaleWord⟩,heads,slot,source,gs,size,mx⟩ := seed
  have go : ∃ w, (block 5 (b5 π) v m s).blockStep Img.image=.next (block 6 (b6 π) w (installed v m) s) ∧
      Embedding.Cursor w q scale (word v 0) 0 ∧ RegistersKeptBut [1,2,6,7,8,19,20,21] v w ∧
      word w 6=(memLoad (installed v m) (word v 4+56) 32).setWidth 64 := by
    unfold word at elements saved heads slot count
    unfold block; rw [Thread.blockStep_enter lookup,b5_eval]; dsimp only
    simp only [elements,saved,slot,readable_memStore_iff,heads,ite_true,count]
    rw [ite_eq_right (by decide),Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨source,scaleWord,rfl,gs,size,rfl,mx⟩,by program_kept_but,rfl⟩
  obtain ⟨w,step,cur,kept,heads6⟩ := go
  obtain ⟨z,stay,last,same⟩ : ∃ z, (block 6 (b6 π) w (installed v m) s).blockStep Img.image=.next (block 7 (b7 π) z (installed v m) s) ∧
      Embedding.Cursor z q scale (word v 0) 0 ∧ RegistersKeptBut [] w z := by
    unfold block; rw [Thread.blockStep_enter lookup,b6_eval,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨cur.byte,cur.scales,cur.output,cur.groupSize,cur.count,cur.index,cur.control⟩,by program_kept_but⟩
  exact ⟨z,((MapperSteps.blockAt lookup step (Nat.le_refl _)).trans (MapperSteps.blockAt lookup stay (Nat.le_refl _))).mono (by decide),last,
    fun i hi => (same i (by simp)).trans (kept i hi),(congrArg (Value.get 64) (same.get 6 (by decide) (by simp))).trans heads6⟩

theorem embeddingStart {v m q scale} (seed : EmbeddingSeed v m q scale) (s : Frames) :
    ∃ w, StepsLe Img.image 11 (block 5 (b5 π) v m s) (block 7 (b7 π) w (installed v m) s) ∧
      Embedding.Cursor w q scale (word v 0) 0 ∧ RegistersKeptBut [1,2,6,7,8,19,20,21] v w ∧
      word w 6=(memLoad (installed v m) (word v 4+56) 32).setWidth 64 := by
  obtain ⟨w,path,cursor,registers,heads⟩ := embeddingStartWithPrefixes seed s
  exact ⟨w,path.steps,cursor,registers,heads⟩

end ProvableZdr.Llama2c.MapWeights.Token
