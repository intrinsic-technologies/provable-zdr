import ProvableZdr.Mallocng.Public.ParentBudget
import ProvableZdr.Mallocng.Public.MetaFrame

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs Range NumDisjoint word)
open AllocSlot hiding blk

/-- Metadata called by a recursive parent uses the public stack and the heap that reached its own call site. -/
def parentMetaContext (c : HeapCall) (H : HeapState) (args : Regs) (m : KernelData) : HeapCall :=
  {c with call:=⟨args,m⟩,H:=H,keep:=metaKeep c}

theorem parent_meta_pre {c : HeapCall} {H u m offset home} (hp : HeapPre c c.call.args c.call.mem)
    (mem : MemoryState c m H) (caller : SlotCaller c m H home) (init : H.ctx.initDone=1)
    (ret : (⟨u,m⟩ : Call).Returnable) (fs : word u 53=c.tp) (df : u[22].get 1=0)
    (sp : word u 4=c.call.rsp-BitVec.ofNat 64 offset) (min : 8≤offset) (fits : offset+amDepth≤stackScratch)
    (room : DataRoom m H 2) : AmPre (parentMetaContext c H u m) u m := by
  let d := parentMetaContext c H u m
  have innerSp : d.call.rsp=c.call.rsp-BitVec.ofNat 64 offset := sp
  have bottom : amScratchBase d=c.call.rsp-BitVec.ofNat 64 (offset+amDepth) := by
    rw [amScratchBase,innerSp,BitVec.sub_sub,BitVec.ofNat_add]
  have inside {n : Nat} (le : n≤amDepth+8) : Within (amScratchBase d,n) (scratchBase c,stackScratch) := by
    rw [bottom]; exact stack_within hp (by omega) fits
  have sub := inside (n:=amDepth+8) (Nat.le_refl _)
  have stack := inside (n:=amDepth) (by omega)
  have self (a : Range) : Within a a := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have ext : Within (scratchBase c,stackScratch) (scratchBase c,stackScratch+8) :=
    ⟨Nat.le_refl _,by dsimp only;omega⟩
  have all := sub.trans ext
  have static := hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])
  refine ⟨⟨rfl,rfl⟩,ret,mem.inj,mem.inv,mem.errno,fs,hp.code,df,mem.sys,fun h => ?_,
    ⟨?_,caller.read.sub stack.1 stack.2,hp.code ▸ caller.write.sub stack.1 stack.2⟩,?_,?_,room⟩
  · change H.ctx.initDone=0 at h
    rw [init] at h; contradiction
  · change amDepth≤d.call.rsp.toNat
    rw [innerSp,ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by omega : offset≤stackScratch) hp.stack.1)]
    have := hp.stack.1
    omega
  · intro w hw
    change w∈[(c.tp,8),(errnoAddr c.tp,4),(amScratchBase d,amDepth+8)] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · have atTp := hp.scratchApart (c.tp,8) List.mem_cons_self
      exact ⟨atTp.1,fun r hr => (caller.tlsRegions r hr).symm,atTp.2.2⟩
    · have atErr := hp.scratchApart (errnoAddr c.tp,4) (by simp [scratch])
      exact ⟨atErr.1,fun r hr => (caller.errnoRegions r hr).symm,atErr.2.2⟩
    · exact ⟨NumDisjoint.within sub (self _) static.1,
        fun r hr => NumDisjoint.within (self _) all (caller.stackRegions r hr),
        fun f hf => NumDisjoint.within (self _) sub (static.2.2 f hf)⟩
  · exact ⟨NumDisjoint.within (self _) all hp.tlsApart.1,NumDisjoint.within (self _) all hp.tlsApart.2⟩

end ProvableZdr.Mallocng.Malloc.Public
