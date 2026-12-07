import ProvableZdr.Llama2c.Compute.Forward.Entry.Embedding
import ProvableZdr.Llama2c.Compute.Forward.Projection.Preserve
import ProvableZdr.Llama2c.Musl.Fn.Memcpy

namespace ProvableZdr.Llama2c.Compute.Forward.Entry
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open RMSNorm.Root (π lookup)
open Projection (Outside)
private noncomputable abbrev img := Img.image

def localSaves (c : Call) (pos : Nat) := (dimSlots pos ++ embedSlots).map (Slot.range (sp c))
def entrySaves (c : Call) := (entrySlots c).map (Slot.range (sp c))
def copyWrites (c : Call) : List Range := [(sp c-8,8),(x c,16384)]

structure CopyInput (c : Call) (pos token : Nat) : Prop where
  config : Config c
  ret : c.Returnable
  tokenEq : (word c.args 6).setWidth 32=BitVec.ofNat 32 token
  position : (word c.args 2).setWidth 32=BitVec.ofNat 32 pos
  tokenBound : token<32000
  injective : AllInjective c.mem
  df : c.args[22].get 1=0
  src : Readable c.mem (row c token) 16384
  dst : Writable img.code c.mem (x c) 16384
  apart : NumDisjoint (row c token,16384) (x c,16384)
  retRead : Readable c.mem (sp c-8) 8
  retWrite : Writable img.code c.mem (sp c-8) 8
  retApart : NumDisjoint (sp c-8,8) (x c,16384)
  sourceApart : Outside (row c token,16384) ((entrySaves c ++ localSaves c pos) ++ [(sp c-8,8)])
  savedApart : Outside (sp c+312,56) (localSaves c pos ++ copyWrites c)

structure Copied (c : Call) (w : Regs) (n : KernelData) (pos token : Nat) : Prop where
  sp : word w 4=Entry.sp c
  model : word w 3=Entry.model c
  x : word w 14=Entry.x c
  result : word w 0=Entry.x c
  df : w[22]=c.args[22]
  controls : savedControls w=savedControls c.args
  saved : Return.Saved c n (Entry.sp c)
  bytes : ∀ i<16384, memByte n (Entry.x c+BitVec.ofNat 64 i)=memByte c.mem (row c token+BitVec.ofNat 64 i)
  copy : KeptBytes (copyStore c pos) n (copyWrites c)

/-- Run the frozen entry through the embedding memcpy. The returned bytes are
    those of the original token row, and all six ABI saves remain available
    for the eventual return to forward's caller. -/
theorem copy {c pos token} (p : CopyInput c pos token) :
    ∃ w n, StepsLe img 65591 (atBlock 0 (b0 π) c.args c.mem) (atBlock 3 (b3 π) w n) ∧ Copied c w n pos token ∧
      KeptBytes c.mem n ((entrySaves c ++ localSaves c pos) ++ copyWrites c) := by
  obtain ⟨a,b0,ra,saved,_,f⟩ := prologue c p.config p.ret
  obtain ⟨b,b1,rb,g⟩ := dimensions p.config ra p.position
  obtain ⟨d,invoke,args⟩ := embedding p.config rb p.tokenEq p.tokenBound p.retWrite
  let cc : Call := ⟨d,pushed c pos⟩
  have spill : KeptBytes (dimStore c pos) (copyStore c pos) (embedSlots.map (Slot.range (sp c))) := Slot.frame ..
  have locals : KeptBytes (initialStore c) (copyStore c pos) (localSaves c pos) := by
    unfold localSaves; rw [List.map_append]; exact g.trans spill
  have before : KeptBytes c.mem (copyStore c pos) (entrySaves c ++ localSaves c pos) := f.trans locals
  have push : KeptBytes (copyStore c pos) (pushed c pos) [(sp c-8,8)] := KeptBytes.store ..
  have frame := before.trans push
  have rsp : cc.rsp=sp c-8 := args.sp
  have ret : cc.ret=copyPC := by
    unfold Call.ret; rw [rsp]; exact memLoad_memStore_kernel img.code _ _ (by decide) (by decide) _ (before.writable p.retWrite)
  have size : (word cc.args 2).toNat=16384 := by change (word d 2).toNat=_; rw [args.bytes]; rfl
  have src : word cc.args 6=row c token := args.source
  have dst : word cc.args 7=x c := args.dst
  have r : (memcpySpec img.code).pre cc d (pushed c pos) := by
    refine ⟨⟨rfl,rfl⟩,p.injective.of_space frame.space,args.df.symm ▸ p.df,?_,?_,?_,?_,?_⟩
    · rw [size,src]; exact frame.readable p.src
    · rw [size,dst]; exact frame.writable p.dst
    · rw [size,src,dst]; exact p.apart
    · exact ⟨rsp.symm ▸ frame.readable p.retRead,ret.symm ▸ (by decide +kernel : copyPC.toNat<Memory.userLimit)⟩
    · rw [rsp,size,dst]; exact p.retApart
  obtain ⟨o,⟨abi,ax,df,h,bytes⟩,resume⟩ := StepsLe.call memcpy_within lookup invoke r
  have accepts : Frame.accepts (some ⟨64,copyPC⟩) o.tag=true := by rw [abi.1,ret]; simp
  have dest : Thread.enter img "forward" 3 o.values o.store []=some (atBlock 3 (b3 π) o.values o.store) := by
    rw [Thread.enter_of_func lookup]; rfl
  have paid := resume _ accepts dest
  have call := paid.mono (by change max 1 ((counts 2).length-0)+(Memcpy.bound (word cc.args 2).toNat+1)≤65563
                             rw [size]; decide)
  rw [size,dst] at h
  rw [size,dst,src] at bytes
  have copyFrame : KeptBytes (copyStore c pos) o.store (copyWrites c) := push.trans h
  have rspAfter : word o.values 4=sp c := by rw [abi.2.1,rsp]; exact BitVec.sub_add_cancel ..
  refine ⟨o.values,o.store,(b0.trans b1).trans call,⟨rspAfter,abi.2.2.1.trans args.model,abi.2.2.2.2.2.2.1.trans args.x,
    ax.trans dst,df.trans args.df,abi.2.2.2.2.2.2.2.2.trans args.controls,
    saved.kept (locals.trans copyFrame) (p.injective.of_space f.space) p.savedApart,?_,copyFrame⟩,before.trans copyFrame⟩
  intro i hi
  have atI := toNat_add_ofNat p.src.1 hi
  apply (bytes i hi).trans
  apply frame.bytes _ (by have low := p.src.1; omega)
  intro z hz
  obtain ⟨low,apart⟩ := p.sourceApart z hz
  exact ((p.injective.apart p.src.1 low apart).symm.sub p.src.1 (by omega) (by omega)).symm

end ProvableZdr.Llama2c.Compute.Forward.Entry
