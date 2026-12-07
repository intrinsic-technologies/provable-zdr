import ProvableZdr.Llama2c.Compute.Forward.Scores
import ProvableZdr.Llama2c.Musl.Fn.Memcpy
import ProvableZdr.Llama2c.Img.Evals59

namespace ProvableZdr.Llama2c.Compute.Forward.Cache
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward
set_option maxRecDepth 18000

inductive Site | key | value deriving DecidableEq
def Site.label : Site → Nat | .key => 42 | .value => 43
noncomputable def Site.body : Site → Body KernelData | .key => b42 π | .value => b43 π
noncomputable def Site.target : Site → Body KernelData | .key => b43 π | .value => b44 π
noncomputable def Site.pc (s : Site) := π.pc code (match s with | .key => 351 | .value => 355)

def layerIndex (v : Regs) := cbwSpec 64 ((word v 0).setWidth 32)
def rowOffset (v : Regs) (m : KernelData) := (layerIndex v+memLoad m (word v 4+232) 64) <<< 2
def Site.caller (s : Site) (v : Regs) (m : KernelData) := match s with
  | .key => memStore m (word v 4+128) (layerIndex v)
  | .value => m
def Site.spills (s : Site) (v : Regs) : List Range := match s with | .key => [(word v 4+128,8)] | .value => []
def Site.src (s : Site) (v : Regs) (m : KernelData) := match s with
  | .key => word v 6 | .value => memLoad m (word v 15+224) 64
def Site.dst (s : Site) (v : Regs) (m : KernelData) := match s with
  | .key => rowOffset v m+memLoad m (word v 15+248) 64 | .value => word v 3
def Site.length (s : Site) (v : Regs) := match s with | .key => word v 2 | .value => word v 13
def Site.bx (s : Site) (v : Regs) (m : KernelData) := match s with | .key => word v 3+rowOffset v m | .value => word v 3
def Site.writes (s : Site) (v : Regs) (m : KernelData) := s.spills v ++ [(word v 4-8,8),(s.dst v m,16384)]

structure CopyInput (s : Site) (v : Regs) (m : KernelData) : Prop where
  position : s=.key → Readable m (word v 4+232) 8
  layer : s=.key → Writable img.code m (word v 4+128) 8
  key : s=.key → Readable m (word v 15+248) 8 ∧ Apart m (word v 15+248) 8 (word v 4+128) 8
  value : s=.value → Readable m (word v 15+224) 8
  length : s.length v=16384
  src : Readable m (s.src v m) 16384
  dst : Writable img.code m (s.dst v m) 16384
  push : Writable img.code m (word v 4-8) 8
  retRead : Readable m (word v 4-8) 8
  apart : NumDisjoint (s.src v m,16384) (s.dst v m,16384)
  retApart : NumDisjoint (word v 4-8,8) (s.dst v m,16384)
  injective : AllInjective m
  df : v[22].get 1=0

structure CopyArgs (s : Site) (v a : Regs) (m : KernelData) : Prop where
  sp : word a 4=word v 4-8
  len : word a 2=s.length v
  src : word a 6=s.src v m
  dst : word a 7=s.dst v m
  bx : word a 3=s.bx v m
  bp : a[5]=v[5]
  r12 : a[12]=v[12]
  r13 : a[13]=v[13]
  r14 : a[14]=v[14]
  r15 : a[15]=v[15]
  df : a[22]=v[22]
  controls : savedControls a=savedControls v

theorem lookup : img.func "forward"=some (ir π) := Image.ofList_func (code:=Img.code) Img.namesNodup
  (e:=⟨Img.Fn.forward.fn,π⟩) (i:=Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

theorem Site.saved (s : Site) (v : Regs) (m : KernelData) : KeptBytes m (s.caller v m) (s.spills v) := by
  cases s <;> first | exact KeptBytes.store .. | exact KeptBytes.refl ..

/-- Enter the linked memcpy with the real return word and release length at
    the key or value cache call. The key site also saves the signed layer index. -/
theorem enter (s : Site) {v m} (p : CopyInput s v m) :
    ∃ a, (atBlock s.label s.body v m).blockStep img=.ofOption (Thread.enterFn img "memcpy" a
      (memStore (s.caller v m) (word v 4-8) s.pc) [.call "forward" (s.label+1) (some ⟨64,s.pc⟩)]) ∧ CopyArgs s v a m := by
  cases s with
  | key =>
    obtain ⟨key,apart⟩ := p.key rfl
    have frame := Site.key.saved v m
    have key' := frame.readable key
    have wr := p.layer rfl
    have rd := p.position rfl
    have push := frame.writable p.push
    have same : memLoad (Site.key.caller v m) (word v 15+248) 64=memLoad m (word v 15+248) 64 :=
      memLoad_memStore_apart_kernel m _ key.1 apart
    dsimp only [Site.caller,layerIndex,word] at same key' rd wr push
    simp only [Site.label,Site.body,atBlock,Thread.blockStep_enter lookup,b42_eval,rd,wr,key',same,push,↓reduceIte,Thread.transfer_call_fn]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | value =>
    have rd := p.value rfl
    have push := p.push
    simp only [word] at rd push
    simp only [Site.label,Site.body,atBlock,Thread.blockStep_enter lookup,b43_eval,rd,push,↓reduceIte,Thread.transfer_call_fn]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ProvableZdr.Llama2c.Compute.Forward.Cache
