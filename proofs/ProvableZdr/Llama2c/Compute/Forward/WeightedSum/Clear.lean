import ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Setup

namespace ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Clear
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000

/-- The fixed-size instance needed from musl's memset contract at the head
    call site. Zeroing the destination also gives its pointer back in RAX. -/
def spec (cm : CodeMap) : FnSpec KernelData where
  Ctx := Call
  pre c args m := c.Holds args m ∧ c.Returnable ∧ AllInjective m ∧ c.args[22].get 1=0 ∧
    word args 2=512 ∧ word args 6=0 ∧ Writable cm m (word args 7) 512 ∧
    NumDisjoint (c.rsp,8) (word args 7,512)
  post c o := c.Returns o ∧ word o.values 0=word c.args 7 ∧ o.values[22]=c.args[22] ∧
    KeptBytes c.mem o.store [(word c.args 7,512)] ∧ ∀ i<512, memByte o.store (word c.args 7+BitVec.ofNat 64 i)=0

def transformer (m : KernelData) (sp : BitVec 64) := memLoad m (sp+56) 64
def headBase (m : KernelData) (sp : BitVec 64) := memLoad m (transformer m sp+144) 64
def output (m : KernelData) (sp : BitVec 64) := memLoad m (sp+32) 64 + headBase m sp
def spilled (v : Regs) (m : KernelData) :=
  memStore (memStore m (word v 4+8) (word v 9)) (word v 4+24) (headBase m (word v 4))

def writes (sp out : BitVec 64) : List Range := [(sp+8,8),(sp+24,8),(sp-8,8),(out,512)]

structure Space (cm : CodeMap) (π : Placement) (m : KernelData) (sp : BitVec 64) : Prop where
  stack : Readable m sp 64
  scratch8 : Writable cm m (sp+8) 8
  scratch24 : Writable cm m (sp+24) 8
  desc : Readable m (transformer m sp+144) 8
  separateDesc : Apart m (transformer m sp+144) 8 (sp+8) 8
  push : Writable cm m (sp-8) 8
  retRead : Readable m (sp-8) 8
  pc : (π.pc code 574).toNat<Memory.userLimit
  writable : Writable cm m (output m sp) 512
  separateOut : NumDisjoint (sp-8,8) (output m sp,512)
  injective : AllInjective m

structure Returned (v w : Regs) (m : KernelData) : Prop where
  ptr : word w 0=output m (word v 4)
  sp : word w 4=word v 4
  bx : word w 3=word v 3
  bp : word w 5=word v 5
  r12 : word w 12=word v 12
  r13 : word w 13=word v 13
  r14 : word w 14=word v 14
  model : word w 15=transformer m (word v 4)
  df : w[22]=v[22]
  controls : savedControls w=savedControls v

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

/-- Execute the call at block 78 and check its hardware return to block 79.
    The remaining hypothesis on musl is a function contract at its own entry. -/
theorem run {cost : Nat} (fill : SatisfiesWithin img "memset" (spec img.code) (fun _ => cost))
    {v : Regs} {m} (p : Space img.code π m (word v 4)) (width : word v 9=512) (df : v[22].get 1=0) :
    ∃ w n, StepsLe img (17+cost) (atBlock 78 (b78 π) v m) (atBlock 79 (b79 π) w n) ∧
      Returned v w m ∧ KeptBytes m n (writes (word v 4) (output m (word v 4))) ∧
      KeptBytes (spilled v m) n [(word v 4-8,8),(output m (word v 4),512)] ∧
      ∀ i<512, memByte n (output m (word v 4)+BitVec.ofNat 64 i)=0 := by
  let sp := word v 4
  let out := output m sp
  let pc := π.pc code 574
  let k := memStore m (sp+8) (word v 9)
  let h := memStore k (sp+24) (headBase m sp)
  let pushed := memStore h (sp-8) pc
  have f1 : KeptBytes m k [(sp+8,8)] := KeptBytes.store ..
  have f2 : KeptBytes k h [(sp+24,8)] := KeptBytes.store ..
  have f3 : KeptBytes h pushed [(sp-8,8)] := KeptBytes.store ..
  have frame := (f1.trans f2).trans f3
  have stable : memLoad k (transformer m sp+144) 64 = headBase m sp := by
    apply f1.load p.desc.1
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact p.separateDesc
  have st56 : Readable m (word v 4+56) 8 := (⟨by decide,by decide⟩ : Fits 56 8 64).read p.stack
  have st32 : Readable m (word v 4+32) 8 := (⟨by decide,by decide⟩ : Fits 32 8 64).read p.stack
  have save8 := p.scratch8
  have save24 := p.scratch24
  have push := p.push
  have descriptor := f1.readable p.desc
  have move : ∃ a, (atBlock 78 (b78 π) v m).blockStep img = .ofOption
      (Thread.enterFn img "memset" a pushed [.call "forward" 79 (some ⟨64,pc⟩)]) ∧
      word a 4=sp-8 ∧ word a 2=word v 9 ∧ word a 6=0 ∧ word a 7=out ∧
      word a 15=transformer m sp ∧ a[3]=v[3] ∧ a[5]=v[5] ∧ a[12]=v[12] ∧ a[13]=v[13] ∧ a[14]=v[14] ∧
      a[22]=v[22] ∧ savedControls a=savedControls v := by
    simp only [transformer,k,sp,word] at descriptor stable st56 st32 save8 save24 push
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b78_eval]
    simp only [st56,st32,save8,descriptor,save24,push,stable,writable_memStore_iff,↓reduceIte,Thread.transfer_call_fn]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,go,asp,sz,zero,dst,model,bx,bp,r12,r13,r14,adf,controls⟩ := move
  let c : Call := ⟨a,pushed⟩
  have rsp : c.rsp=sp-8 := asp
  have ret : c.ret=pc := by
    unfold Call.ret; rw [rsp]
    exact memLoad_memStore_kernel img.code h (sp-8) (by decide) (by decide) pc ((f1.trans f2).writable p.push)
  have ready : (spec img.code).pre c a pushed :=
    ⟨⟨rfl,rfl⟩,⟨rsp.symm ▸ frame.readable p.retRead,ret.symm ▸ p.pc⟩,p.injective.of_space frame.space,
      by change a[22].get 1=0; rw [adf,df],sz.trans width,zero,dst.symm ▸ frame.writable p.writable,
      by rw [rsp,dst]; exact p.separateOut⟩
  obtain ⟨o,⟨abi,ptr,df',kept,zeros⟩,resume⟩ := StepsLe.call fill lookup go ready
  have accept : Frame.accepts (some ⟨64,pc⟩) o.tag=true := by rw [abi.1,ret]; simp
  have enter : Thread.enter img "forward" 79 o.values o.store [] = some (atBlock 79 (b79 π) o.values o.store) := by
    rw [Thread.enter_of_blocks lookup (show (ir π).blocks 79=some (b79 π) by rfl)]; rfl
  have paid := resume _ accept enter
  have d : word c.args 7=out := dst
  rw [d] at kept zeros ptr
  obtain ⟨k3,k5,k12,k13,k14,k15,kc⟩ := abi.2.2
  have cost78 : max 1 ((counts 78).length-0)≤16 := by decide
  refine ⟨o.values,o.store,paid.mono (by change max 1 ((counts 78).length-0)+(cost+1)≤17+cost; omega),
    ⟨ptr,?_,k3.trans (congrArg (Value.get 64) bx),k5.trans (congrArg (Value.get 64) bp),
      k12.trans (congrArg (Value.get 64) r12),k13.trans (congrArg (Value.get 64) r13),k14.trans (congrArg (Value.get 64) r14),
      k15.trans model,df'.trans adf,kc.trans controls⟩,frame.trans kept,f3.trans kept,zeros⟩
  rw [abi.2.1,rsp]; exact BitVec.sub_add_cancel ..

end ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Clear
