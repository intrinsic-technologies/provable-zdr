import ProvableZdr.Llama2c.Compute.Matmul

namespace ProvableZdr.Llama2c.Compute.Forward.Projection
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The logical matrix, descriptors, destination and caller RSP at a forward call. -/
structure Matrix where
  f : Weight
  layer : Nat
  file : BitVec 64
  q : BitVec 64
  scale : BitVec 64
  inputDesc : BitVec 64
  weightDesc : BitVec 64
  out : BitVec 64
  sp : BitVec 64

def Matrix.bottom (l : Matrix) := l.sp-8-120
def Matrix.buffers (l : Matrix) : Matmul.Buffers :=
  ⟨l.f,l.layer,l.file,l.q,l.scale,l.inputDesc,l.weightDesc,l.sp-8-48⟩
def Matrix.writes (l : Matrix) : List Range := [(l.sp-8,8),(l.bottom,120),(l.out,4*l.f.rows)]

structure Arguments (l : Matrix) (a : Regs) : Prop where
  sp : word a 4 = l.sp-8
  dst : word a 7 = l.out
  input : word a 6 = l.inputDesc
  weight : word a 2 = l.weightDesc
  cols : (word a 1).setWidth 32 = BitVec.ofNat 32 l.f.cols
  rows : (word a 8).setWidth 32 = BitVec.ofNat 32 l.f.rows

/-- Matmul's buffer premises stated in the caller memory, before pushing its return PC. -/
structure MemoryPre (cm : CodeMap) (πm : Placement) (m : KernelData) (l : Matrix) : Prop where
  layer : l.layer < l.f.layers
  bottom : 128 ≤ l.sp.toNat
  stackR : Readable m l.bottom 128
  stackW : Writable cm m l.bottom 128
  file : Readable m l.file Spec.Llama2c.ckptLen
  q : Readable m l.q l.f.cols
  scale : Readable m l.scale (4*(l.f.cols/64))
  dst : Writable cm m l.out (4*l.f.rows)
  input : Readable m l.inputDesc 16
  weight : Readable m l.weightDesc 16
  inputPtr : memLoad m l.inputDesc 64 = l.q
  inputScale : memLoad m (l.inputDesc+8) 64 = l.scale
  weightPtr : memLoad m l.weightDesc 64 = l.buffers.weightQ
  weightScale : memLoad m (l.weightDesc+8) 64 = l.buffers.weightS
  gsR : Readable m (Matmul.groupSize πm) 4
  gs : memLoad m (Matmul.groupSize πm) 32 = 64
  gsStack : NumDisjoint (Matmul.groupSize πm,4) (l.bottom,128)
  outStack : NumDisjoint (l.bottom,128) (l.out,4*l.f.rows)
  inputStack : NumDisjoint (l.inputDesc,16) (l.bottom,128)
  weightStack : NumDisjoint (l.weightDesc,16) (l.bottom,128)
  inputOut : NumDisjoint (l.inputDesc,16) (l.out,4*l.f.rows)
  weightOut : NumDisjoint (l.weightDesc,16) (l.out,4*l.f.rows)
  injective : AllInjective m

private theorem offsets {cm πm m l} (p : MemoryPre cm πm m l) :
    (l.sp-8).toNat = l.sp.toNat-8 ∧ l.bottom.toNat = l.sp.toNat-128 := by
  have low := p.bottom
  have slot := rsp_sub_toNat (a := l.sp) (by omega : 8 ≤ l.sp.toNat)
  change (l.sp-8).toNat = _ at slot
  refine ⟨slot,?_⟩
  unfold Matrix.bottom
  have bottom := rsp_sub_toNat (a := l.sp-8) (by omega : 120 ≤ (l.sp-8).toNat)
  change (l.sp-8-120).toNat = _ at bottom
  omega

theorem MemoryPre.push {cm πm m l} (p : MemoryPre cm πm m l) : Writable cm m (l.sp-8) 8 := by
  obtain ⟨slot,bottom⟩ := offsets p
  have low := p.bottom
  apply p.stackW.sub <;> omega

private theorem descriptorWord {cm πm m l} (p : MemoryPre cm πm m l) {base : BitVec 64}
    (read : Readable m base 16) (apart : NumDisjoint (base,16) (l.bottom,128))
    (off : Nat) (bound : off+8 ≤ 16) (pc : BitVec 64) :
    memLoad (memStore m (l.sp-8) pc) (base+BitVec.ofNat 64 off) 64 =
      memLoad m (base+BitVec.ofNat 64 off) 64 := by
  have fits : Fits off 8 16 := ⟨by decide,bound⟩
  have addr := toNat_add_ofNat read.1 (by omega : off < 16)
  have low := p.bottom
  obtain ⟨slot,bottom⟩ := offsets p
  apply memLoad_memStore_apart_kernel m pc (fits.read read).1
  apply p.injective.apart (fits.read read).1 p.push.1
  change base.toNat+16 ≤ l.bottom.toNat ∨ l.bottom.toNat+128 ≤ base.toNat at apart
  change (base+BitVec.ofNat 64 off).toNat+8 ≤ (l.sp-8).toNat ∨ (l.sp-8).toNat+8 ≤ (base+BitVec.ofNat 64 off).toNat
  omega

def Matrix.activation (l : Matrix) (a : Regs) (m : KernelData) : Matmul.Activation :=
  ⟨⟨a,m⟩,l.f,l.layer,l.file,l.q,l.scale⟩

/-- Establish the complete matmul contract in the memory actually passed to the callee. -/
theorem prepare {cm πm m l a} {pc : BitVec 64} (p : MemoryPre cm πm m l) (args : Arguments l a)
    (mx : MxcsrMasked a) (user : pc.toNat < Memory.userLimit) :
    Matmul.Pre cm πm (l.activation a (memStore m (l.sp-8) pc)) := by
  let pushed := memStore m (l.sp-8) pc
  let c := l.activation a pushed
  have push : KeptBytes m pushed [(l.sp-8,8)] := KeptBytes.store ..
  have ret : c.call.rsp = l.sp-8 := args.sp
  have base : c.slot 120 = l.bottom := congrArg (· - (120 : BitVec 64)) ret
  have out : c.out = l.out := args.dst
  have buffers : c.buffers = l.buffers := by
    simp only [Matmul.Activation.buffers,Matrix.buffers,Matmul.Activation.slot,c,Matrix.activation,Call.rsp,args.sp,args.input,args.weight]
    rfl
  have slots := offsets p
  have low := p.bottom
  have retRead : Readable m (l.sp-8) 8 := by apply p.stackR.sub <;> omega
  have retWord : c.call.ret = pc := by
    unfold Call.ret; rw [ret]
    exact memLoad_memStore_kernel cm m (l.sp-8) (by decide) (by decide) pc p.push
  change Matmul.Pre cm πm c
  refine ⟨⟨ret ▸ push.readable retRead,retWord ▸ user⟩,mx,args.cols,args.rows,p.layer,
    by rw [ret]; omega,base ▸ push.readable p.stackR,?_,push.readable p.file,push.readable p.q,
    push.readable p.scale,out ▸ push.writable p.dst,?_,?_,?_,?_,?_,?_,push.readable p.gsR,?_,?_,?_,?_,?_,
    p.injective.of_space push.space⟩
  · rw [base]; apply push.writable; apply p.stackW.sub <;> omega
  · rw [buffers]; exact push.readable p.input
  · rw [buffers]; exact push.readable p.weight
  · rw [buffers]
    have unchanged : memLoad pushed l.inputDesc 64 = memLoad m l.inputDesc 64 := by
      simpa [pushed] using descriptorWord p p.input p.inputStack 0 (by decide) pc
    exact unchanged.trans p.inputPtr
  · rw [buffers]; exact (descriptorWord p p.input p.inputStack 8 (by decide) pc).trans p.inputScale
  · rw [buffers]
    have unchanged : memLoad pushed l.weightDesc 64 = memLoad m l.weightDesc 64 := by
      simpa [pushed] using descriptorWord p p.weight p.weightStack 0 (by decide) pc
    exact unchanged.trans p.weightPtr
  · rw [buffers]; exact (descriptorWord p p.weight p.weightStack 8 (by decide) pc).trans p.weightScale
  · apply Eq.trans _ p.gs
    apply memLoad_memStore_apart_kernel m pc p.gsR.1
    apply p.injective.apart p.gsR.1 p.push.1
    have sep := p.gsStack
    unfold NumDisjoint at sep ⊢; dsimp only at sep ⊢; omega
  · rw [base]
    have sep := p.gsStack
    unfold NumDisjoint at sep ⊢; dsimp only at sep ⊢; omega
  · rw [base,out]; exact p.outStack
  all_goals
    intro w hw
    simp only [Matmul.Activation.footprint,List.mem_cons,List.not_mem_nil,or_false,base,out] at hw
    rw [buffers]
    rcases hw with rfl | rfl
    · first | (have sep := p.inputStack; change NumDisjoint (l.inputDesc,16) (l.bottom,120))
            | (have sep := p.weightStack; change NumDisjoint (l.weightDesc,16) (l.bottom,120))
      unfold NumDisjoint at sep ⊢; dsimp only at sep ⊢; omega
    · first | exact p.inputOut | exact p.weightOut

end ProvableZdr.Llama2c.Compute.Forward.Projection
