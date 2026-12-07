import ProvableZdr.Llama2c.Compute.Quantize.Frozen
import ProvableZdr.Llama2c.Compute.Forward.Projection.Preserve

namespace ProvableZdr.Llama2c.Compute.Forward.Quantization
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Projection (Outside)

structure Layout where
  sp : BitVec 64
  input : BitVec 64
  descriptor : BitVec 64
  q : BitVec 64
  scales : BitVec 64
  n : Nat

def Layout.bottom (l : Layout) := l.sp-8-84

def Layout.buffers (l : Layout) : Quantize.Buffers :=
  ⟨l.input,l.descriptor,l.q,l.scales,l.sp-8-72,l.n⟩

def Layout.writes (l : Layout) : List Range :=
  [(l.bottom,84),(l.q,l.n),(l.scales,4*(l.n/64))]

structure Space (cm : CodeMap) (π : Placement) (m : KernelData) (l : Layout) : Prop where
  body : Quantize.MemoryPre cm π m l.buffers
  constants : Quantize.Constants π m
  low : 92 ≤ l.sp.toNat
  stackR : Readable m l.bottom 92
  stackW : Writable cm m l.bottom 92
  descriptorApart : NumDisjoint (l.descriptor,16) (l.bottom,84)
  groupApart : NumDisjoint (Quantize.groupSize π,4) (l.bottom,84)
  qApart : NumDisjoint (l.bottom,92) (l.q,l.n)
  scalesApart : NumDisjoint (l.bottom,92) (l.scales,4*(l.n/64))

private theorem offsets {cm π m l} (s : Space cm π m l) :
    (l.sp-8).toNat = l.sp.toNat-8 ∧ l.bottom.toNat = l.sp.toNat-92 := by
  have low := s.low
  have ret := rsp_sub_toNat (a := l.sp) (by omega : 8 ≤ l.sp.toNat)
  change (l.sp-8).toNat = l.sp.toNat-8 at ret
  have base := rsp_sub_toNat (a := l.sp-8) (by omega : 84 ≤ (l.sp-8).toNat)
  change l.bottom.toNat = (l.sp-8).toNat-84 at base
  exact ⟨ret,by omega⟩

theorem Space.push {cm π m l} (s : Space cm π m l) : Writable cm m (l.sp-8) 8 := by
  obtain ⟨ret,base⟩ := offsets s
  have low := s.low
  apply s.stackW.sub <;> omega

structure Arguments (a : Regs) (l : Layout) : Prop where
  sp : word a 4 = l.sp-8
  input : word a 6 = l.input
  descriptor : word a 7 = l.descriptor
  size : (word a 2).setWidth 32 = BitVec.ofNat 32 l.n

def Layout.activation (l : Layout) (a : Regs) (m : KernelData) : Quantize.Activation := ⟨⟨a,m⟩,l.n,l.q,l.scales⟩

/-- Preserve all quantize preconditions across an earlier compute phase.
    Its writes may update the scalar input, Q8 values or scales. -/
theorem Space.after {cm π m k l writes} (s : Space cm π m l) (frame : KeptBytes m k writes)
    (desc : Outside (l.descriptor,16) writes) (gs : Outside (Quantize.groupSize π,4) writes) : Space cm π k l := by
  have pre := s.body
  have ro := pre.rounding
  have memPre : Quantize.MemoryPre cm π k l.buffers := by
    refine ⟨pre.dimension,pre.stackLo,frame.readable pre.stackRead,frame.writable pre.stackWrite,
      frame.readable pre.input,frame.writable pre.q,frame.writable pre.scales,frame.readable pre.descriptor,
      ?_,?_,frame.readable pre.gsRead,?_,pre.descSep,pre.gsSep,pre.qStack,pre.scaleStack,
      pre.injective.of_space frame.space,⟨frame.readable ro.at0,frame.readable ro.at1,frame.readable ro.at2,
      frame.readable ro.at3,ro.align3,frame.readable ro.at4,frame.readable ro.at5,frame.readable ro.at6,ro.align6⟩,pre.continuation⟩
    · have field := desc.field frame pre.injective pre.descriptor (bits := 64) (off := 0) ⟨by decide,by decide⟩
      have ptr : memLoad k l.descriptor 64 = memLoad m l.descriptor 64 := by simpa using field
      exact ptr.trans pre.qPtr
    · exact (desc.field frame pre.injective pre.descriptor (bits := 64) (off := 8) ⟨by decide,by decide⟩).trans pre.scalesPtr
    · exact (frame.load_disj (a := Quantize.groupSize π) (n := 32) pre.injective pre.gsRead.1 gs).trans pre.gs
  exact ⟨memPre,⟨frame.readable s.constants.mask,s.constants.aligned,frame.readable s.constants.divisor⟩,
    s.low,frame.readable s.stackR,frame.writable s.stackW,s.descriptorApart,s.groupApart,s.qApart,s.scalesApart⟩

/-- Construct quantize's callee precondition in the pushed memory. The caller
    frame accounts for its own spills and the return address. Only the two
    descriptor words and GS need value preservation across those stores. -/
theorem Space.prepare {cm π m k l a writes pc} (s : Space cm π m l) (args : Arguments a l)
    (frame : KeptBytes m k writes) (desc : Outside (l.descriptor,16) writes)
    (gs : Outside (Quantize.groupSize π,4) writes) (mx : MxcsrMasked a)
    (ret : memLoad k (l.sp-8) 64 = pc) (user : pc.toNat < Memory.userLimit) :
    Quantize.Pre cm π (l.activation a k) := by
  let c := l.activation a k
  have sp : c.call.rsp = l.sp-8 := args.sp
  have base : c.slot 84 = l.bottom := congrArg (· - (84 : BitVec 64)) sp
  have buffers : c.buffers = l.buffers := by
    simp only [Quantize.Activation.buffers,Layout.buffers,Quantize.Activation.slot,c,Layout.activation,Call.rsp,
      args.sp,args.input,args.descriptor]
    rfl
  obtain ⟨retNat,baseNat⟩ := offsets s
  have low := s.low
  have retR : Readable m (l.sp-8) 8 := by apply s.stackR.sub <;> omega
  have width : Writable cm m l.bottom 84 := by apply s.stackW.sub <;> omega
  have next := s.after frame desc gs
  have retPC : c.call.ret = pc := by unfold Call.ret; rw [sp]; exact ret
  change Quantize.Pre cm π c
  refine ⟨buffers ▸ next.body,next.constants,
    args.size,mx,⟨sp ▸ frame.readable retR,retPC ▸ user⟩,by rw [sp]; omega,base ▸ frame.readable s.stackR,
    base ▸ frame.writable width,?_,base ▸ s.groupApart,base ▸ s.qApart,base ▸ s.scalesApart⟩
  rw [buffers,base]
  exact s.descriptorApart

end ProvableZdr.Llama2c.Compute.Forward.Quantization
