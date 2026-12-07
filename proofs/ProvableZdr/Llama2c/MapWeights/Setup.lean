import ProvableZdr.Llama2c.MapWeights.MapperSteps
import ProvableZdr.Llama2c.MapWeights.Table

namespace ProvableZdr.Llama2c.MapWeights.Family
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Img.Fn.memory_map_weights
set_option maxRecDepth 16000

def setupLabel : Family → Nat
  | .query => 10
  | .key => 13
  | .value => 16
  | .attentionOut => 19
  | .gate => 22
  | .down => 25
  | .up => 28
noncomputable def setupBody : Family → Body KernelData
  | .query => b10 π
  | .key => b13 π
  | .value => b16 π
  | .attentionOut => b19 π
  | .gate => b22 π
  | .down => b25 π
  | .up => b28 π

def source (f : Family) (v : Regs) (m : KernelData) := match f with
  | .query | .key | .value | .attentionOut => word v 14
  | .gate => memLoad m (word v 4+16) 64
  | .down | .up => memLoad m (word v 4) 64

def sourceCount (f : Family) (v : Regs) (m : KernelData) := match f with
  | .query => word v 6 | .attentionOut => memLoad m (word v 4+56) 64 | _ => word v 15

def sizeInfo (f : Family) (v : Regs) (m : KernelData) : Prop := match f with
  | .query | .key | .gate => (word v 5).setWidth 32=64
  | .value => memLoad m (word v 4+56) 64=BitVec.ofNat 64 f.weight.tensorBytes
  | .attentionOut => memLoad m (word v 4+16) 64=BitVec.ofNat 64 f.weight.tensorBytes
  | .down | .up => word v 14=BitVec.ofNat 64 f.weight.tensorBytes

def reads : Family → List Nat
  | .query => [] | .key => [64,56] | .value => [16,72,56,64] | .attentionOut => [56,16]
  | .gate => [16] | .down | .up => [0]

def result (f : Family) (v : Regs) := match f with | .query => word v 7 | _ => word v 0

/-- Concrete input registers and reloadable spills before the loop prologue.
    Three families compute the tensor byte stride with signed division by GS. -/
structure Seed (f : Family) (v : Regs) (m : KernelData) (desc map : BitVec 64) : Prop where
  desc : f.result v=desc
  bytes : word v 3=512
  freq : source f v m=qAddr map f.weight 0
  count : sourceCount f v m=BitVec.ofNat 64 f.weight.values
  scale : sizeInfo f v m
  read : ∀ n∈reads f, Readable m (word v 4+BitVec.ofNat 64 n) 8

private theorem divOK (f : Family) :
    let n := BitVec.ofNat 32 f.weight.values
    IdivDefined (cwdSpec n++n) 64 := by cases f <;> decide

private theorem strideOK (f : Family) :
    let n := BitVec.ofNat 32 f.weight.values
    BitVec.ofNat 64 f.weight.values + (cbwSpec 64 (idivResult (cwdSpec n++n) 64).fst <<< 2) =
      BitVec.ofNat 64 f.weight.tensorBytes := by cases f <;> decide

def scaleStride (n : BitVec 64) (gs : BitVec 64) : BitVec 64 :=
  cbwSpec 64 (idivResult (cwdSpec (n.setWidth 32) ++ n.setWidth 32) (gs.setWidth 32)).fst <<< 2

def loopCount (f : Family) (v : Regs) (m : KernelData) := match f with
  | .key | .gate => ((word v 15).setWidth 32).signExtend 64
  | _ => sourceCount f v m

def loopStride (f : Family) (v : Regs) (m : KernelData) := match f with
  | .query | .key | .gate => loopCount f v m+scaleStride (sourceCount f v m) (word v 5)
  | .value => memLoad m (word v 4+56) 64
  | .attentionOut => memLoad m (word v 4+16) 64
  | .down | .up => word v 14

def stop (f : Family) (v : Regs) := match f with
  | .gate | .down => f.result v+word v 3 | _ => word v 3+f.result v

def setupModified : Family → List Nat
  | .query => [0,1,2,8,10]
  | .key => [0,1,2,6,7,8,9,10,15]
  | .value => [1,2,6,7,8,9,10,11]
  | .attentionOut => [2,6,7,8,9]
  | .gate => [0,1,2,6,7,8,14,15]
  | .down => [1,2,6,7,9]
  | .up => [1,2,3,8]

/-- Registers each setup block computes for the next calling block. -/
def extra (f : Family) (v : Regs) (m : KernelData) (w : Regs) : Prop := match f with
  | .query => True
  | .key => word w 1=word v 0 ∧ word w 6=memLoad m (word v 4+64) 64 ∧ word w 8=memLoad m (word v 4+56) 64
  | .value => word w 11=word v 0 ∧ word w 6=memLoad m (word v 4+72) 64 ∧ word w 8=memLoad m (word v 4+64) 64 ∧
      word w 10=memLoad m (word v 4+16) 64
  | .attentionOut => word w 9=word v 0
  | .gate => word w 7=word v 0 ∧ word w 6=memLoad m (word v 4+16) 64
  | .down => word w 9=word v 0 ∧ word w 6=memLoad m (word v 4) 64
  | .up => word w 8=memLoad m (word v 4) 64

structure Prepared (f : Family) (v : Regs) (m : KernelData) (w : Regs) : Prop where
  dest : f.destination w=f.result v
  quant : f.quant w=source f v m
  count : f.count w=loopCount f v m
  stride : f.stride w=loopStride f v m
  limit : f.limit w=f.stop v
  kept : RegistersKeptBut f.setupModified v w
  extra : f.extra v m w

private theorem extendOK (f : Family) :
    ((BitVec.ofNat 64 f.weight.values).setWidth 32).signExtend 64=BitVec.ofNat 64 f.weight.values := by
  cases f <;> decide

theorem Prepared.cursor {f v m w desc map} (a : Prepared f v m w) (seed : Seed f v m desc map) : Cursor f w desc map 0 := by
  obtain ⟨ptr,size,q,count,scale,_⟩ := seed
  refine ⟨?_,a.quant.trans q,?_,?_,?_⟩
  · rw [a.dest,ptr]; simp [slot]
  · rw [a.count]; cases f <;> first | exact count |
      (change (word v 15)=_ at count; unfold loopCount; rw [count]; exact extendOK _)
  · rw [a.stride]
    have ext := extendOK f
    have stride := strideOK f
    cases f <;> first | exact scale |
      (simp only [sourceCount,sizeInfo] at count scale
       simp only [loopStride,loopCount,sourceCount,scaleStride,count,scale,ext]
       exact stride)
  · rw [a.limit]
    cases f <;> (simp only [stop,result] at ptr ⊢; rw [size,ptr]; first | rfl | exact BitVec.add_comm _ _)

/-- The seven linked setups initialize the descriptor loop's exact addresses,
    byte stride and end pointer. No writes occur before the first layer. -/
theorem startWithPrefixes {f v m desc map} (seed : Seed f v m desc map) (s : Frames) :
    ∃ w, MapperSteps 16 (block f.setupLabel f.setupBody v m s) (block f.label f.body w m s) ∧
      Cursor f w desc map 0 ∧ RegistersKeptBut f.setupModified v w ∧ f.extra v m w := by
  obtain ⟨ptr,size,q,cnt,scale,rd⟩ := seed
  have go : ∃ w, (block f.setupLabel f.setupBody v m s).blockStep Img.image=.next
      (block f.label f.body w m s) ∧ Prepared f v m w := by
    have ds := divOK f
    have st := strideOK f
    cases f
    all_goals
      simp only [source,sourceCount,result,sizeInfo] at ptr q cnt scale
    case' query =>
      have h0 : IdivDefined (cwdSpec (BitVec.setWidth 32 (word v 6)) ++ BitVec.setWidth 32 (word v 6)) (BitVec.setWidth 32 (word v 5)) := by rw [cnt,scale]; exact ds
    case' key =>
      have h0 : Readable m (word v 4 + 64) 8 := by exact rd 64 (by decide)
      have h1 : Readable m (word v 4 + 56) 8 := by exact rd 56 (by decide)
      have h2 : IdivDefined (cwdSpec (BitVec.setWidth 32 (word v 15)) ++ BitVec.setWidth 32 (word v 15)) (BitVec.setWidth 32 (word v 5)) := by rw [cnt,scale]; exact ds
    case' value =>
      have h0 : Readable m (word v 4 + 16) 8 := by exact rd 16 (by decide)
      have h1 : Readable m (word v 4 + 72) 8 := by exact rd 72 (by decide)
      have h2 : Readable m (word v 4 + 56) 8 := by exact rd 56 (by decide)
      have h3 : Readable m (word v 4 + 64) 8 := by exact rd 64 (by decide)
    case' attentionOut =>
      have h0 : Readable m (word v 4 + 56) 8 := by exact rd 56 (by decide)
      have h1 : Readable m (word v 4 + 16) 8 := by exact rd 16 (by decide)
    case' gate =>
      have h0 : Readable m (word v 4 + 16) 8 := by exact rd 16 (by decide)
      have h1 : IdivDefined (cwdSpec (BitVec.setWidth 32 (word v 15)) ++ BitVec.setWidth 32 (word v 15)) (BitVec.setWidth 32 (word v 5)) := by rw [cnt,scale]; exact ds
    case' down =>
      have h0 := rd 0 (by decide)
      change Readable m (word v 4+(0 : BitVec 64)) 8 at h0
      rw [show word v 4+(0 : BitVec 64)=word v 4 from BitVec.add_zero _] at h0
    case' up =>
      have h0 := rd 0 (by decide)
      change Readable m (word v 4+(0 : BitVec 64)) 8 at h0
      rw [show word v 4+(0 : BitVec 64)=word v 4 from BitVec.add_zero _] at h0
    all_goals
      simp only [setupLabel,setupBody,body,label,block,Thread.blockStep_enter lookup]
      first | rw [b10_eval] | rw [b13_eval] | rw [b16_eval] | rw [b19_eval] | rw [b22_eval] | rw [b25_eval] | rw [b28_eval]
      try dsimp only
      repeat' first | erw [ite_eq_left h0] | erw [ite_eq_left h1] | erw [ite_eq_left h2] | erw [ite_eq_left h3]
      rw [Thread.transfer_jump_local,Thread.enter_of_func lookup]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,by simp only [setupModified]; program_kept_but,
        by first | trivial | exact ⟨rfl,rfl,rfl,rfl⟩ | exact ⟨rfl,rfl,rfl⟩ | exact ⟨rfl,rfl⟩ | rfl⟩⟩
  obtain ⟨w,step,pre⟩ := go
  exact ⟨w,MapperSteps.blockAt lookup step (by cases f <;> decide),pre.cursor ⟨ptr,size,q,cnt,scale,rd⟩,pre.kept,pre.extra⟩

theorem start {f v m desc map} (seed : Seed f v m desc map) (s : Frames) :
    ∃ w, StepsLe Img.image 16 (block f.setupLabel f.setupBody v m s) (block f.label f.body w m s) ∧
      Cursor f w desc map 0 ∧ RegistersKeptBut f.setupModified v w ∧ f.extra v m w := by
  obtain ⟨w,path,other⟩ := startWithPrefixes seed s
  exact ⟨w,path.steps,other⟩

/-- Positive release layer count and non-overlapping owned storage suffice
    for the entire setup and all thirty-two iterations. -/
theorem buildWithPrefixes {f v m desc map} (seed : Seed f v m desc map) (wr : Writable Img.image.code m desc 512)
    (inj : AllInjective m) (s : Frames) :
    ∃ w out, MapperSteps 240 (block f.setupLabel f.setupBody v m s) (block (f.label+1) f.afterBody w out s) ∧
      Cursor f w desc map 32 ∧ Descriptors out map desc f.weight 32 ∧ KeptBytes m out [(desc,512)] ∧
      RegistersKeptBut (f.setupModified++f.modified) v w ∧ ∃ w₀, f.extra v m w₀ ∧ RegistersKeptBut f.modified w₀ w := by
  obtain ⟨mid,head,cur,k1,ex⟩ := startWithPrefixes seed s
  obtain ⟨w,out,loop,last,filled,fr,k2⟩ := tableWithPrefixes cur wr inj s
  exact ⟨w,out,(head.trans loop).mono (by decide),last,filled,fr,
    fun i hi => (k2 i (fun h => hi (List.mem_append_right _ h))).trans (k1 i (fun h => hi (List.mem_append_left _ h))),
    mid,ex,k2⟩

theorem build {f v m desc map} (seed : Seed f v m desc map) (wr : Writable Img.image.code m desc 512)
    (inj : AllInjective m) (s : Frames) :
    ∃ w out, StepsLe Img.image 240 (block f.setupLabel f.setupBody v m s) (block (f.label+1) f.afterBody w out s) ∧
      Cursor f w desc map 32 ∧ Descriptors out map desc f.weight 32 ∧ KeptBytes m out [(desc,512)] ∧
      RegistersKeptBut (f.setupModified++f.modified) v w ∧ ∃ w₀, f.extra v m w₀ ∧ RegistersKeptBut f.modified w₀ w := by
  obtain ⟨w,k,path,other⟩ := buildWithPrefixes seed wr inj s
  exact ⟨w,k,path.steps,other⟩

end ProvableZdr.Llama2c.MapWeights.Family
