import ProvableZdr.Llama2c.Compute.Forward.Run.Layers
import ProvableZdr.Llama2c.Compute.Forward.ReturnLayer
import ProvableZdr.Llama2c.Compute.Contracts

namespace ProvableZdr.Llama2c.Compute.Forward.Run
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Projection (Outside)
set_option maxRecDepth 18000

structure Activation where
  call : Call
  pos : Nat
  token : Nat
  arrays : Arrays
  writable : List Range

def logits (c : Call) := memLoad c.mem (Entry.model c+240) 64

structure FinalInput (c : Call) (v : Regs) (m : KernelData) (b : Arrays) (W : List Range) : Prop where
  norm : RMSNorm.Final.Space v m
  classifier : Quantization.ClassifierSpace v m c b.file b.q b.s
  protect : Quantization.Protected v m b.file b.q b.s (RMSNorm.Final.writes (word v 4) (word v 14))
  cover : Contained (RMSNorm.Final.writes (word v 4) (word v 14) ++
    (Quantization.classifierWrites v m b.q b.s ++ (Quantization.classifierMatrix v m b.file b.q b.s).writes)) W

/-- Caller-side memory and release geometry for the complete forward call. -/
structure Pre (a : Activation) : Prop where
  entry : Entry.CopyInput a.call a.pos a.token
  position : a.pos<512
  control : Rope.Powf.DefaultControl a.call.args
  stackApart : Outside (Entry.sp a.call,368) (Entry.copyWrites a.call)
  modelApart : Outside (Entry.model a.call,264) (Entry.writes a.call a.pos)
  entryWrites : Contained (Entry.writes a.call a.pos) a.writable
  rows : LayersInput a.call a.pos a.arrays a.writable
  finalLayout : ∀ v m, Shape a.call a.pos 32 v m a.writable → FinalInput a.call v m a.arrays a.writable
  output : Readable a.call.mem (logits a.call) 128000

def spec : FnSpec KernelData where
  Ctx := Activation
  pre a v m := a.call.Holds v m ∧ Pre a
  post a o := a.call.Returns o ∧ word o.values 0=logits a.call ∧ Readable o.store (logits a.call) 128000 ∧
    o.values[22]=a.call.args[22] ∧ KeptBytes a.call.mem o.store a.writable

def bound (fillCost : Nat) (a : Activation) := 65638+32*perLayer fillCost a.pos+262872465

/-- Observe the normal return through a single caller frame to apply the
    image's DF certificate to the output registers. -/
theorem returnedDF {img : Image KernelData} (cert : Basic.Direction.ImagePasses img) {f F b body v m B o}
    (fn : img.func f=some F) (block : F.blocks b=some body)
    (run : ExecWithin img B ⟨f,b,0,⟨(v : Regs),body,m⟩,[]⟩ o) : o.values[22]=v[22] := by
  obtain ⟨k,u,_,steps,ret⟩ := run.under rfl [.call f b none]
  rw [Thread.ret_call_of_accepts (by rfl : Frame.accepts none o.tag=true),
    Thread.enter_of_blocks fn block] at ret
  exact Basic.Direction.steps cert fn block (fuel := k+1) ⟨_,Nat.le_refl _,steps.trans (.succ ret (.zero _))⟩

/-- Execute forward from the hardware call through the final classifier
    return. All per-layer layout checks refer to the same initial call. -/
theorem within {cost : Nat} (fill : SatisfiesWithin Img.image "memset" (WeightedSum.Clear.spec Img.code) (fun _ => cost)) :
    SatisfiesWithin Img.image "forward" spec (bound cost) := by
  rintro a _ _ ⟨⟨rfl,rfl⟩,p⟩
  have away : Outside (Entry.model a.call,264) (Entry.copyWrites a.call) := by
    intro z hz; exact p.modelApart z (by simp only [Entry.writes,List.mem_append]; exact Or.inl (Or.inr hz))
  obtain ⟨v,m,entry,r,ew⟩ := Entry.run p.entry p.position p.stackApart away p.control
  have mem := Memory.atEntry p.entry r ew p.entryWrites p.modelApart
  have k : QKV.model v m=Entry.model a.call := modelAt mem r.registers.sp
  have weights : AttentionNorm.LayerWeights v m 0 := by
    refine ⟨?_,r.registers.index,r.registers.displacement⟩
    rw [k]; exact r.registers.weights.trans (mem.fields 48 64 ⟨by decide,by decide⟩).symm
  obtain ⟨w,n,loop,last⟩ := layers fill p.rows p.entry.config p.entry.injective p.control
    ⟨Registers.atEntry r.registers,mem⟩ weights (r.locals (p.entry.config.stack.ofSpace ew.space)).layer32
  have end_ := p.finalLayout w n last
  obtain ⟨o,finish,abi,result,ef⟩ := returnFromFinalLayer end_.norm end_.classifier end_.protect last.regs.bound
    (Rope.maskedControl ((congrArg Prod.snd last.regs.controls).trans p.control)) last.regs.controls
  have addr : Projection.Classifier.transformer w n=Entry.model a.call := modelAt last.memory last.regs.sp
  change word o.values 0=memLoad n (Projection.Classifier.transformer w n+240) 64 at result
  rw [addr] at result
  have path := (entry.trans loop).exec finish
  have frame := last.memory.frame.absorb ef end_.cover
  refine ⟨_,o,?_,path,abi,result.trans (last.memory.fields 240 64 ⟨by decide,by decide⟩),frame.readable p.output,?_,frame⟩
  · rw [Thread.enterFn_of_func RMSNorm.Root.lookup,Thread.enter_of_func RMSNorm.Root.lookup]; rfl
  · exact returnedDF Basic.Direction.frozen RMSNorm.Root.lookup (b:=0) (body:=b0 Img.place_forward) rfl path

/-- Install the three linked compute contracts in the per-symbol table. -/
noncomputable def specs (cost : Nat) (rest : Sym → PureSpec) : Sym → PureSpec :=
  Compute.specs (fun f => if f="forward" then ⟨spec,bound cost⟩ else rest f)

theorem contracts {cost : Nat} (fill : SatisfiesWithin Img.image "memset" (WeightedSum.Clear.spec Img.code) (fun _ => cost))
    (rest : Sym → PureSpec) : ∀ f∈["quantize","matmul","forward"], (specs cost rest f).holds Img.image f :=
  Compute.contracts _ (show (if "forward"="forward" then (⟨spec,bound cost⟩ : PureSpec) else rest "forward").holds Img.image "forward" from within fill)

end ProvableZdr.Llama2c.Compute.Forward.Run
