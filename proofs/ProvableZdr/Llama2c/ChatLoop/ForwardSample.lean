import ProvableZdr.Llama2c.ChatLoop.ForwardSite
import ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill.Contract

namespace ProvableZdr.Llama2c.ChatLoop.ForwardSite
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open Compute.Forward
open Compute.Greedy (Site)
set_option maxRecDepth 14000

structure Input (s : Site) (v : Regs) (m : KernelData) (b : Run.Arrays) (W : List Range) : Prop where
  model : Readable m (word v 4+24) 8
  push : Writable Img.code m (word v 4-8) 8
  forward : Run.Pre (activation s v m b W)
  memory : Readable m (word v 13) 20
  temperature : memLoad m (word v 13+16) 32=0
  vocabulary : memLoad m (word v 13) 32=32000
  separate : Compute.Forward.Projection.Outside (word v 13,20) ([(word v 4-8,8)]++W)

noncomputable def budget (s : Site) (v : Regs) (m : KernelData) (b : Run.Arrays) (W : List Range) :=
  9+Run.bound 85 (activation s v m b W)+256004

structure Sampled (s : Site) (v w : Regs) (m : KernelData) : Prop where
  token : (s.index w).toNat<32000
  previous : s=.subsequent → word w 15=word v 15
  stack : word w 4=word v 4
  sampler : word w 13=word v 13
  position : word w 5=word (args s v m) 5
  eot : word w 14=word (args s v m) 14
  rbx : word w 3=word v 3
  r12 : word w 12=word v 12
  controls : savedControls w=savedControls v
  df : w[22]=v[22]

/-- At either sampling site, enter the linked forward function, return to
    the hardware continuation and scan its actual 32,000 logits. -/
theorem sample {s v m b W} (p : Input s v m b W) :
    ∃ w n, StepsLe Img.image (budget s v m b W) (block s v m) (s.atPhase .finish Img.place_chat w n) ∧
      Sampled s v w m ∧ KeptBytes m n ([(word v 4-8,8)]++W) := by
  let a := activation s v m b W
  let c := call s v m
  have ready : Run.spec.pre a c.args c.mem := ⟨⟨rfl,rfl⟩,p.forward⟩
  obtain ⟨o,post,back⟩ := StepsLe.call (c:=a) Compute.Forward.WeightedSum.Fill.forward lookup (setup s p.model p.push) ready
  obtain ⟨abi,result,output,dir,kept⟩ := post
  change c.Returns o at abi
  change KeptBytes c.mem o.store W at kept
  have pcEq : c.ret=pc s := returnWord p.push
  have accepted : Frame.accepts (some ⟨64,pc s⟩) o.tag=true := by rw [abi.1,pcEq]; simp
  have target : (ir Img.place_chat).blocks (s.label .temperature)=some (s.body .temperature Img.place_chat) := by cases s <;> rfl
  have enters : Thread.enter Img.image "chat" (s.label .temperature) o.values o.store []=some (s.atPhase .temperature Img.place_chat o.values o.store) :=
    Thread.enter_of_blocks lookup target ..
  have callSteps := back _ accepted enters
  have pushed : KeptBytes m c.mem [(word v 4-8,8)] := KeptBytes.store ..
  have frame := pushed.trans kept
  have memMap : AllInjective m := (p.forward.entry.injective.of_space pushed.space.symm)
  have sam : word o.values 13=word v 13 := abi.2.2.2.2.2.1.trans sampler
  have temp := (p.separate.field frame memMap p.memory (⟨by decide,by decide⟩ : Compute.Forward.Fits 16 4 20) (bits:=32)).trans p.temperature
  have voc : memLoad o.store (word v 13) 32=32000 := by
    simpa using (p.separate.field frame memMap p.memory (⟨by decide,by decide⟩ : Compute.Forward.Fits 0 4 20) (bits:=32)).trans (by simpa using p.vocabulary)
  have tempR := frame.readable ((⟨by decide,by decide⟩ : Compute.Forward.Fits 16 4 20).read p.memory)
  have vocR : Readable o.store (word v 13) 4 := by simpa using frame.readable ((⟨by decide,by decide⟩ : Compute.Forward.Fits 0 4 20).read p.memory)
  have mx := abi.2.2.masked (Compute.Forward.Rope.maskedControl p.forward.control)
  obtain ⟨w,run,idx,regs⟩ := Compute.Greedy.sampleFrame s o.values (sam.symm ▸ temp) (sam.symm ▸ tempR) (sam.symm ▸ voc) (sam.symm ▸ vocR) (result.symm ▸ output) mx
  have direction := Basic.Direction.steps Basic.Direction.frozen lookup target run
  have total := callSteps.trans run
  have cost : max 1 (counts (label s)).length≤8 := by cases s <;> decide
  have returned : word o.values 4=word v 4 := by rw [abi.2.1,stack]; exact BitVec.sub_add_cancel ..
  have bx : word c.args 3=word v 3 := by cases s <;> rfl
  have r12 : word c.args 12=word v 12 := by cases s <;> rfl
  have kept15 : word c.args 15=word v 15 := by cases s <;> rfl
  have previous (site : s=.subsequent) : word w 15=word v 15 :=
    (congrArg (Value.get 64) (regs.previous site)).trans (abi.2.2.2.2.2.2.2.1.trans kept15)
  refine ⟨w,o.store,total.mono ?_,⟨idx,previous,(congrArg (Value.get 64) regs.sp).trans returned,(congrArg (Value.get 64) regs.r13).trans sam,
    (congrArg (Value.get 64) regs.bp).trans abi.2.2.2.1,(congrArg (Value.get 64) regs.r14).trans abi.2.2.2.2.2.2.1,
    (congrArg (Value.get 64) regs.bx).trans (abi.2.2.1.trans bx),(congrArg (Value.get 64) regs.r12).trans (abi.2.2.2.2.1.trans r12),
    regs.controls.trans (abi.2.2.2.2.2.2.2.2.trans controls),direction.trans (dir.trans df)⟩,frame⟩
  change max 1 ((counts (label s)).length-0)+(Run.bound 85 a+1)+256004≤9+Run.bound 85 a+256004
  omega

end ProvableZdr.Llama2c.ChatLoop.ForwardSite
