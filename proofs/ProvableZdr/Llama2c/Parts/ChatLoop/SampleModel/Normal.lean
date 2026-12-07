import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.Call
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.Greedy

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c.ChatLoop Llama2c.ChatLoop.ForwardSite Compute.Forward Img.Fn.chat Parts.Chat
open Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 18000

theorem sampleChecked {s v m b W tid x} (p : Input s v m b W)
    (ag : Agrees Img.instrs.lifting x) (start : Running x tid ((block s v m).withStack mainCaller))
    (apart : Basic.Space.FilesApart m) :
    ∃ w store n, Walk n ((block s v m).withStack mainCaller)
      ((s.atPhase .finish Img.place_chat w store).withStack mainCaller) ∧
      Sampled s v w m ∧ KeptBytes m store ([(word v 4-8,8)]++W) := by
  let a := activation s v m b W
  let c := call s v m
  have ready : Run.spec.pre a c.args c.mem := ⟨⟨rfl,rfl⟩,p.forward⟩
  obtain ⟨t,o,enter,⟨k,u,_,inner,done_⟩,post⟩ :=
    Compute.Forward.WeightedSum.Fill.forward a c.args c.mem ready
  obtain ⟨n,_,front,endLabels,endBody⟩ := forwardPrefix p.model p.push enter inner ag start apart
  obtain ⟨abi,result,output,dir,kept⟩ := post
  change c.Returns o at abi
  change KeptBytes c.mem o.store W at kept
  have pcEq : c.ret=pc s := returnWord p.push
  have accepted : Frame.accepts (some ⟨64,pc s⟩) o.tag=true := by rw [abi.1,pcEq]; simp
  have target : (ir Img.place_chat).blocks (s.label .temperature)=some (s.body .temperature Img.place_chat) := by cases s <;> rfl
  have enters : Thread.enter Img.image "chat" (s.label .temperature) o.values o.store []=some (s.atPhase .temperature Img.place_chat o.values o.store) :=
    Thread.enter_of_blocks lookup target ..
  let stack := forwardFrames s ++ mainCaller
  obtain ⟨empty,returns⟩ := step_done_withStack done_ stack
  have pop : (u.withStack (u.stack ++ stack)).step Img.image =
      .next ((s.atPhase .temperature Img.place_chat o.values o.store).withStack mainCaller) := by
    rw [empty,List.nil_append,returns]
    change Thread.ret Img.image (.call "chat" (s.label .temperature) (some ⟨64,pc s⟩) :: mainCaller) o = _
    rw [Thread.ret_call_of_accepts accepted,Thread.enter_stack (stack := []) mainCaller,enters]
    rfl
  have back := front.trans (Walk.step endLabels endBody pop (.done _))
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
  obtain ⟨w,run,idx,regs⟩ := sampledWalk s o.values (sam.symm ▸ temp) (sam.symm ▸ tempR) (sam.symm ▸ voc) (sam.symm ▸ vocR) (result.symm ▸ output) mx
  obtain ⟨_,eq⟩ := frame.eq
  have sep : Basic.Space.FilesApart o.store := by
    unfold Basic.Space.FilesApart
    rw [frame.space,eq]
    exact apart
  obtain ⟨j,hj,greedy⟩ := run sep
  have direction := Basic.Direction.steps Basic.Direction.frozen lookup target (run.steps sep)
  have total := back.trans greedy
  have returned : word o.values 4=word v 4 := by rw [abi.2.1,ForwardSite.stack]; exact BitVec.sub_add_cancel ..
  have bx : word c.args 3=word v 3 := by cases s <;> rfl
  have r12 : word c.args 12=word v 12 := by cases s <;> rfl
  have kept15 : word c.args 15=word v 15 := by cases s <;> rfl
  have previous (site : s=.subsequent) : word w 15=word v 15 :=
    (congrArg (Value.get 64) (regs.previous site)).trans (abi.2.2.2.2.2.2.2.1.trans kept15)
  refine ⟨w,o.store,_,total,⟨idx,previous,(congrArg (Value.get 64) regs.sp).trans returned,(congrArg (Value.get 64) regs.r13).trans sam,
    (congrArg (Value.get 64) regs.bp).trans abi.2.2.2.1,(congrArg (Value.get 64) regs.r14).trans abi.2.2.2.2.2.2.1,
    (congrArg (Value.get 64) regs.bx).trans (abi.2.2.1.trans bx),(congrArg (Value.get 64) regs.r12).trans (abi.2.2.2.2.1.trans r12),
    regs.controls.trans (abi.2.2.2.2.2.2.2.2.trans controls),direction.trans (dir.trans df)⟩,frame⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
