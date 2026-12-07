import ProvableZdr.Llama2c.RunState.Machine.Machine

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Mallocng Llama2c.Main

set_option maxRecDepth 14000
set_option maxHeartbeats 600000

private theorem savedFs {v w : Regs} (ctrl : savedControls w = savedControls v) :
    word w 53 = word v 53 := congrArg Prod.fst ctrl

private theorem capturedGpr (s : KernelState) (r : X86.Syntax.Reg) :
    reg s r = word (callAt s).args r.fin.val (by have := r.fin.isLt;unfold Reg.count;omega) :=
  (argsOf_get64 (Machine.ThreadContext.capture s) r.fin.val r.fin.isLt).symm

/-- Observe the actual main continuation after the native return. The frame base
    is recovered from the popped stack and the callee-saved machine registers. -/
theorem liveReturn {l : Launch} {H : HeapState} {s : KernelState} {x : LinuxUserProofs.VM.State Img.image} {o : Out} (old : BuildTokenizerSampler.MainLocals l H s (reg s .rsp+8))
    (abi : (callAt s).Returns o) (df : o.values[22].get 1=0)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (LegPlans.Site.transformer.back o [])) :
    let t := x.machine
    reg t .rsp=reg s .rsp+8 ∧ reg t .rbx=reg s .rsp+8+80 ∧ reg t .r12=512 ∧
      reg t .r13=1 ∧ reg t .r14=0x3f66666600000000 ∧
      word (argsOf (Machine.ThreadContext.capture t)) 53=0x418078 ∧
      (argsOf (Machine.ThreadContext.capture t))[22].get 1=0 ∧ t.RIP=Cut.transformerBack.pc ∧ t.external=o.store := by
  intro t
  obtain ⟨regs,pc,store⟩ := mainAfterState (x:=x) (o:=o) (tid:=l.tid) ag run
  obtain ⟨_,sp,rbx,_,r12,r13,r14,_,controls⟩ := abi
  have w (i : Nat) (hi : i < Reg.count) (member : i ∈ ([3,4,12,13,14,22,39,53] : List Nat)) :
      word (argsOf (Machine.ThreadContext.capture t)) i hi = word o.values i hi :=
    congrArg (Value.get 64) (regs i hi member)
  have base : (callAt s).rsp=reg s .rsp := by simp only [callAt,Call.rsp,word,argsOf_get]; rfl
  have fs := savedFs (v := (callAt s).args) (w := o.values) controls
  refine ⟨?_,?_,?_,?_,?_,(w 53 (by decide) (by decide)).trans (fs.trans old.fs),
    (congrArg (Value.get 1) (regs 22 (by decide) (by decide))).trans df,pc,store⟩
  · calc
      reg t .rsp = word (callAt t).args 4 := capturedGpr t .rsp
      _ = word o.values 4 := w 4 (by decide) (by decide)
      _ = (callAt s).rsp + 8 := sp
      _ = reg s .rsp + 8 := congrArg (fun a : BitVec 64 => a + 8) base
  · calc
      reg t .rbx = word (callAt t).args 3 := capturedGpr t .rbx
      _ = word o.values 3 := w 3 (by decide) (by decide)
      _ = word (callAt s).args 3 := rbx
      _ = reg s .rbx := (capturedGpr s .rbx).symm
      _ = _ := old.transformer
  · calc
      reg t .r12 = word (callAt t).args 12 := capturedGpr t .r12
      _ = word o.values 12 := w 12 (by decide) (by decide)
      _ = word (callAt s).args 12 := r12
      _ = reg s .r12 := (capturedGpr s .r12).symm
      _ = _ := old.steps
  · calc
      reg t .r13 = word (callAt t).args 13 := capturedGpr t .r13
      _ = word o.values 13 := w 13 (by decide) (by decide)
      _ = word (callAt s).args 13 := r13
      _ = reg s .r13 := (capturedGpr s .r13).symm
      _ = _ := old.seed
  · calc
      reg t .r14 = word (callAt t).args 14 := capturedGpr t .r14
      _ = word o.values 14 := w 14 (by decide) (by decide)
      _ = word (callAt s).args 14 := r14
      _ = reg s .r14 := (capturedGpr s .r14).symm
      _ = _ := old.options

theorem liveReturnMxcsr {l : Launch} {s : KernelState} {x : LinuxUserProofs.VM.State Img.image} {o : Out}
    (old : MxcsrDefault s) (abi : (callAt s).Returns o)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (LegPlans.Site.transformer.back o [])) :
    MxcsrDefault x.machine := by
  obtain ⟨regs, _, _⟩ := mainAfterState (x := x) (o := o) (tid := l.tid) ag run
  exact MxcsrDefault.of_savedControls abi.2.2.2.2.2.2.2.2 (regs 39 (by decide) (by decide)) old

end ProvableZdr.Llama2c.RunState.Machine
