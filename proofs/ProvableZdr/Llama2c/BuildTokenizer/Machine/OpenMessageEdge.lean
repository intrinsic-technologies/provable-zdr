import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenMessage
import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticCall

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img

/-- A completed vfprintf returns through fprintf to the build_tokenizer CALL
    at 0x404525. That CALL reuses the original fprintf return-address slot. -/
theorem openMessageExitEdge {p vf : Call} {result} (outer : Build.Frames)
    (entry : Print.Entry p) (past : Print.Arrived p true vf) (pc : p.ret=0x404525)
    (abi : vf.Returns result) (rd : Readable result.store p.rsp 8)
    (saved : memLoad result.store p.rsp 64=p.ret) (wr : Writable code result.store p.rsp 8) :
    ∃ u out args target, Thread.ret image (Print.frames true (Build.frames 25 0x404525 outer)) result=.next u ∧
      p.Returns out ∧ out.store=result.store ∧ word out.values 0=word result.values 0 ∧ word args 7=1 ∧ word args 4=p.rsp ∧
      RegistersKeptBut [4,7] out.values args ∧
      Thread.enterFn image "exit" args (Build.pushed out.values out.store Build.Failure.openFile.guard)
        (Build.frames 26 Build.Failure.openFile.guard outer)=some target ∧ StepsLe image 5 u target := by
  obtain ⟨u,out,pop,returned,value,store,epilogue⟩ := openMessageReturn outer entry past abi pc rd saved
  have reuse : Build.slot out.values=p.rsp := by
    unfold Build.slot; rw [returned.2.1]; bv_omega
  obtain ⟨args,target,entered,edge,status,stack,kept⟩ :=
    diagnosticExitCall .openFile out.values out.store outer (reuse ▸ store ▸ wr)
  exact ⟨u,out,args,target,pop,returned,store,value,status,stack.trans reuse,kept,entered,epilogue.trans edge⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
