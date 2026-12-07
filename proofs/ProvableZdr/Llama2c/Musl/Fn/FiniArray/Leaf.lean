import ProvableZdr.Llama2c.Musl.Fn.Fini
import ProvableZdr.Llama2c.Musl.Fn.Clones

namespace ProvableZdr.Llama2c.Crt.FiniArray
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img

/-- The tail stub restores the raw registers, including RBX carrying the
    exit status. Its only store is the scratch copy of the incoming RAX. -/
theorem leaf (c : Call) (pre : initSpec.pre c c.args c.mem) :
    ∃ t o, Thread.enterFn image "_fini" c.args c.mem []=some t ∧ ExecWithin image 3 t o ∧
      o.tag=some ⟨64,c.ret⟩ ∧ o.values[4]=⟨64,c.rsp+8⟩ ∧
      VM.RegistersPreserved calleeSaved c.args o.values ∧ o.store=memStore c.mem (c.rsp-8) (word c.args 0) := by
  obtain ⟨_,⟨ra,low⟩,wr,rd,apart⟩ := pre
  let m := memStore c.mem (c.rsp-8) (word c.args 0)
  have frame : KeptBytes c.mem m [(c.rsp-8,8)] := KeptBytes.store ..
  have back : memLoad m c.rsp 64=c.ret := memLoad_memStore_apart_kernel _ _ ra.1 apart
  let t : Thread KernelData := ⟨"_fini",0,0,⟨c.args,Fn._fini.b0 place__fini,c.mem⟩,[]⟩
  have entered : Thread.enterFn image "_fini" c.args c.mem []=some t := by rw [Thread.enterFn_of_func func_fini]; rfl
  refine ⟨t,?_,entered,ExecWithin.doneAt func_fini ?go (by decide : (Fn._fini.counts 0).length≤3),?_⟩
  case go =>
    rw [Thread.blockStep_enter func_fini,Fn._fini.b0_eval]
    simp only [show Value.get 64 c.args[4]=c.rsp from rfl, show Value.get 64 c.args[0]=word c.args 0 from rfl,
      show memStore c.mem (c.rsp-8) (word c.args 0)=m from rfl,wr,frame.readable rd,frame.readable ra,
      back,low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    rfl
  refine ⟨rfl,rfl,?_,rfl⟩
  intro i hi
  simp only [calleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (e|e|e|e|e|e|e|e|e|e|e) <;> subst i <;> rfl

end ProvableZdr.Llama2c.Crt.FiniArray
