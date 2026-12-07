import ProvableZdr.Llama2c.Registry.Callbacks

namespace ProvableZdr.Llama2c.Crt
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
set_option maxRecDepth 12000

theorem finiLookup : image.func "__libc_exit_fini"=some (Fn.__libc_exit_fini.ir place___libc_exit_fini) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__libc_exit_fini.fn,place___libc_exit_fini⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__libc_exit_fini")) rfl

/-- A zero fini-array entry cannot dispatch the ELF's declared destructor.
    Even with the argument word readable and the hardware call slot writable,
    the block has no next thread. -/
theorem fini_zero_stuck (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (rd : Readable m (v[3].get 64-8) 8) (wr : Writable image.code m (v[4].get 64-8) 8)
    (empty : memLoad m (v[3].get 64-8) 64=0) :
    (⟨"__libc_exit_fini",1,0,⟨v,Fn.__libc_exit_fini.b1 place___libc_exit_fini,m⟩,stack⟩ : Thread KernelData).blockStep image=.stuck := by
  rw [Thread.blockStep_enter finiLookup,Fn.__libc_exit_fini.b1_eval]
  simp only [wr,rd,empty,show (0 : BitVec 64).toNat<Memory.userLimit by decide,and_self,↓reduceIte]
  have key : (dialect (σ:=KernelData) image.code).key ⟨64,0⟩=0 := rfl
  have addr : (place___libc_exit_fini.sym "__do_global_dtors_aux").toNat=0x4014d0 := by decide +kernel
  simp only [key,functionEdges,List.map_cons,List.map_nil,addr,List.lookup]
  rfl

end ProvableZdr.Llama2c.Crt
