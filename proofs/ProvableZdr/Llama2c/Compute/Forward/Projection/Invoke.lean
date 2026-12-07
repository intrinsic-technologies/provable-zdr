import ProvableZdr.Llama2c.Compute.Forward.Projection.Memory
import ProvableZdr.Llama2c.Compute.Forward.Scores
import ProvableZdr.Llama2c.Compute.Matmul.Frozen

namespace ProvableZdr.Llama2c.Compute.Forward.Projection
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)

def Matrix.cost (l : Matrix) := 39 + (7 + 128*(l.f.cols/64) + 8)*l.f.rows + 7

/-- Run the frozen matmul after a forward dispatch has prepared the SysV
    arguments. The caller's return PC is checked when resuming at its successor. -/
theorem invoke {b next : Nat} {body target : Body KernelData} {m dispatch : KernelData} {v a : Regs}
    {l : Matrix} {pc : BitVec 64} {π : Placement}
    (lookup : Img.image.func "forward" = some (ir π)) (targetAt : (ir π).blocks next = some target)
    (site : (atBlock b body v dispatch).blockStep Img.image = .ofOption
      (Thread.enterFn Img.image "matmul" a (memStore m (l.sp-8) pc) [.call "forward" next (some ⟨64,pc⟩)]))
    (room : pc.toNat < Memory.userLimit) (args : Arguments l a)
    (space : MemoryPre Img.image.code Img.place_matmul m l) (mx : MxcsrMasked a) :
    ∃ w n, StepsLe Img.image (max 1 (counts b).length + (l.cost+1))
      (atBlock b body v dispatch) (atBlock next target w n) ∧
      word w 4 = l.sp ∧ CalleeSavedKept a w ∧ KeptBytes m n l.writes := by
  let pushed := memStore m (l.sp-8) pc
  let c := l.activation a pushed
  have rsp : c.call.rsp = l.sp-8 := args.sp
  have ret : c.call.ret = pc := by
    unfold Call.ret; rw [rsp]
    exact memLoad_memStore_kernel Img.image.code m (l.sp-8) (by decide) (by decide) pc space.push
  have ready : (Matmul.spec Img.image.code Img.place_matmul).pre c a pushed :=
    ⟨⟨rfl,rfl⟩,prepare space args mx room⟩
  obtain ⟨o,⟨abi,frame,_⟩,resume⟩ := StepsLe.call Matmul.Frozen.contract lookup site ready
  have accept : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by rw [abi.1,ret]; simp
  have enter : Thread.enter Img.image "forward" next o.values o.store [] =
      some (atBlock next target o.values o.store) := by
    rw [Thread.enter_of_blocks lookup targetAt]; rfl
  have paid := resume _ accept enter
  have pushedFrame : KeptBytes m pushed [(l.sp-8,8)] := KeptBytes.store ..
  have footprint : c.footprint = [(l.bottom,120),(l.out,4*l.f.rows)] := by
    change [(c.call.rsp-120,120),(word a 7,4*l.f.rows)] = _
    rw [rsp,args.dst]; rfl
  rw [footprint] at frame
  refine ⟨o.values,o.store,?_,?_,abi.2.2,pushedFrame.trans frame⟩
  · exact paid.mono (by change max 1 ((counts b).length-0) + (l.cost+1) ≤ _; omega)
  · rw [abi.2.1,rsp]; exact BitVec.sub_add_cancel ..

end ProvableZdr.Llama2c.Compute.Forward.Projection
