import ProvableZdr.Llama2c.ChatLoop.Lookup
import ProvableZdr.Llama2c.Compute.Greedy.Frozen
import ProvableZdr.Llama2c.Compute.Forward.Run.Contract
import ProvableZdr.Llama2c.Img.Evals129
import ProvableZdr.Llama2c.Img.Evals132

namespace ProvableZdr.Llama2c.ChatLoop.ForwardSite
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open Compute.Greedy (Site)
set_option maxRecDepth 18000

def label : Site → Nat | .initial => 13 | .subsequent => 36
noncomputable def body : Site → Body KernelData | .initial => b13 Img.place_chat | .subsequent => b36 Img.place_chat
noncomputable def pc (s : Site) := Img.place_chat.pc code (match s with | .initial => 70 | .subsequent => 152)
noncomputable def block (s : Site) (v : Regs) (m : KernelData) : Thread KernelData := ⟨"chat",label s,0,⟨v,body s,m⟩,[]⟩
def token (s : Site) (v : Regs) : BitVec 32 := match s with | .initial => (word v 5).setWidth 32 | .subsequent => (word v 15).setWidth 32
def position (s : Site) (v : Regs) : BitVec 32 := match s with | .initial => 0 | .subsequent => (word v 5).setWidth 32

def args (s : Site) (v : Regs) (m : KernelData) : Regs :=
  let eot := mergeGPR 8 (if (cmpSpec (token s v) 2).ZF then 1 else 0) (word v 14)
  let bp := match s with | .initial => v[5] | .subsequent => ⟨64,((position s v)+1).setWidth 64⟩
  #v[v[0],v[1],⟨64,(position s v).setWidth 64⟩,v[3],⟨64,word v 4-8⟩,bp,⟨64,(token s v).setWidth 64⟩,
    ⟨64,memLoad m (word v 4+24) 64⟩,v[8],v[9],v[10],v[11],v[12],v[13],⟨64,eot⟩,v[15],
    v[16],v[17],v[18],v[19],v[20],v[21],v[22],v[23],v[24],v[25],v[26],v[27],v[28],v[29],v[30],v[31],
    v[32],v[33],v[34],v[35],v[36],v[37],v[38],v[39],v[40],v[41],v[42],v[43],v[44],v[45],v[46],v[47],
    v[48],v[49],v[50],v[51],v[52],v[53],v[54]]

noncomputable def call (s : Site) (v : Regs) (m : KernelData) : Call := ⟨args s v m,memStore m (word v 4-8) (pc s)⟩

noncomputable def activation (s : Site) (v : Regs) (m : KernelData) (b : Compute.Forward.Run.Arrays) (W : List Range) :
    Compute.Forward.Run.Activation := ⟨call s v m,(position s v).toNat,(token s v).toNat,b,W⟩

theorem stack {s v m} : (call s v m).rsp=word v 4-8 := by cases s <;> rfl

theorem returnWord {s v m} (push : Writable Img.code m (word v 4-8) 8) : (call s v m).ret=pc s := by
  unfold Call.ret; rw [stack]; exact memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ push

theorem sampler {s v m} : word (call s v m).args 13=word v 13 := by cases s <;> rfl
theorem controls {s v m} : savedControls (call s v m).args=savedControls v := by cases s <;> rfl
theorem df {s v m} : (call s v m).args[22]=v[22] := by cases s <;> rfl

theorem setup {v m} (s : Site) (model : Readable m (word v 4+24) 8) (push : Writable Img.code m (word v 4-8) 8) :
    (block s v m).blockStep Img.image=.ofOption (Thread.enterFn Img.image "forward" (call s v m).args (call s v m).mem
      [.call "chat" (s.label .temperature) (some ⟨64,pc s⟩)]) := by
  unfold word at model push
  cases s <;> dsimp only [block,body,label,Site.label] <;>
    rw [Thread.blockStep_enter lookup]
  all_goals first | rw [b13_eval] | rw [b36_eval]
  all_goals
    simp only [model,image_code,push,↓reduceIte,Thread.transfer_call_fn]
    rfl

end ProvableZdr.Llama2c.ChatLoop.ForwardSite
