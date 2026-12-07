import ProvableZdr.Llama2c.ChatLoop.Lookup
import ProvableZdr.Llama2c.ChatLoop.Alloc.Stack

namespace ProvableZdr.Llama2c.ChatLoop.Alloc
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser

def args (c : Call) : Regs :=
  let v := c.args
  #v[v[0],v[1],v[2],⟨64,((word v 9).setWidth 32).setWidth 64⟩,⟨64,bottom c+1024⟩,v[5],v[6],⟨64,4608⟩,
    v[8],v[9],v[10],v[11],⟨64,word v 1⟩,⟨64,word v 2⟩,⟨64,word v 8⟩,v[15],
    v[16],v[17],v[18],v[19],v[20],v[21],v[22],v[23],
    v[24],v[25],v[26],v[27],v[28],v[29],v[30],v[31],
    v[32],v[33],v[34],v[35],v[36],v[37],v[38],v[39],
    v[40],v[41],v[42],v[43],v[44],v[45],v[46],v[47],
    v[48],v[49],v[50],v[51],v[52],v[53],v[54]]
def call (c : Call) : Call := ⟨args c,stored c⟩

def frames (s : List (Frame KernelData)) : List (Frame KernelData) := .call "chat" 2 (some ⟨64,pc⟩)::s
noncomputable def atMalloc (c : Call) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"malloc",0,0,⟨args c,Img.Fn.malloc.b0 Img.place_malloc,stored c⟩,frames s⟩

noncomputable def resumed (v : Regs) (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",2,0,⟨v,Img.Fn.chat.b2 Img.place_chat,m⟩,s⟩

theorem back {c o} (room : Room c) (abi : (call c).Returns o) (s : List (Frame KernelData)) :
    Thread.ret Img.image (frames s) o=.next (resumed o.values o.store s) := by
  have ret : (call c).ret=pc := by
    have val := (locals room).2
    rw [show sp c-8=bottom c+1024 by unfold sp; bv_omega] at val
    exact val
  have tag := abi.1.trans (congrArg (fun r : BitVec 64 => some (⟨64,r⟩ : Value)) ret)
  unfold frames; rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func ForwardSite.lookup]; rfl

end ProvableZdr.Llama2c.ChatLoop.Alloc
