import ProvableZdr.Llama2c.ChatLoop.Decode.Prepare

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Scan
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open Compute.Greedy (Site)
open ForwardSite (lookup)
set_option maxRecDepth 14000

def label : Site → Bool → Nat
  | .initial,false => 72 | .initial,true => 85 | .subsequent,false => 59 | .subsequent,true => 97

noncomputable def body : Site → Bool → Body KernelData
  | .initial,false => b72 Img.place_chat | .initial,true => b85 Img.place_chat
  | .subsequent,false => b59 Img.place_chat | .subsequent,true => b97 Img.place_chat

noncomputable def after (s : Site) (bos : Bool) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"chat",label s bos,0,⟨v,body s bos,m⟩,[]⟩

noncomputable def pc (s : Site) (bos : Bool) := Img.place_chat.pc code (match s,bos with
  | .initial,false => 263 | .initial,true => 299 | .subsequent,false => 222 | .subsequent,true => 337)

def pieceArg (s : Site) (v : Regs) : Value := match s with
  | .initial => ⟨64,word v 1⟩ | .subsequent => v[7]

def args (s : Site) (v : Regs) (m : KernelData) : Regs :=
  #v[⟨64,0⟩,v[1],⟨64,memLoad m (word v 4+56) 64⟩,v[3],⟨64,word v 4-8⟩,v[5],⟨64,0x413077⟩,pieceArg s v,
    v[8],v[9],v[10],v[11],v[12],v[13],v[14],v[15],v[16],v[17],v[18],v[19],v[20],v[21],v[22],v[23],v[24],v[25],
    v[26],v[27],v[28],v[29],v[30],v[31],v[32],v[33],v[34],v[35],v[36],v[37],v[38],v[39],v[40],v[41],v[42],
    v[43],v[44],v[45],v[46],v[47],v[48],v[49],v[50],v[51],v[52],v[53],v[54]]

noncomputable def spills (s : Site) (bos : Bool) (v : Regs) (m : KernelData) : KernelData := match s,bos with
  | .subsequent,false => memStore (memStore m (word v 4+64) ((word v 1).setWidth 32)) (word v 4+72) (word v 7)
  | .subsequent,true => memStore m (word v 4+64) (word v 7)
  | .initial,_ => memStore m (word v 4+64) (word v 1)

def slots (s : Site) (bos : Bool) (v : Regs) : List Range := match s,bos with
  | .subsequent,false => [(word v 4+64,4),(word v 4+72,8)] | _,_ => [(word v 4+64,8)]

noncomputable def call (s : Site) (bos : Bool) (v : Regs) (m : KernelData) : Call :=
  ⟨args s v m,memStore (spills s bos v m) (word v 4-8) (pc s bos)⟩

theorem spillsFrame (s : Site) (bos : Bool) (v : Regs) (m : KernelData) : KeptBytes m (spills s bos v m) (slots s bos v) := by
  cases s <;> cases bos <;> first | exact KeptBytes.store .. | exact (KeptBytes.store ..).trans (KeptBytes.store ..)

theorem callFrame (s : Site) (bos : Bool) (v : Regs) (m : KernelData) :
    KeptBytes m (call s bos v m).mem (slots s bos v++[(word v 4-8,8)]) :=
  (spillsFrame s bos v m).trans (KeptBytes.store ..)

theorem ret {s bos v m} (wr : Writable Img.code m (word v 4-8) 8) : (call s bos v m).ret=pc s bos := by
  have w := (spillsFrame s bos v m).writable wr
  exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ w

/-- The four linked scanner calls load the output address, spill the live
    piece and token as appropriate, and push their distinct hardware return PCs. -/
theorem setup {v m} (s : Site) (bos : Bool) (dest : Readable m (word v 4+56) 8)
    (w64 : Writable Img.code m (word v 4+64) 8) (w72 : Writable Img.code m (word v 4+72) 8)
    (push : Writable Img.code m (word v 4-8) 8) :
    (scanBlock s bos v m).blockStep Img.image=.ofOption (Thread.enterFn Img.image "sscanf" (call s bos v m).args
      (call s bos v m).mem [.call "chat" (label s bos) (some ⟨64,pc s bos⟩)]) := by
  have short := w64.sub (b:=word v 4+64) (k:=4) (Nat.le_refl _) (by omega)
  have later := (show KeptBytes m (memStore m (word v 4+64) ((word v 1).setWidth 32)) [(word v 4+64,4)] from KeptBytes.store ..).writable w72
  have full := (spillsFrame s bos v m).writable push
  simp only [word] at dest w64 short later full
  cases s <;> cases bos <;> simp only [scanBlock,Bool.false_eq_true,↓reduceIte,Bos.block,Bos.label,Bos.body,Lookup.block,Lookup.label,Lookup.body,Thread.blockStep_enter lookup]
  all_goals first | rw [b71_eval] | rw [b84_eval] | rw [b58_eval] | rw [b96_eval]
  all_goals
    dsimp only
    simp only [spills,word] at full
    simp only [image_code,dest,w64,short,later,full,↓reduceIte,Thread.transfer_call_fn]
    rfl

end ProvableZdr.Llama2c.ChatLoop.Decode.Scan
