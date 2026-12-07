import ProvableZdr.Llama2c.ChatLoop.Prompt.EncodeSite
import ProvableZdr.Llama2c.ChatLoop.Prompt.GuideEntry

namespace ProvableZdr.Llama2c.ChatLoop.Assistant
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
set_option maxRecDepth 16000

def printLabel (again : Bool) := if again then 32 else 10
def countLabel (again : Bool) := if again then 33 else 11
def pc (again : Bool) : BitVec 64 := if again then 0x405756 else 0x405604
noncomputable def guide (again : Bool) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",printLabel again,0,⟨v,if again then b32 Img.place_chat else b10 Img.place_chat,m⟩,st⟩
noncomputable def count (again : Bool) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",countLabel again,0,⟨v,if again then b33 Img.place_chat else b11 Img.place_chat,m⟩,st⟩
def frames (again : Bool) (st : List (Frame KernelData)) : List (Frame KernelData) :=
  .call "chat" (countLabel again) (some ⟨64,pc again⟩)::st
noncomputable def printing (again : Bool) (c : Call) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"printf",0,0,⟨c.args,Img.Fn.printf.b0 Img.place_printf,c.mem⟩,frames again st⟩

theorem encodeEntry (again : Bool) (c : Call) (st : List (Frame KernelData)) :
    let t := Prompt.Encode.called again c.args c.mem
    Thread.enterFn Img.image "encode" c.args c.mem (t.stack++st)=some (t.withStack (t.stack++st)) := by
  dsimp only
  rw [Thread.enterFn_of_func Prompt.Encode.encodeLookup,Thread.enter_of_func Prompt.Encode.encodeLookup]; rfl

theorem afterEncode {again c o} (returns : Call.Returns c o) (tag : c.ret=Prompt.Encode.retPC again) (st : List (Frame KernelData)) :
    Thread.ret Img.image ((Prompt.Encode.called again c.args c.mem).stack++st) o=.next (guide again o.values o.store st) := by
  have valid := returns.1.trans (congrArg (fun t : BitVec 64 => some (⟨64,t⟩ : Value)) tag)
  change Thread.ret Img.image (.call "chat" (printLabel again) (some ⟨64,Prompt.Encode.retPC again⟩)::st) o=_
  rw [Thread.ret_call,valid,ite_eq_left (by cases again <;> decide),Thread.enter_of_func lookup]
  cases again <;> rfl

structure Passed (again : Bool) (v : Regs) (m : KernelData) (c : Call) : Prop where
  format : word c.args 7=0x4130b4
  al : word c.args 0=0
  rsp : c.rsp=word v 4-8
  saved : CalleeSavedKept v c.args
  df : c.args[22]=v[22]
  mem : c.mem=memStore m (word v 4-8) (pc again)
  ret : c.ret=pc again
  ready : Musl.Stdio.Print.Entry c

theorem printfEntry (again : Bool) (c : Call) (st : List (Frame KernelData)) :
    Thread.enterFn Img.image "printf" c.args c.mem (frames again st)=some (printing again c st) := by
  rw [Thread.enterFn_of_func Guide.printfLookup,Thread.enter_of_func Guide.printfLookup]; rfl

/-- The two post-encode guides pass the literal "Assistant: " directly as
    printf's format and set AL to zero. Their public wrapper frame fits in 232 bytes. -/
theorem toPrint (again : Bool) (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (room : Musl.Fmt.Region m (word v 4-232) 232) :
    ∃ c, StepsLe Img.image 3 (guide again v m st) (printing again c st) ∧ Passed again v m c := by
  have atSlot : word v 4-232+BitVec.ofNat 64 224=word v 4-8 := by bv_omega
  have slot := atSlot ▸ room.sub 224 8 (by decide) (by decide)
  let n := memStore m (word v 4-8) (pc again)
  have wr : Writable Img.image.code m (v[4].get 64-8) 8 := slot.write
  have path : ∃ a, (guide again v m st).blockStep Img.image=.next (printing again ⟨a,n⟩ st) ∧
      word a 7=0x4130b4 ∧ word a 0=0 ∧ word a 4=word v 4-8 ∧ CalleeSavedKept v a ∧ a[22]=v[22] := by
    cases again <;> simp only [guide,printLabel,Bool.false_eq_true,↓reduceIte,Thread.blockStep_enter lookup]
    all_goals first | rw [b10_eval] | rw [b32_eval]
    all_goals
      dsimp only
      rw [ite_eq_left wr,Thread.transfer_call_fn,Thread.enterFn_of_func Guide.printfLookup,Thread.enter_of_func Guide.printfLookup]
      exact ⟨_,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨a,step,fmt,al,sp,bank,df⟩ := path
  let c : Call := ⟨a,n⟩
  have ret : c.ret=pc again := by
    change memLoad n (word a 4) 64=pc again; rw [sp]
    exact memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ wr
  have back : c.Returnable := by
    refine ⟨?_,ret ▸ (by cases again <;> decide)⟩
    change Readable n (word a 4) 8; rw [sp]; exact (slot.store _ _).read
  have value : word c.args 0=0 := al
  have ready := Guide.printFrame (p:=c) (room.store _ (pc again)) sp value back
  exact ⟨c,StepsLe.blockAt lookup step (by cases again <;> decide),fmt,al,sp,bank,df,rfl,ret,ready⟩

theorem afterPrint {again v m c o} (passed : Passed again v m c) (abi : c.Returns o) (st : List (Frame KernelData)) :
    Thread.ret Img.image (frames again st) o=.next (count again o.values o.store st) := by
  have tag := abi.1.trans (congrArg (fun r : BitVec 64 => some (⟨64,r⟩ : Value)) passed.ret)
  unfold frames; rw [Thread.ret_call,tag,ite_eq_left (by cases again <;> decide),Thread.enter_of_func lookup]
  cases again <;> rfl

end ProvableZdr.Llama2c.ChatLoop.Assistant
