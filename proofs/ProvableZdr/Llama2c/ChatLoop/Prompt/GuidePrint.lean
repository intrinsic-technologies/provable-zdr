import ProvableZdr.Llama2c.Musl.Fmt.Region
import ProvableZdr.Llama2c.ChatLoop.Lookup
import ProvableZdr.Llama2c.ChatLoop.Budget
import ProvableZdr.Llama2c.Img.Evals130
import ProvableZdr.Llama2c.Img.Evals137
import ProvableZdr.Llama2c.Img.Evals139

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
set_option maxRecDepth 14000

/-- Chat first requests a system line, then the first or a subsequent user line. -/
inductive Site | system | first | again deriving DecidableEq

def Site.label : Site → Nat | .system => 87 | .first => 107 | .again => 25
def Site.back : Site → Nat | .system => 88 | .first => 108 | .again => 26
def Site.pc : Site → BitVec 64 | .system => 0x405a0f | .first => 0x405b42 | .again => 0x4056c9
def Site.literal : Site → BitVec 64 | .system => 0x4131d8 | _ => 0x4130c0
def Site.bytes : Site → List UInt8 | .system => systemGuide | _ => userGuide
noncomputable def Site.body : Site → Placement → Body KernelData | .system => b87 | .first => b107 | .again => b25
noncomputable def Site.afterBody : Site → Placement → Body KernelData | .system => b88 | .first => b108 | .again => b26

noncomputable def start (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",s.label,0,⟨v,s.body Img.place_chat,m⟩,st⟩
noncomputable def after (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",s.back,0,⟨v,s.afterBody Img.place_chat,m⟩,st⟩
def frames (s : Site) (st : List (Frame KernelData)) : List (Frame KernelData) := .call "chat" s.back (some ⟨64,s.pc⟩)::st

noncomputable def printed (s : Site) (p : Call) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"printf",0,0,⟨p.args,Img.Fn.printf.b0 Img.place_printf,p.mem⟩,frames s st⟩
def pushed (s : Site) (v : Regs) (m : KernelData) := memStore m (word v 4-8) s.pc

structure PrintArgs (s : Site) (v : Regs) (m : KernelData) (p : Call) : Prop where
  format : word p.args 7=0x41309d
  text : word p.args 6=s.literal
  al : word p.args 0=0
  rsp : p.rsp=word v 4-8
  saved : CalleeSavedKept v p.args
  df : p.args[22]=v[22]
  mem : p.mem=pushed s v m
  ret : p.ret=s.pc
  canReturn : p.Returnable

theorem guideBytes (s : Site) :
    elfBytes.toListFrom (s.literal.toNat-0x400000) (s.bytes.length+1)=s.bytes++[0] := by
  cases s with
  | system =>
    rw [show Site.system.literal.toNat-0x400000=0x131d8 by decide,
      show Site.system.bytes.length+1=33 by decide +kernel]
    exact frozenGuides.1
  | first =>
    rw [show Site.first.literal.toNat-0x400000=0x130c0 by decide,
      show Site.first.bytes.length+1=7 by decide +kernel]
    exact frozenGuides.2.1
  | again =>
    rw [show Site.again.literal.toNat-0x400000=0x130c0 by decide,
      show Site.again.bytes.length+1=7 by decide +kernel]
    exact frozenGuides.2.1

theorem printfLookup : Img.image.func "printf"=some (Img.Fn.printf.ir Img.place_printf) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.printf.fn,Img.place_printf⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="printf")) rfl

theorem entry (s : Site) (p : Call) (st : List (Frame KernelData)) :
    Thread.enterFn Img.image "printf" p.args p.mem (frames s st)=some (printed s p st) := by
  rw [Thread.enterFn_of_func printfLookup,Thread.enter_of_func printfLookup]; rfl

/-- The three guide calls all select the linked %s format, pass the right ELF
    literal in RSI, set AL to zero and save the continuation on the hardware stack. -/
theorem toPrint (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (slot : Musl.Fmt.Region m (word v 4-8) 8) :
    ∃ p, StepsLe Img.image 4 (start s v m st) (printed s p st) ∧ PrintArgs s v m p := by
  have wr : Writable Img.image.code m (v[4].get 64-8) 8 := slot.write
  have hw : memLoad (pushed s v m) (word v 4-8) 64=s.pc :=
    memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ slot.write
  have ret : Readable (pushed s v m) (word v 4-8) 8 := (slot.store _ s.pc).read
  have low : s.pc.toNat<Memory.userLimit := by cases s <;> decide
  have go : ∃ a, (start s v m st).blockStep Img.image=.next (printed s ⟨a,pushed s v m⟩ st) ∧
       word a 7=0x41309d ∧ word a 6=s.literal ∧ word a 0=0 ∧ word a 4=word v 4-8 ∧
       CalleeSavedKept v a ∧ a[22]=v[22] := by
    cases s <;> simp only [start,Site.label,Site.body,Thread.blockStep_enter lookup]
    all_goals first | rw [b87_eval] | rw [b107_eval] | rw [b25_eval]
    all_goals
      dsimp only
      rw [ite_eq_left wr,Thread.transfer_call_fn,Thread.enterFn_of_func printfLookup,Thread.enter_of_func printfLookup]
      exact ⟨_,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨a,step,fmt,txt,z,rsp,regs,df⟩ := go
  have charge : max 1 ((counts s.label).length-0)≤4 := by cases s <;> decide
  have back : (Call.ret ⟨a,pushed s v m⟩)=s.pc := by change memLoad _ (word a 4) 64=_; rw [rsp,hw]
  refine ⟨⟨a,pushed s v m⟩,StepsLe.blockAt lookup step charge,fmt,txt,z,rsp,regs,df,rfl,back,?_,?_⟩
  · change Readable _ (word a 4) 8; rw [rsp]; exact ret
  · rw [back]; exact low

theorem resume {s : Site} {v m p o} (args : PrintArgs s v m p) (abi : p.Returns o) (st : List (Frame KernelData)) :
    Thread.ret Img.image (frames s st) o=.next (after s o.values o.store st) := by
  have tag := abi.1.trans (congrArg (fun r : BitVec 64 => some (⟨64,r⟩ : Value)) args.ret)
  unfold frames; rw [Thread.ret_call,tag,ite_eq_left (by cases s <;> decide),Thread.enter_of_func lookup]
  cases s <;> rfl

end ProvableZdr.Llama2c.ChatLoop.Guide
