import ProvableZdr.Llama2c.ChatLoop.Output.Piece
import ProvableZdr.Llama2c.ChatLoop.Prompt.GuideEntry
import ProvableZdr.Llama2c.Musl.Stdio.FflushEntry

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img.Fn.chat
open Compute.Greedy (Site)
open ForwardSite (lookup)
set_option maxRecDepth 16000

inductive Operation | print | flush deriving DecidableEq
def Operation.fn : Operation → Sym | .print => "printf" | .flush => "fflush"
def Operation.phase : Operation → Decode.Filter.Phase | .print => .print | .flush => .flush
def returnLabel : Site → Operation → Nat
  | .initial,.print => 79 | .initial,.flush => 80 | .subsequent,.print => 66 | .subsequent,.flush => 68
def returnPC : Site → Operation → BitVec 64
  | .initial,.print => 0x40598c | .initial,.flush => 0x405998 | .subsequent,.print => 0x4058f6 | .subsequent,.flush => 0x40590a
noncomputable def returnBody : Site → Operation → Placement → Body KernelData
  | .initial,.print => b79 | .initial,.flush => b80 | .subsequent,.print => b66 | .subsequent,.flush => b68
def frames (s : Site) (op : Operation) (st : List (Frame KernelData)) :=
  Frame.call "chat" (returnLabel s op) (some ⟨64,returnPC s op⟩)::st
noncomputable def called (s : Site) (op : Operation) (c : Call) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨op.fn,0,0,⟨c.args,match op with
    | .print => Img.Fn.printf.b0 Img.place_printf | .flush => Img.Fn.fflush.b0 Img.place_fflush,c.mem⟩,frames s op st⟩
noncomputable def returned (s : Site) (op : Operation) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",returnLabel s op,0,⟨v,returnBody s op Img.place_chat,m⟩,st⟩

def spill (s : Site) (v : Regs) (m : KernelData) :=
  match s with | .initial => m | .subsequent => memStore m (word v 4+64) ((word v 1).setWidth 32)
def spillWrites (s : Site) (sp : BitVec 64) : List Range := match s with | .initial => [] | .subsequent => [(sp+64,4)]
def callWrites (s : Site) (sp : BitVec 64) := spillWrites s sp ++ [(sp-8,8)]

theorem spillFrame (s : Site) (v : Regs) (m : KernelData) :
    KeptBytes m (spill s v m) (spillWrites s (word v 4)) := by
  cases s
  · exact KeptBytes.refl _ _
  · exact KeptBytes.store ..

structure CallArgs (s : Site) (op : Operation) (v : Regs) (m : KernelData) (c : Call) : Prop where
  rsp : c.rsp=word v 4-8
  ret : c.ret=returnPC s op
  canReturn : c.Returnable
  format : op=.print → word c.args 7=0x41309d ∧ word c.args 6=Decode.Filter.pointer s v ∧ word c.args 0=0
  stdout : op=.flush → word c.args 7=Musl.Stdio.stdout
  saved : CalleeSavedKept v c.args
  df : c.args[22]=v[22]
  store : c.mem=memStore (spill s v m) (word v 4-8) (returnPC s op)
  token : s=.subsequent → memLoad c.mem (word v 4+64) 32=(word v 1).setWidth 32

theorem CallArgs.frame {s op v m c} (a : CallArgs s op v m c) : KeptBytes m c.mem (callWrites s (word v 4)) :=
  a.store ▸ (spillFrame s v m).trans (KeptBytes.store ..)

theorem entered (s : Site) (op : Operation) (c : Call) (st : List (Frame KernelData)) :
    Thread.enterFn Img.image op.fn c.args c.mem (frames s op st)=some (called s op c st) := by
  cases op
  · rw [Operation.fn,Thread.enterFn_of_func Guide.printfLookup,Thread.enter_of_func Guide.printfLookup]; rfl
  · rw [Operation.fn,Thread.enterFn_of_func Musl.Stdio.Fflush.lookup,Thread.enter_of_func Musl.Stdio.Fflush.lookup]; rfl

theorem resume {s op v m c o} (a : CallArgs s op v m c) (abi : c.Returns o) (st : List (Frame KernelData)) :
    Thread.ret Img.image (frames s op st) o=.next (returned s op o.values o.store st) := by
  have tag := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) a.ret)
  unfold frames; rw [Thread.ret_call,tag,ite_eq_left (by cases s <;> cases op <;> decide),Thread.enter_of_func lookup]
  cases s <;> cases op <;> rfl

/-- At either inlined safe_printf, enter the public formatter or fflush.
    In the subsequent copy both calls first spill the live sampled ECX. -/
theorem toCallAtReference {v m} (s : Site) (op : Operation) (st : List (Frame KernelData))
    (room : Decode.Scan.Room v m) (ref : Readable m 0x416fd0 8 ∧ memLoad m 0x416fd0 64=Musl.Stdio.stdout) :
    ∃ c, StepsLe Img.image 5 ((Decode.Filter.block s op.phase v m).withStack st) (called s op c st) ∧ CallArgs s op v m c := by
  let sp := word v 4
  let n := memStore (spill s v m) (sp-8) (returnPC s op)
  have save : Writable Img.image.code m (word v 4+64) 4 := Decode.Scan.plus v 64 ▸ room.writeAt 1184 4 (by decide) (by decide)
  have push := Decode.Scan.pushAddr v ▸ room.sub 1112 8 (by decide) (by decide)
  have fr := spillFrame s v m
  have wr : Writable Img.image.code (spill s v m) (v[4].get 64-8) 8 := fr.writable push.write
  have ref1 : Img.place_chat.pc code 283+7+(Img.place_chat.rel32 code 29).signExtend 64=0x416fd0 := by decide +kernel
  have ref2 : Img.place_chat.pc code 245+7+(Img.place_chat.rel32 code 25).signExtend 64=0x416fd0 := by decide +kernel
  have go : ∃ a, ((Decode.Filter.block s op.phase v m).withStack st).blockStep Img.image=.next (called s op ⟨a,n⟩ st) ∧
      word a 4=sp-8 ∧ (op=.print → word a 7=0x41309d ∧ word a 6=Decode.Filter.pointer s v ∧ word a 0=0) ∧
      (op=.flush → word a 7=Musl.Stdio.stdout) ∧ CalleeSavedKept v a ∧ a[22]=v[22] := by
    cases s <;> cases op <;> simp only [Operation.phase,Decode.Filter.block,Decode.Filter.label,Decode.Filter.body,
      Thread.withStack,Thread.blockStep_enter lookup]
    all_goals first | rw [b78_eval] | rw [b79_eval] | rw [b65_eval] | rw [b67_eval]
    all_goals dsimp only
    all_goals simp only [spill,word] at wr save
    all_goals try simp only [ref1,ref2,ref.1,ref.2,↓reduceIte]
    all_goals try rw [ite_eq_left save]
    all_goals rw [ite_eq_left wr,Thread.transfer_call_fn]
    all_goals first
      | rw [Thread.enterFn_of_func Guide.printfLookup,Thread.enter_of_func Guide.printfLookup]
      | rw [Thread.enterFn_of_func Musl.Stdio.Fflush.lookup,Thread.enter_of_func Musl.Stdio.Fflush.lookup]
    all_goals
      refine ⟨_,rfl,rfl,?_,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
      all_goals intro h; cases h
      all_goals first | exact ⟨rfl,rfl,rfl⟩ | rfl
  obtain ⟨a,step,rsp,fmt,out,bank,df⟩ := go
  let c : Call := ⟨a,n⟩
  have tag : c.ret=returnPC s op := by
    change memLoad n (word a 4) 64=_
    rw [rsp]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wr
  have ret : c.Returnable := by
    refine ⟨?_,tag ▸ (by cases s <;> cases op <;> decide)⟩
    change Readable n (word a 4) 8; rw [rsp]
    exact ((push.ofSpace fr.space).store _ _).read
  have count : max 1 (counts (Decode.Filter.label s op.phase)).length ≤ 5 := by cases s <;> cases op <;> decide
  refine ⟨c,StepsLe.blockAt lookup step count,rsp,tag,ret,fmt,out,bank,df,rfl,?_⟩
  rintro rfl
  have saved := Decode.Scan.plus v 64 ▸ room.readAt 1184 4 (by decide) (by decide)
  have apart := room.apartAt 1184 4 1112 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Decode.Scan.plus v 64,Decode.Scan.pushAddr] at apart
  have keep : memLoad n (word v 4+64) 32 = memLoad (spill .subsequent v m) (word v 4+64) 32 := memLoad_memStore_apart_kernel (spill .subsequent v m) (returnPC .subsequent op) saved.1 (Apart.of_space' fr.space apart)
  exact keep.trans (memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ save)

theorem toCall {v m session owns files phase} (s : Site) (op : Operation) (st : List (Frame KernelData))
    (room : Decode.Scan.Room v m) (streams : Musl.Stdio.StdioInv session owns files phase m) :
    ∃ c, StepsLe Img.image 5 ((Decode.Filter.block s op.phase v m).withStack st) (called s op c st) ∧ CallArgs s op v m c :=
  toCallAtReference s op st room (streams.references (0x416fd0,Musl.Stdio.stdout) (by decide))

/-- The accessed part of the public printf wrapper is contained in the
    scanner's already checked stack region. -/
theorem printEntry {s v m c} (h : CallArgs s .print v m c) (room : Decode.Scan.Room v m) : Musl.Stdio.Print.Entry c := by
  have offset : Decode.Scan.bottom v + BitVec.ofNat 64 888 = word v 4-232 := by unfold Decode.Scan.bottom; bv_omega
  exact Guide.printFrame (offset ▸ (room.ofSpace h.frame.space).sub 888 232 (by decide) (by decide)) h.rsp (h.format rfl).2.2 h.canReturn

end ProvableZdr.Llama2c.ChatLoop.Output
