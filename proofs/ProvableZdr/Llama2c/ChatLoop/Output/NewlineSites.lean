import ProvableZdr.Llama2c.ChatLoop.Output.Limit
import ProvableZdr.Llama2c.Musl.Stdio.PutcharEntry

namespace ProvableZdr.Llama2c.ChatLoop.Output.Newline
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img.Fn.chat
open Compute.Greedy (Site)
open ForwardSite (lookup)
set_option maxRecDepth 16000

inductive Reason | eos (s : Site) | trailing
def back : Reason → Nat | .eos .initial => 22 | .eos .subsequent => 45 | .trailing => 47
def pc : Reason → BitVec 64 | .eos .initial => 0x40569f | .eos .subsequent => 0x4057f9 | .trailing => 0x40580d
def frames (r : Reason) (st : List (Frame KernelData)) := Frame.call "chat" (back r) (some ⟨64,pc r⟩)::st
noncomputable def start (r : Reason) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) :=
  match r with | .eos s => atAction s .newline v m st | .trailing => Limit.finalLine v m st
noncomputable def finish (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",47,0,⟨v,b47 Img.place_chat,m⟩,st⟩
noncomputable def after_ (r : Reason) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) :=
  match r with | .eos s => atAction s .next v m st | .trailing => finish v m st
noncomputable def called (r : Reason) (c : Call) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"putchar",0,0,⟨c.args,Img.Fn.putchar.b0 Img.place_putchar,c.mem⟩,frames r st⟩

def nextToken (r : Reason) (v : Regs) : BitVec 64 := match r with | .eos _ => 2 | .trailing => word v 15

structure Args (r : Reason) (v : Regs) (m : KernelData) (c : Call) : Prop where
  byte : word c.args 7=10
  rsp : c.rsp=word v 4-8
  ret : c.ret=pc r
  canReturn : c.Returnable
  mem : c.mem=memStore m (word v 4-8) (pc r)
  bx : c.args[3]=v[3]
  bp : c.args[5]=v[5]
  count : c.args[12]=v[12]
  sampler : c.args[13]=v[13]
  eot : c.args[14]=v[14]
  token : word c.args 15=nextToken r v
  controls : savedControls c.args=savedControls v
  df : c.args[22]=v[22]

theorem entry (r : Reason) (c : Call) (st : List (Frame KernelData)) :
    Thread.enterFn Img.image "putchar" c.args c.mem (frames r st)=some (called r c st) := by
  rw [Thread.enterFn_of_func Musl.Stdio.Putchar.lookup,Thread.enter_of_func Musl.Stdio.Putchar.lookup]; rfl

/-- The two EOS sites set R15D to token 2. All three sites call the linked
    putchar with LF, including the trailing newline at the position limit. -/
theorem toCall (r : Reason) (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (slot : Musl.Fmt.Region m (word v 4-8) 8) :
    ∃ c, StepsLe Img.image 3 (start r v m st) (called r c st) ∧ Args r v m c := by
  have wr : Writable Img.image.code m (v[4].get 64-8) 8 := slot.write
  let n := memStore m (word v 4-8) (pc r)
  have move : ∃ a, (start r v m st).blockStep Img.image=.next (called r ⟨a,n⟩ st) ∧ word a 7=10 ∧ word a 4=word v 4-8 ∧
      a[3]=v[3] ∧ a[5]=v[5] ∧ a[12]=v[12] ∧ a[13]=v[13] ∧ a[14]=v[14] ∧ word a 15=nextToken r v ∧
      savedControls a=savedControls v ∧ a[22]=v[22] := by
    cases r <;> (try cases ‹Site›)
    all_goals simp only [start,atAction,newlineLabel,newlineBody,Limit.finalLine,Thread.blockStep_enter lookup]
    all_goals first | rw [b21_eval] | rw [b44_eval] | rw [b46_eval]
    all_goals dsimp only
    all_goals rw [ite_eq_left wr,Thread.transfer_call_fn,Thread.enterFn_of_func Musl.Stdio.Putchar.lookup,Thread.enter_of_func Musl.Stdio.Putchar.lookup]
    all_goals exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,path,arg,sp,bx,bp,count,sampler,eot,token,ctrl,df⟩ := move
  have tag : (Call.ret ⟨a,n⟩)=pc r := by
    change memLoad n (word a 4) 64=_; rw [sp]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ slot.write
  have low : (pc r).toNat<Memory.userLimit := by cases r with | eos s => cases s <;> decide | trailing => decide
  have readable : Readable n (word a 4) 8 := by rw [sp]; exact (slot.store _ _).read
  refine ⟨⟨a,n⟩,?_,arg,sp,tag,⟨readable,tag ▸ low⟩,rfl,bx,bp,count,sampler,eot,token,ctrl,df⟩
  cases r <;> (try cases ‹Site›) <;> exact StepsLe.blockAt lookup path (by decide)

theorem resume {r v m c o} (a : Args r v m c) (abi : c.Returns o) (st : List (Frame KernelData)) :
    Thread.ret Img.image (frames r st) o=.next (after_ r o.values o.store st) := by
  have tag := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) a.ret)
  unfold frames; rw [Thread.ret_call,tag,ite_eq_left (by cases r with | eos s => cases s <;> decide | trailing => decide),
    Thread.enter_of_func lookup]
  cases r with | eos s => cases s <;> rfl | trailing => rfl

end ProvableZdr.Llama2c.ChatLoop.Output.Newline
