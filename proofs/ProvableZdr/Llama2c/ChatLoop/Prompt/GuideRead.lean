import ProvableZdr.Llama2c.Musl.Stdio.PipeInv
import ProvableZdr.Llama2c.ChatLoop.Prompt.GuidePrint
import ProvableZdr.Llama2c.Musl.Stdio.Inv
import ProvableZdr.Llama2c.Img.Evals131
import ProvableZdr.Llama2c.Img.Evals140

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
set_option maxRecDepth 16000

def Site.readPC : Site → BitVec 64 | .system => 0x405a2b | .first => 0x405b63 | .again => 0x4056df
def Site.readBack : Site → Nat | .system => 89 | .first => 109 | .again => 27
def dest (s : Site) (v : Regs) (m : KernelData) := match s with
  | .system => word v 4+144 | .first => word v 4+656 | .again => memLoad m (word v 4+16) 64

/-- The first user read remembers its buffer address. A subsequent prompt reloads it. -/
def savedUser (s : Site) (v : Regs) (m : KernelData) := match s with
  | .first => memStore m (word v 4+16) (dest s v m) | _ => m
def readStore (s : Site) (v : Regs) (m : KernelData) := memStore (savedUser s v m) (word v 4-8) s.readPC
def readWrites (s : Site) (v : Regs) : List Range :=
  (if s=.first then [(word v 4+16,8)] else [])++[(word v 4-8,8)]

theorem readFrame (s : Site) (v : Regs) (m : KernelData) : KeptBytes m (readStore s v m) (readWrites s v) := by
  cases s with
  | system | again => exact KeptBytes.store ..
  | first => exact (KeptBytes.store m (word v 4+16) (dest .first v m)).trans (KeptBytes.store ..)

def readFrames (s : Site) (st : List (Frame KernelData)) : List (Frame KernelData) :=
  .call "chat" s.readBack (some ⟨64,s.readPC⟩)::st
noncomputable def reading (s : Site) (p : Call) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"fgets",0,0,⟨p.args,Img.Fn.fgets.b0 Img.place_fgets,p.mem⟩,readFrames s st⟩

structure ReadArgs (s : Site) (v : Regs) (m : KernelData) (p : Call) : Prop where
  buffer : word p.args 7=dest s v m
  size : word p.args 6=512
  stream : word p.args 2=Musl.Stdio.stdin
  bx : word p.args 3=if s=.system then dest s v m else word v 3
  rsp : p.rsp=word v 4-8
  bp : p.args[5]=v[5]
  r12 : p.args[12]=v[12]
  r13 : p.args[13]=v[13]
  r14 : p.args[14]=v[14]
  r15 : p.args[15]=v[15]
  controls : savedControls p.args=savedControls v
  df : p.args[22]=v[22]
  mem : p.mem=readStore s v m
  ret : p.ret=s.readPC
  canReturn : p.Returnable

private theorem fgetsLookup : Img.image.func "fgets"=some (Img.Fn.fgets.ir Img.place_fgets) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.fgets.fn,Img.place_fgets⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="fgets")) rfl

theorem readEntry (s : Site) (p : Call) (st : List (Frame KernelData)) :
    Thread.enterFn Img.image "fgets" p.args p.mem (readFrames s st)=some (reading s p st) := by
  rw [Thread.enterFn_of_func fgetsLookup,Thread.enter_of_func fgetsLookup]; rfl

/-- All three guides load the same linked stdin pointer before calling fgets. -/
private theorem toReadWithStdin (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (stdin : Readable m 0x416fc8 8 ∧ memLoad m 0x416fc8 64 = Musl.Stdio.stdin)
    (slot : Musl.Fmt.Region m (word v 4-8) 8) (userSlot : Musl.Fmt.Region m (word v 4+16) 8) :
    ∃ p, StepsLe Img.image 6 (after s v m st) (reading s p st) ∧ ReadArgs s v m p := by
  let addr (i n : Nat) := Img.place_chat.pc code i+7+(Img.place_chat.rel32 code n).signExtend 64
  have systemRef : addr 314 33=0x416fc8 := by dsimp only [addr]; decide +kernel
  have firstRef : addr 381 41=0x416fc8 := by dsimp only [addr]; decide +kernel
  have againRef : addr 108 10=0x416fc8 := by dsimp only [addr]; decide +kernel
  dsimp only [addr] at systemRef firstRef againRef
  have wr : Writable Img.image.code m (v[4].get 64-8) 8 := slot.write
  have wrUser : Writable Img.image.code (memStore m (v[4].get 64+16) (v[4].get 64+656)) (v[4].get 64-8) 8 :=
    (slot.store _ (word v 4+656)).write
  have rd : Readable m (v[4].get 64+16) 8 := userSlot.read
  have sw : Writable Img.image.code m (v[4].get 64+16) 8 := userSlot.write
  have push : Musl.Fmt.Region (savedUser s v m) (word v 4-8) 8 := by cases s <;> first | exact slot | exact slot.store _ _
  have hw : memLoad (readStore s v m) (word v 4-8) 64=s.readPC :=
    memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ push.write
  have ret : Readable (readStore s v m) (word v 4-8) 8 := (push.store _ s.readPC).read
  have low : s.readPC.toNat<Memory.userLimit := by cases s <;> decide
  have path : ∃ a, (after s v m st).blockStep Img.image=.next (reading s ⟨a,readStore s v m⟩ st) ∧
      word a 7=dest s v m ∧ word a 6=512 ∧ word a 2=Musl.Stdio.stdin ∧
      word a 3=(if s=.system then dest s v m else word v 3) ∧ word a 4=word v 4-8 ∧
      a[5]=v[5] ∧ a[12]=v[12] ∧ a[13]=v[13] ∧ a[14]=v[14] ∧ a[15]=v[15] ∧
      savedControls a=savedControls v ∧ a[22]=v[22] := by
    cases s <;> simp only [after,Site.back,Site.afterBody,Thread.blockStep_enter lookup]
    all_goals first | rw [b88_eval] | rw [b108_eval] | rw [b26_eval]
    all_goals dsimp only
    case' system => rw [systemRef,ite_eq_left stdin.1,ite_eq_left wr]
    case' first => rw [firstRef,ite_eq_left stdin.1,ite_eq_left sw,ite_eq_left wrUser]
    case' again => rw [ite_eq_left rd,againRef,ite_eq_left stdin.1,ite_eq_left wr]
    all_goals
      rw [Thread.transfer_call_fn,Thread.enterFn_of_func fgetsLookup,Thread.enter_of_func fgetsLookup]
      exact ⟨_,rfl,rfl,rfl,stdin.2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,step,dst,size,stream,bx,rsp,bp,r12,r13,r14,r15,controls,df⟩ := path
  have charge : max 1 ((counts s.back).length-0)≤6 := by cases s <;> decide
  have back : (Call.ret ⟨a,readStore s v m⟩)=s.readPC := by change memLoad _ (word a 4) 64=_; rw [rsp,hw]
  refine ⟨⟨a,readStore s v m⟩,StepsLe.blockAt lookup step charge,dst,size,stream,bx,rsp,bp,r12,r13,r14,r15,controls,df,rfl,back,?_,?_⟩
  · change Readable _ (word a 4) 8; rw [rsp]; exact ret
  · rw [back]; exact low

theorem toReadOfStdioInv (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    {session owns files phase} (inv : Musl.Stdio.StdioInv session owns files phase m)
    (slot : Musl.Fmt.Region m (word v 4-8) 8) (userSlot : Musl.Fmt.Region m (word v 4+16) 8) :
    ∃ p, StepsLe Img.image 6 (after s v m st) (reading s p st) ∧ ReadArgs s v m p :=
  toReadWithStdin s v m st (inv.references (0x416fc8,Musl.Stdio.stdin) (.head _)) slot userSlot

/-- At a pipe-backed guide, the physical FILE reference admits the actual
    fgets call for the system, first-user and later-user paths. -/
theorem toRead (s : Site) (v : Regs) (state : KernelState) (st : List (Frame KernelData))
    {l owns files} (inv : Musl.Stdio.PipeStdioInv l owns files state)
    (slot : Musl.Fmt.Region state.external (word v 4-8) 8) (userSlot : Musl.Fmt.Region state.external (word v 4+16) 8) :
    ∃ p, StepsLe Img.image 6 (after s v state.external st) (reading s p st) ∧ ReadArgs s v state.external p :=
  toReadWithStdin s v state.external st (inv.references (0x416fc8,Musl.Stdio.stdin) (.head _)) slot userSlot

end ProvableZdr.Llama2c.ChatLoop.Guide
