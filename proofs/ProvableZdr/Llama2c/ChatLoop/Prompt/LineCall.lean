import ProvableZdr.Llama2c.ChatLoop.Prompt.Strip

namespace ProvableZdr.Llama2c.ChatLoop.Guide.LineCall
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
set_option maxRecDepth 14000

noncomputable def resultBody : Site → Placement → Body KernelData | .system => b89 | .first => b109 | .again => b27
noncomputable def result (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",s.readBack,0,⟨v,resultBody s Img.place_chat,m⟩,st⟩
def callLabel : Site → Nat | .system => 90 | .first => 110 | .again => 28
noncomputable def callBody : Site → Placement → Body KernelData | .system => b90 | .first => b110 | .again => b28
noncomputable def measuring (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",callLabel s,0,⟨v,callBody s Img.place_chat,m⟩,st⟩
def pc : Site → BitVec 64 | .system => 0x405a3c | .first => 0x405b79 | .again => 0x4056f1
def pushed (s : Site) (v : Regs) (m : KernelData) := memStore m (word v 4-8) (pc s)
def pointer (s : Site) (v : Regs) (m : KernelData) := if s=.system then word v 3 else memLoad m (word v 4+16) 64

theorem resume {s v m p o} (args : ReadArgs s v m p) (abi : p.Returns o) (st : List (Frame KernelData)) :
    Thread.ret Img.image (readFrames s st) o=.next (result s o.values o.store st) := by
  have tag := abi.1.trans (congrArg (fun r : BitVec 64 => some (⟨64,r⟩ : Value)) args.ret)
  unfold readFrames; rw [Thread.ret_call,tag,ite_eq_left (by cases s <;> decide),Thread.enter_of_func lookup]
  cases s <;> rfl

/-- On EOF the real null-pointer check bypasses the length call and the LF
    write. On a successful read it takes the three distinct length-call sites. -/
theorem check (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) :
    ∃ w, StepsLe Img.image 2 (result s v m st)
        (if word v 0=0 then Strip.block s .next w m st else measuring s w m st) ∧
      Keep v w ∧ w[22]=v[22] := by
  have one : ∃ w, (result s v m st).blockStep Img.image=.next
      (if word v 0=0 then Strip.block s .next w m st else measuring s w m st) ∧
      Keep v w ∧ w[22]=v[22] := by
    by_cases zero : word v 0=0
    · have test : (testFlags (v[0].get 64 &&& v[0].get 64)).ZF.getD false=true := by
        change ((word v 0 &&& word v 0)==0)=true; rw [zero]; decide
      cases s <;> simp only [result,Site.readBack,resultBody,Thread.blockStep_enter lookup]
      all_goals first | rw [b89_eval] | rw [b109_eval] | rw [b27_eval]
      all_goals
        simp only [test,zero,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
        exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    · have test : (testFlags (v[0].get 64 &&& v[0].get 64)).ZF.getD false=false := by
        change ((word v 0 &&& word v 0)==0)=false; rw [BitVec.and_self,beq_eq_false_iff_ne]; exact zero
      cases s <;> simp only [result,Site.readBack,resultBody,Thread.blockStep_enter lookup]
      all_goals first | rw [b89_eval] | rw [b109_eval] | rw [b27_eval]
      all_goals
        simp only [test,zero,↓reduceIte,Bool.false_eq_true,Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,
          Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
        exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨w,go,k,d⟩ := one
  exact ⟨w,StepsLe.blockAt lookup go (by cases s <;> decide),k,d⟩

structure Passed (s : Site) (v : Regs) (m : KernelData) (a : Regs) : Prop where
  text : word a 7=pointer s v m
  live : Strip.base s a=pointer s v m
  rsp : word a 4=word v 4-8
  bx : word a 3=if s=.again then pointer s v m else word v 3
  r14 : word a 14=if s=.first then pointer s v m else word v 14
  bp : a[5]=v[5]
  r12 : a[12]=v[12]
  r13 : a[13]=v[13]
  r15 : a[15]=v[15]
  saved : savedControls a=savedControls v
  df : a[22]=v[22]

theorem call (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (slot : Musl.Fmt.Region m (word v 4-8) 8) (local_ : Readable m (word v 4+16) 8) :
    ∃ a, (measuring s v m st).blockStep Img.image=.ofOption (Thread.enterFn Img.image "strlen" a (pushed s v m)
      (.call "chat" (Strip.label s .length) (some ⟨64,pc s⟩)::st)) ∧ Passed s v m a := by
  have wr : Writable Img.image.code m (v[4].get 64-8) 8 := slot.write
  have rd : Readable m (v[4].get 64+16) 8 := local_
  cases s <;> simp only [measuring,callLabel,callBody,Thread.blockStep_enter lookup]
  all_goals first | rw [b90_eval] | rw [b110_eval] | rw [b28_eval]
  all_goals
    simp only [ite_eq_left rd,ite_eq_left wr,Thread.transfer_call_fn]
    refine ⟨_,rfl,?_⟩
    constructor <;> rfl

end ProvableZdr.Llama2c.ChatLoop.Guide.LineCall
