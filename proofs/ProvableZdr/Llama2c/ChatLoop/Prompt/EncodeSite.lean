import ProvableZdr.Llama2c.ChatLoop.Prompt.Render
import ProvableZdr.Llama2c.Img.Evals129

namespace ProvableZdr.Llama2c.ChatLoop.Prompt.Encode
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
set_option maxRecDepth 18000

def repeated : Site → Bool | .repeatUser => true | _ => false

private def dispatchLabel (again : Bool) := if again then 31 else 9
private noncomputable def dispatch (again : Bool) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"chat",dispatchLabel again,0,⟨v,if again then b31 Img.place_chat else b9 Img.place_chat,m⟩,[]⟩

private theorem toDispatch (s : Site) (v : Regs) (m : KernelData) :
    StepsLe Img.image 1 (after s v m) (dispatch (repeated s) v m) := by
  cases s with
  | first | repeatUser => exact (StepsLe.refl ..).mono (by decide)
  | system =>
    have jump : (after .system v m).blockStep Img.image=.next (dispatch false v m) := by
      simp only [after,Site.back,Site.afterBody,Thread.blockStep_enter lookup,b102_eval,Thread.transfer_jump_local,
        Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      apply congrArg (fun w => Thread.Outcome.next (dispatch false w m))
      change v.select (RegMap.args (entryMap (live 102)) 55)=v
      have ident : ∀ j : Fin Reg.count, (RegMap.args (entryMap (live 102)) 55)[j]=j := by decide +kernel
      apply Vector.ext; intro i hi
      simp only [Values.getElem_select]
      exact congrArg (fun j : Fin Reg.count => v[j]) (ident ⟨i,hi⟩)
    exact StepsLe.blockAt lookup jump (by decide)

theorem encodeLookup : Img.image.func "encode"=some (Img.Fn.encode.ir Img.place_encode) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.encode.fn,Img.place_encode⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="encode")) rfl

def retPC (again : Bool) : BitVec 64 := if again then 0x40574a else 0x4055f8
noncomputable def called (again : Bool) (a : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"encode",0,0,⟨a,Img.Fn.encode.b0 Img.place_encode,m⟩,[.call "chat" (if again then 32 else 10) (some ⟨64,retPC again⟩)]⟩

/-- All six encode arguments and the caller state used when encode returns. -/
structure Passed (again : Bool) (v a : Regs) (m : KernelData) : Prop where
  tokenizer : word a 7=memLoad m (word v 4+32) 64
  text : word a 6=if again then word v 3 else memLoad m (word v 4+48) 64
  bos : word a 2=1
  eos : word a 1=0
  tokens : word a 8=memLoad m (word v 4+8) 64
  count : word a 9=word v 4+92
  rsp : word a 4=word v 4-8
  bx : word a 3=0
  bp : a[5]=v[5]
  r12 : a[12]=v[12]
  r13 : a[13]=v[13]
  r14 : word a 14=if again then word v 14 else memLoad m (word v 4+8) 64
  r15 : a[15]=v[15]
  controls : savedControls a=savedControls v
  df : a[22]=v[22]

/-- Execute the system-template jump when present and the actual call at
    0x4055f3 or 0x405745. R8 preserves the saved allocation result, including zero. -/
theorem enter (s : Site) (v : Regs) (m : KernelData) (room : Room m (word v 4)) :
    let again := repeated s
    let pushed := memStore m (word v 4-8) (retPC again)
    ∃ a, StepsLe Img.image 10 (after s v m) (called again a pushed) ∧ Passed again v a m ∧
      memLoad pushed (word a 4) 64=retPC again := by
  let sp := word v 4
  have rd (i : Nat) (fit : i+8≤2320) : Readable m (atOff sp i) 8 := by
    have r := room.readAt (1328+i) 8 (by omega) (by decide)
    rw [offset] at r; exact r
  have r8 : Readable m (v[4].get 64+8) 8 := rd 8 (by decide)
  have r32 : Readable m (v[4].get 64+32) 8 := rd 32 (by decide)
  have r48 : Readable m (v[4].get 64+48) 8 := rd 48 (by decide)
  have push := room.writeAt 1320 8 (by decide) (by decide)
  have addr : base sp+BitVec.ofNat 64 1320=sp-8 := by unfold base; bv_omega
  rw [addr] at push
  have wr : Writable Img.image.code m (v[4].get 64-8) 8 := push
  have pc1 : Img.place_chat.pc code 56=retPC false := by decide +kernel
  have pc2 : Img.place_chat.pc code 135=retPC true := by decide +kernel
  have step (again : Bool) : ∃ a, (dispatch again v m).blockStep Img.image=
      .next (called again a (memStore m (sp-8) (retPC again))) ∧ Passed again v a m := by
    cases again <;> simp only [dispatch,dispatchLabel,Bool.false_eq_true,↓reduceIte,Thread.blockStep_enter lookup]
    all_goals first | rw [b9_eval] | rw [b31_eval]
    all_goals dsimp only
    case' false => rw [ite_eq_left r8,ite_eq_left r48,ite_eq_left r32,ite_eq_left wr,pc1]
    case' true => rw [ite_eq_left r8,ite_eq_left r32,ite_eq_left wr,pc2]
    all_goals rw [Thread.transfer_call_fn,Thread.enterFn_of_func encodeLookup,Thread.enter_of_func encodeLookup]
    all_goals
      refine ⟨_,rfl,?_⟩
      constructor <;> rfl
  obtain ⟨a,go,args⟩ := step (repeated s)
  have price : max 1 ((counts (dispatchLabel (repeated s))).length-0)≤9 := by cases s <;> decide
  have steps := (toDispatch s v m).trans (StepsLe.blockAt lookup go price)
  refine ⟨a,steps,args,?_⟩
  rw [args.rsp]
  exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ push

end ProvableZdr.Llama2c.ChatLoop.Prompt.Encode
