import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Block
import ProvableZdr.Llama2c.ChatLoop.Output.Resume

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c.ChatLoop Llama2c.ChatLoop.Output Llama2c.Main.BuildTokenizerSampler
open Img.Fn.chat
open ForwardSite (lookup)
open Compute.Greedy (Site)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

private theorem keeps65 : BodyKeeps (b65 Img.place_chat) := by check_file_body b65
private theorem keeps66 : BodyKeeps (b66 Img.place_chat) := by check_file_body b66
private theorem keeps67 : BodyKeeps (b67 Img.place_chat) := by check_file_body b67
private theorem keeps68 : BodyKeeps (b68 Img.place_chat) := by check_file_body b68
private theorem keeps78 : BodyKeeps (b78 Img.place_chat) := by check_file_body b78
private theorem keeps79 : BodyKeeps (b79 Img.place_chat) := by check_file_body b79
private theorem keeps80 : BodyKeeps (b80 Img.place_chat) := by check_file_body b80
theorem enterPieceCall {v m} (s : Site) (op : Operation)
    (room : Decode.Scan.Room v m) (ref : Readable m 0x416fd0 8 ∧ memLoad m 0x416fd0 64=Musl.Stdio.stdout) :
    ∃ c, WalkLe 5 ((Decode.Filter.block s op.phase v m).withStack []) (called s op c []) ∧ CallArgs s op v m c := by
  let sp := word v 4
  let n := memStore (spill s v m) (sp-8) (returnPC s op)
  have save : Writable Img.image.code m (word v 4+64) 4 := Decode.Scan.plus v 64 ▸ room.writeAt 1184 4 (by decide) (by decide)
  have push := Decode.Scan.pushAddr v ▸ room.sub 1112 8 (by decide) (by decide)
  have fr := spillFrame s v m
  have wr : Writable Img.image.code (spill s v m) (v[4].get 64-8) 8 := fr.writable push.write
  have ref1 : Img.place_chat.pc code 283+7+(Img.place_chat.rel32 code 29).signExtend 64=0x416fd0 := by decide +kernel
  have ref2 : Img.place_chat.pc code 245+7+(Img.place_chat.rel32 code 25).signExtend 64=0x416fd0 := by decide +kernel
  have go : ∃ a, ((Decode.Filter.block s op.phase v m).withStack []).blockStep Img.image=.next (called s op ⟨a,n⟩ []) ∧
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
  refine ⟨c,chatBlockRun rfl rfl rfl step (by cases s <;> cases op <;> first | exact keeps78 | exact keeps79 | exact keeps65 | exact keeps67) (by cases s <;> cases op <;> exact of_decide_eq_true rfl) count,rsp,tag,ret,fmt,out,bank,df,rfl,?_⟩
  rintro rfl
  have saved := Decode.Scan.plus v 64 ▸ room.readAt 1184 4 (by decide) (by decide)
  have apart := room.apartAt 1184 4 1112 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Decode.Scan.plus v 64,Decode.Scan.pushAddr] at apart
  have keep : memLoad n (word v 4+64) 32 = memLoad (spill .subsequent v m) (word v 4+64) 32 := memLoad_memStore_apart_kernel (spill .subsequent v m) (returnPC .subsequent op) saved.1 (Apart.of_space' fr.space apart)
  exact keep.trans (memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ save)

theorem resumePieceCall (s : Site) (op : Operation) (v : Regs) (m : KernelData)
    (sample : BitVec 32) (saved : s=.subsequent → Readable m (word v 4+64) 4 ∧ memLoad m (word v 4+64) 32=sample) :
    ∃ w, WalkLe 2 (returned s op v m []) (continuation s op w m []) ∧ Reloaded s op v w sample := by
  cases s with
  | initial =>
    have same : Reloaded .initial op v v sample := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,fun _ => rfl,fun h => nomatch h⟩
    cases op with
    | print => exact ⟨v,(fun _ => ⟨0,by decide,.done _⟩),same⟩
    | flush =>
      have bank : v.select (RegMap.args (entryMap (live 80)) 55)=v := by
        have id : ∀ j : Fin Reg.count, (RegMap.args (entryMap (live 80)) 55)[j]=j := by decide +kernel
        apply Vector.ext; intro i hi; simp only [Values.getElem_select]
        exact congrArg (fun j : Fin Reg.count => v[j]) (id ⟨i,hi⟩)
      have move : (returned .initial .flush v m []).blockStep Img.image=.next (continuation .initial .flush v m []) := by
        simp only [Output.returned,returnLabel,returnBody,Thread.blockStep_enter lookup,b80_eval,Thread.transfer_jump_local,
          Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
        exact congrArg (fun w => Thread.Outcome.next (continuation .initial .flush w m [])) bank
      exact ⟨v,chatBlockRun rfl rfl rfl move keeps80 (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl),same⟩
  | subsequent =>
    obtain ⟨rd,value⟩ := saved rfl
    unfold word at rd value
    have move : ∃ w, (returned .subsequent op v m []).blockStep Img.image=.next (continuation .subsequent op w m []) ∧
        Reloaded .subsequent op v w sample := by
      cases op <;> simp only [Output.returned,returnBody,returnLabel,Thread.blockStep_enter lookup]
      all_goals first | rw [b66_eval] | rw [b68_eval]
      all_goals rw [ite_eq_left rd,value,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      case print =>
        exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,fun _ => rfl,fun _ => by simp [word,Value.get]⟩
      case flush =>
        refine ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,?_,fun _ => rfl⟩
        rintro (h|h) <;> cases h
    obtain ⟨w,step,post⟩ := move
    exact ⟨w,chatBlockRun rfl rfl rfl step (by cases op with | print => exact keeps66 | flush => exact keeps68) (by cases op <;> exact of_decide_eq_true rfl) (by cases op <;> exact of_decide_eq_true rfl),post⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
