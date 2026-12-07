import ProvableZdr.Llama2c.ChatLoop.Public.ChatBack
import ProvableZdr.Llama2c.ChatLoop.FreeReceipt

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Composition.CallLegs

set_option maxHeartbeats 800000 in
/-- At the successor of chat's tail free, main block 26 physically carries
    the teardown registers and store of that allocator return. -/
theorem MainFrame.atMainReturn {l : Launch} {s : KernelState} {tp H o t sorted outer}
    (frame : MainFrame (heapEnv l) l.ports.model tp H o t sorted)
    (rel : ThreadRel Img.instrs 0
      (⟨"main",26,0,⟨o.values,Img.Fn.main.b26 Img.place_main,o.store⟩,outer⟩ : Thread KernelData) s) :
    Main.Cleanup.ChatBackSlot l H s := by
  have know (i : Nat) (hi : i < Reg.count) (mem : i ∈ ([3,4,5,22,53] : List Nat)) :
      o.values[i] = (argsOf (Machine.ThreadContext.capture s))[i] := by
    rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
    apply (rel.boundary.at_knows i i _).2
    change (i,i) ∈ entryMap (Img.Fn.main.live 26)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  refine frame.chatBack (l := l) (s := s) rel.store rfl rfl ?_ ?_ ?_ ?_ ?_
  · exact congrArg (Value.get 64) (rel.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.main.live 26); decide +kernel)).2
  · exact congrArg (Value.get 64) (rel.boundary.at_knows 3 3 (by change (3,3) ∈ entryMap (Img.Fn.main.live 26); decide +kernel)).2
  · exact congrArg (Value.get 64) (rel.boundary.at_knows 5 5 (by change (5,5) ∈ entryMap (Img.Fn.main.live 26); decide +kernel)).2
  · exact congrArg (Value.get 64) (know 53 (by decide) (by decide)).symm
  · exact congrArg (Value.get 1) (know 22 (by decide) (by decide)).symm

/-- Seal the tail free at main's actual RET successor and export its returned
    heap and teardown slot on that same physical prefix. -/
theorem MainFrame.paidAtMainReturn {l : Launch} {ds es c o I J tp keep ns k t sorted nextOuter}
    (frame : MainFrame (heapEnv l) l.ports.model tp J o t sorted)
    (entered : ThreadRel Img.instrs 0 (⟨"free",0,0,⟨c.args,Img.Fn.free.b0 Img.place_free,c.mem⟩,.call "main" 26 (some ⟨64,0x401293⟩) :: nextOuter⟩ :
      Thread KernelData) (atPrefix l ds))
    (back : ThreadRel Img.instrs 0 (⟨"main",26,0,⟨o.values,Img.Fn.main.b26 Img.place_main,o.store⟩,nextOuter⟩ :
      Thread KernelData) (atPrefix l es))
    (old : HeapAt l ds I) (prior : Receipts l ds I ns k)
    (hp : Mallocng.HeapPost ⟨c,heapEnv l,I,tp,keep⟩ o J Mallocng.freeScratch none)
    (inside : OpenHeapCall l ⟨ds,none,c.ret⟩ es) (later : ds.length < es.length)
    (ex : (Ladder.trace Spec.P l.initial es).ending = .exhausted) (pc : c.ret = 0x401293)
    (safe : Spec.Llama2c.Safe l.initial (atPrefix l es) l.tid l.ports)
    (current : (atPrefix l es).external.current = some l.tid)
    (user : ∃ t, (atPrefix l es).external.task? l.tid = some t ∧ t.phase = .user) :
    At l .chatBack (atPrefix l es) ∧ Main.BuildTokenizerSampler.poppedAt l ds es ∧
      ReturnedCall l ds es none ∧ HeapAt l es J ∧ Receipts l es J ns k ∧
      Main.Cleanup.ChatBackSlot l J (atPrefix l es) := by
  obtain ⟨e,found,rip⟩ := back.boundary.rip
  change Img.image.entry "main" = some e at found
  have linked : Img.image.entry "main" = some ⟨Img.Fn.main.fn,Img.place_main⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  have here : AtPC l (atPrefix l es) 0x401293 := ⟨⟨es,ex,rfl⟩,current,user,rip⟩
  have initialSP : c.rsp = reg (atPrefix l ds) .rsp := congrArg (Value.get 64)
    (entered.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.free.live 0); decide +kernel)).2
  have finalSP : word o.values 4 = reg (atPrefix l es) .rsp := congrArg (Value.get 64)
    (back.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.main.live 26); decide +kernel)).2
  have store : c.mem = (atPrefix l ds).external := entered.store
  have popped : Main.BuildTokenizerSampler.poppedAt l ds es := by
    refine ⟨finalSP.symm.trans (hp.returns.2.1.trans (congrArg (·+8) initialSP)),?_⟩
    rw [here.rip,←pc,←store,←initialSP]
    rfl
  obtain ⟨paid,heap,counts⟩ := tailFreeReceipt old prior hp inside later ex (pc ▸ here) popped back.store
  exact ⟨⟨here,trivial,safe⟩,popped,paid,heap,counts,frame.atMainReturn back⟩

end ProvableZdr.Llama2c.ChatLoop.Public
