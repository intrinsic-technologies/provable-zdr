import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableInvoke
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableContext
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableMapping

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng ScratchDepth.Interior Build Img Llama2c.Main.BuildTokenizerSampler



/-- Execute the vocabulary malloc at B1 and pass its real first RET, heap and
    updated accounts to the first builder return block. -/
theorem vocabMallocFromEntry {l entry H ds x w b}
    (cut : CutState l .tokenizer entry H) (slot : TokenizerSlot l H (atPrefix l entry))
    (src : TableEntry l entry H ds x w)
    (next : ∀ {q z rs o i y J}, let finish := q ++ [.run i]
      let c := tableCall l H (atPrefix l entry) w x.machine.external
      AllocatorInterior l instrs ds x (frames 1 0x40420f entryStack) q z →
      NativeReplies l ds q rs → (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
      (Ladder.trace P l.initial finish).ending = .exhausted → atPrefix l finish = y.machine →
      Agrees instrs.lifting y → Running y l.tid (block 1 Fn.build_tokenizer.b1 o.values o.store entryStack) →
      OnlyTask y.machine l.tid → TablePrepared (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) c 0x40420f →
      memLoad c.call.mem (word (entryCall (atPrefix l entry)).args 7+24) 32=32000 →
      TablePayment l ds finish c o rs J ((frontPrefix 0).reverse.map Budget.need).sum →
      FrontAccount l J 1 → FrontBound l finish 1 →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) finish y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine
      (b + (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1 + armedCount x.machine.external)) := by
  let s := atPrefix l entry
  let c := tableCall l H s w x.machine.external
  have fn : image.func "malloc" = some (Fn.malloc.ir place_malloc) := rfl
  have entered : Thread.enterFn image "malloc" w (firstMem (entryCall s)) (frames 1 0x40420f entryStack) =
      some (tableTarget s w) := by rw [Thread.enterFn_of_func fn]; rfl
  obtain ⟨u,run,shift⟩ := src.running
  obtain ⟨times,actual⟩ := shiftedMallocEntry entered src.agrees run shift
  have passed := entryEntered cut slot
  have layout : ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (mainCaller s).rsp 32712 56 := mainCaller_rsp s ▸ slot.layout
  have start := tableModelKeep (slotMainHeap slot) layout slot.built.mapping
  have si : word (entryCall s).args 6 = reg s .rsi := by simp only [entryCall,word,argsOf_get]; rfl
  have path : ParsedPath H s.external (reg s .rsp+8) (reg s .rsi) 116 := slot.path
  obtain ⟨read,_,_,_,high,_,apart⟩ := path
  have limit : TokDataLimit s.external := fun _ _ proc lim => cut.kernel.dataLimit.soft proc lim
  obtain ⟨prepared,count⟩ := prepareVocab start passed layout (si ▸ read)
    (by rw [mainCaller_rsp,si]; exact high) (si ▸ apart) src.args src.account limit times

  have size : (word c.call.args 7).toNat = frontRequest 0 := by
    change (word w 7).toNat = 256000
    rw [src.args.bytes]; rfl
  have atStack : c.call.rsp = (reg s .rsp+8+968)-1056 := by
    change word w 4 = _
    rw [src.args.sp,entryCall_rsp]; dsimp only [s]; bv_omega
  have pos : ((reg s .rsp+8+968)-1056).toNat = (reg s .rsp+8+968).toNat - 1056 :=
    slot.heap.window.at_ (k:=1056) (by decide)
  have top := slot.top
  have floor := slot.layout.stackBase
  change (reg s .rsp+8+968).toNat+56 ≤ _ at top
  change 0x419000 ≤ (reg s .rsp+8+968).toNat-32712 at floor
  apply tableInvoke .table (c:=c) src.toFrontReached prepared actual run rfl
    (src.frame.walk.closed cut.closed) rfl size (by decide) (by rw [atStack,pos]; omega) (by rw [atStack,pos]; omega)
  dsimp only
  intro q z rs o i y J inside hist move ex endpoint ag runs only paid selected all_
  exact next inside hist move ex endpoint ag runs only prepared count paid selected all_

end ProvableZdr.Llama2c.BuildTokenizer.Machine
