import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontReturn
import ProvableZdr.Llama2c.BuildTokenizer.Machine.VocabEntry

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Build Img Llama2c.Main.BuildTokenizerSampler

/-- Builder block 1 at the vocabulary table's first RET. The full keep list
    is still available for the score allocation after the two stack writes. -/
structure VocabBack (l : Launch) (entry : List Decision) (H₀ : HeapState) (ds : List Decision)
    (J : HeapState) (x : State image) (v : Regs) : Prop extends FrontReached l entry H₀ ds J x 1 72 where
  running : Running x l.tid (block 1 Fn.build_tokenizer.b1 v x.machine.external entryStack)
  registers : AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078
  here : Calls.HeapHere (heapEnv l) J 0x418078 (tableRanges (atPrefix l entry)) x.machine.external
    (mainCaller (atPrefix l entry)).rsp 32712 56
  allocation : FrontAllocation H₀ J (word v 0) 256000
  retained : ∀ r ∈ H₀.allocs, r ∈ J.allocs
  count : memLoad x.machine.external (word v 5+24) 32=32000
  files : BeforeFopen l entry J x.machine
  memory : FrontMemory (atPrefix l entry) H₀ x.machine.external
  controls : FrontControls (atPrefix l entry) v

/-- Play the full first malloc from B1, including scheduler and timer turns,
    and resume with the saved builder frame whether RAX is zero or allocated. -/
theorem vocabThen {l entry H ds x w b} (cut : CutState l .tokenizer entry H)
    (slot : TokenizerSlot l H (atPrefix l entry))
    (slotMainHeap : TokenizerSlot l H (atPrefix l entry) → MainHeap (mainCaller (atPrefix l entry)) (siteRegs (atPrefix l entry)) (atPrefix l entry).external (heapEnv l) H 0x418078 (samplerKeep (atPrefix l entry).external (reg (atPrefix l entry) .rsp+8)) 32712 56)
    (entryEntered : CutState l .tokenizer entry H → TokenizerSlot l H (atPrefix l entry) → Entered (siteRegs (atPrefix l entry)) (atPrefix l entry).external (entryCall (atPrefix l entry)))
    (mainCaller_rsp : ∀ s : KernelState, (mainCaller s).rsp = reg s .rsp+8+968)
    (entryCall_rsp : ∀ s : KernelState, (entryCall s).rsp = reg s .rsp)
    (checkedPath : ParsedPath H (atPrefix l entry).external (reg (atPrefix l entry) .rsp+8) (reg (atPrefix l entry) .rsi) 116)
    (src : TableEntry l entry H ds x w)
    (next : ∀ {finish J y v}, VocabBack l entry H finish J y v →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) finish y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine
      (b + (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1 + armedCount x.machine.external)) := by
  apply vocabMallocFromEntry cut slot src
  dsimp only
  intro q z rs o i y J inside hist move ex dest ag run only prepared count paid acct bound
  let s := atPrefix l entry
  let base := reg s .rsp+8
  let hc := tableCall l H s w x.machine.external
  obtain ⟨u,running,_⟩ := src.running
  obtain ⟨reached,files,regs,here⟩ := tableReturned .table (.inl rfl) slot src.toFrontReached src.files
    (fun _ h => h) running.current prepared paid ex dest ag run only acct bound
  have store : o.store = y.machine.external := paid.stored.trans (congrArg (fun s : KernelState => s.external) dest)
  have oldPtr : word (entryCall s).args 7=base+368 := by
    rw [←src.args.object]; change word hc.call.args 5=_
    rw [prepared.registers.object,mainCaller_rsp]; dsimp [base,s]; bv_omega
  have newPtr : word o.values 5=base+368 := by rw [regs.object,mainCaller_rsp]; dsimp [base,s]; bv_omega
  have bank : (base,976) ∈ hc.keep := tableCall.mainKeep (by simp [samplerKeep,base,s])
  have same : memLoad o.store (base+BitVec.ofNat 64 392) 32=memLoad hc.call.mem (base+BitVec.ofNat 64 392) 32 :=
    Musl.Stdio.FileHeap.fieldKept paid.post.keep bank (by decide)
  have addr : base+368+24=base+BitVec.ofNat 64 392 := by bv_omega
  have nbytes : (word hc.call.args 7).toNat=256000 := by change (word w 7).toNat=_; rw [src.args.bytes]; rfl
  apply next (J:=J) (v:=o.values)
  refine ⟨reached,store ▸ run,regs,store ▸ here,paid.allocation nbytes (fun _ h => h),paid.keepsAllocation,?_,files,
    store ▸ tableMemoryReturned src.toFrontReached src.memory
      (fun _ h => h) prepared paid,
    (congrArg Prod.snd paid.post.returns.2.2.2.2.2.2.2.2).trans (congrArg Prod.snd src.args.controls)⟩
  rw [oldPtr,addr] at count
  rw [←store,newPtr,addr]
  exact same.trans count

end ProvableZdr.Llama2c.BuildTokenizer.Machine
