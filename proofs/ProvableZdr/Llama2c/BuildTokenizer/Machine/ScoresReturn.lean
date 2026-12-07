import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontReturn
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableInvoke

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Build Llama2c.Main.BuildTokenizerSampler Musl.Stdio

/-- Block 1 has stored the vocabulary pointer and pushed 0x40421b.
    The score request uses the physical store at this prefix. -/
structure ScoresEntry (l : Launch) (entry : List Decision) (H₀ : HeapState) (ds : List Decision)
    (J : HeapState) (x : State image) (w : Regs) (vocab : Ptr) : Prop
    extends FrontReached l entry H₀ ds J x 1 80 where
  running : ∃ u, Thread.enterFn image "malloc" w x.machine.external (frames 2 0x40421b entryStack) = some u ∧ Running x l.tid u
  prepared : TablePrepared (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry))
    (tableCall l J (atPrefix l entry) w x.machine.external) 0x40421b
  size : word w 7=128000
  stored : memLoad x.machine.external (reg (atPrefix l entry) .rsp+8+368) 64=vocab
  count : memLoad x.machine.external (reg (atPrefix l entry) .rsp+8+368+24) 32=32000
  allocation : FrontAllocation H₀ J vocab 256000
  retained : ∀ r ∈ H₀.allocs, r ∈ J.allocs
  files : BeforeFopen l entry J x.machine
  memory : FrontMemory (atPrefix l entry) H₀ x.machine.external
  controls : FrontControls (atPrefix l entry) w

/-- Every first RET of the score malloc reaches B2 with both table
    results, including nulls, and exactly two charged table requests. -/
theorem scoresThen {l entry H₀ ds H x w vocab b}
    (cut : CutState l .tokenizer entry H₀) (slot : TokenizerSlot l H₀ (atPrefix l entry))
    (src : ScoresEntry l entry H₀ ds H x w vocab)
    (next : ∀ {finish J y tables}, TablesBack l entry H₀ finish J y tables →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) finish y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine
      (b + (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1 + armedCount x.machine.external)) := by
  let s := atPrefix l entry
  let base := reg s .rsp+8
  let hc := tableCall l H s w x.machine.external
  obtain ⟨u,actual,run⟩ := src.running
  have size : (word hc.call.args 7).toNat=128000 := by change (word w 7).toNat=_; rw [src.size]; rfl
  have sp : hc.call.rsp=(reg s .rsp+8+968)-1056 := (mainCaller_rsp s) ▸ src.prepared.registers.sp
  have pos : ((reg s .rsp+8+968)-1056).toNat=(reg s .rsp+8+968).toNat-1056 :=
    slot.heap.window.at_ (k:=1056) (by decide)
  have floor := slot.layout.stackBase
  have top := slot.top
  change 0x419000 ≤ (reg s .rsp+8+968).toNat-32712 at floor
  change (reg s .rsp+8+968).toNat+56 ≤ _ at top
  apply tableInvoke .scores (c:=hc) src.toFrontReached src.prepared actual run rfl
    (src.frame.walk.closed cut.closed) rfl size (by decide) (by rw [sp,pos]; omega) (by rw [sp,pos]; omega)
  dsimp only
  intro q z rs o i y J inside hist move ex dest ag running only paid acct bound
  obtain ⟨reached,files,regs,_⟩ := tableReturned .scores (.inr rfl) slot src.toFrontReached src.files
    src.retained run.current src.prepared paid ex dest ag running only acct bound
  have out : o.store=y.machine.external := paid.stored.trans (congrArg (fun s : KernelState => s.external) dest)
  have rax : word o.values 0=reg y.machine .rax := dest ▸ paid.rax
  have bank : (base,976) ∈ hc.keep := tableCall.mainKeep (by simp [samplerKeep,base,s])
  have vocabWord : memLoad o.store (base+368) 64 = vocab :=
    (Musl.Stdio.FileHeap.fieldKept (off:=368) paid.post.keep bank (by decide)).trans src.stored
  have countAddr : base+368+24=base+BitVec.ofNat 64 392 := by bv_omega
  have countWord : memLoad o.store (base+368+24) 32=32000 := by
    have same : memLoad o.store (base+BitVec.ofNat 64 392) 32=memLoad hc.call.mem (base+BitVec.ofNat 64 392) 32 :=
      Musl.Stdio.FileHeap.fieldKept paid.post.keep bank (by decide)
    rw [←countAddr] at same
    exact same.trans src.count
  apply next (J:=J) (tables:=⟨vocab,word o.values 0⟩)
  refine ⟨reached,⟨o.values,out ▸ running,regs⟩,paid.tables size src.retained src.allocation,?_,rax.symm,?_,files,
    fun r hr => paid.keepsAllocation r (src.retained r hr),
    out ▸ tableMemoryReturned src.toFrontReached src.memory src.retained src.prepared paid, ?_⟩
  · rw [reached.frame.rbp,←out]; exact vocabWord
  · rw [reached.frame.rbp,←out]; exact countWord
  · have eq39 : (argsOf (Machine.ThreadContext.capture y.machine))[39] = o.values[39] := by
      rw [argsOf_get, Reg.ofContext_capture]
      exact ((ScratchDepth.Interior.running_relation ag running).boundary.at_knows 39 39
        (by change (39,39) ∈ entryMap (Img.Fn.build_tokenizer.live 2); decide)).2.symm
    have abi : savedControls o.values = savedControls w := paid.post.returns.2.2.2.2.2.2.2.2
    exact (congrArg (fun val : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (val.get 32))
      eq39).trans ((congrArg Prod.snd abi).trans src.controls)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
