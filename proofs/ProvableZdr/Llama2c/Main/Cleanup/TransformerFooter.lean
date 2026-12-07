import ProvableZdr.Llama2c.Main.Cleanup.TransformerReady
import ProvableZdr.Llama2c.Main.Cleanup.ReleaseStdio
import ProvableZdr.Llama2c.Main.Cleanup.NativeEntry
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.RunState

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

/-- Live RSP, TLS and DF at the actual successor, main block 30. -/
theorem backRegisters {y tid o} (ag : Agrees Img.instrs.lifting y)
    (run : Running y tid (LegPlans.Site.freeTransformer.back o [])) :
    reg y.machine .rsp=word o.values 4 ∧
    word (argsOf (ThreadContext.capture y.machine)) 53=word o.values 53 ∧
    (argsOf (ThreadContext.capture y.machine))[22]=o.values[22] ∧
    y.machine.RIP=Cut.transformerFreed.pc ∧ y.machine.external=o.store := by
  have here := (runningAt ag run).2
  have live : ∀ i∈([4,22,53] : List Nat), (i,i)∈entryMap (Img.Fn.main.live 30) := by decide +kernel
  have atReg (i : Nat) (hi : i<Reg.count) (member : i∈([4,22,53] : List Nat)) :
      (argsOf (ThreadContext.capture y.machine))[i]=o.values[i] := by
    rw [argsOf_get,Reg.ofContext_capture]
    exact (here.at_knows i i (live i member)).2.symm
  refine ⟨(argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (atReg 4 (by decide) (by decide))),
    congrArg (Value.get 64) (atReg 53 (by decide) (by decide)),atReg 22 (by decide) (by decide),?_,(runningAt ag run).1.symm⟩
  obtain ⟨e,atMain,rip⟩ := here.rip
  have e' : Img.image.entry "main"=some ⟨Img.Fn.main.fn,Img.place_main⟩ := rfl
  cases Option.some.inj (e'.symm.trans atMain)
  exact rip

private theorem footprintWord {l s z J base pages off value} {m : KernelData}
    (retained : Retained l s base (mainKeep base) pages false m J) (store : z.external=m)
    (fit : off+8≤976) (old : Word s (base+BitVec.ofNat 64 off) 8 (BitVec.toNat (w:=64) value)) :
    Word z (base+BitVec.ofNat 64 off) 8 value.toNat := by
  have rd : Readable m base 976 := retained.heap.keepMapped (base,976) List.mem_cons_self
  have addr := toNat_add_ofNat rd.1 (show off<976 by omega)
  have read : Readable z.external (base+BitVec.ofNat 64 off) 8 := by
    rw [store]; exact rd.sub (by rw [addr]; omega) (by rw [addr]; omega)
  apply BuildTokenizerSampler.wordOfLoad read (by decide) (old.bound (by decide))
  rw [store]; exact (ByteFrame.keptLoad retained.words List.mem_cons_self fit).trans (Epilogue.loadSaved old)

theorem savedAfter {l ds finish J m pages}
    (before : Saved l .freeTransformer ds) (extends_ : ds <+: finish)
    (rsp : reg (atPrefix l finish) .rsp=reg (atPrefix l ds) .rsp+8)
    (retained : Retained l (atPrefix l ds) (reg (atPrefix l finish) .rsp) (mainKeep (reg (atPrefix l finish) .rsp))
      pages false m J) (store : (atPrefix l finish).external=m) : Saved l .transformerFreed finish := by
  obtain ⟨enter,tail,left,atMain,_,sp,pc,words⟩ := before
  change reg (atPrefix l ds) .rsp+8=reg (atPrefix l enter) .rsp-968 at sp
  have base := rsp.trans sp
  obtain ⟨legs,rfl⟩ := extends_
  refine ⟨enter,tail++legs,by rw [left,List.append_assoc],atMain,trivial,?_,?_,?_⟩
  · change _+0=_; simpa using base
  · rw [←base] at pc ⊢; exact footprintWord retained store (value:=0x405ef3) (off:=968) (by decide) pc
  · intro a listed
    have old := words a listed
    rw [←base] at old ⊢
    apply footprintWord retained store _ old
    simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem readsAfter {l s base pages m H} (held : Retained l s base (mainKeep base) pages false m H)
    (reads : ExitReads s.external) (tid : memLoad s.external 0x4180a8 32=BitVec.ofNat 32 l.tid.val) :
    ExitReads m ∧ memLoad m 0x4180a8 32=BitVec.ofNat 32 l.tid.val := by
  have cell {a : BitVec 64} {n : Nat} (member : (a,n)∈staticKeep) :
      Readable m a n ∧ memLoad m a (8*n)=memLoad s.external a (8*n) := by
    have keep : (a,n)∈mainKeep base := List.mem_cons_of_mem _ member
    have access := held.heap.keepMapped _ keep
    have words := Musl.Stdio.FileHeap.fieldKept (off:=0) (bits:=8*n) held.words keep (by simp)
    exact ⟨access.sub (Nat.le_refl _) (by dsimp; omega),by simpa only [Musl.Stdio.field,BitVec.add_zero] using words⟩
  have f := cell (a:=0x416fa8) (n:=8) (by decide)
  have w := cell (a:=0x416fe0) (n:=8) (by decide)
  have lock := cell (a:=0x417328) (n:=4) (by decide)
  have word_ := cell (a:=0x4180a8) (n:=4) (by decide)
  exact ⟨⟨⟨f.1,f.2.trans reads.fini.2⟩,⟨w.1,w.2.trans reads.weak.2⟩,⟨lock.1,lock.2.trans reads.lock.2⟩,
    word_.1,(cell (a:=0x417320) (n:=1) (by decide)).1⟩,word_.2.trans tid⟩

theorem stdioAfter {l s z base pages m H J}
    (held : Retained l s base (mainKeep base) pages false m J) (files : StdioInv l s H)
    (store : z.external=m) (pipes : PipeFrame l z) : StdioInv l z J := by
  have bytes := ByteFrame.keptMono held.words (fun r (hr : r∈Musl.Stdio.FileHeap.staticRanges) =>
    List.mem_cons_of_mem _ (List.mem_append_left _ hr))
  apply stdioAfterReleaseOf files (store ▸ held.permissions) (store ▸ bytes) (store ▸ held.image) pipes
  intro id found
  obtain ⟨q,seen⟩ := found
  have same := held.pipeBefore (id:=id) (store ▸ seen)
  simp only [Llama2c.pipeBytes,seen,same]

private theorem fsFromABI {d : Call} {o} (abi : d.Returns o) : word o.values 53=word d.args 53 :=
  congrArg Prod.fst abi.2.2.2.2.2.2.2.2

/-- Reassemble the row's back cut at the actual RET into main, using the
    receipt chain and the retained frame for the same final abstract heap. -/
theorem rowReturn {l ds finish H J y o}
    (cut : CutState l .freeTransformer ds H)
    (ex : (Ladder.trace P l.initial finish).ending=.exhausted) (state : atPrefix l finish=y.machine)
    (ag : Agrees Img.instrs.lifting y) (run : Running y l.tid (LegPlans.Site.freeTransformer.back o []))
    (safe : Safe l.initial y.machine l.tid l.ports) (pipe : PipeFrame l y.machine)
    (abi : (⟨argsOf (ThreadContext.capture (atPrefix l ds)),(atPrefix l ds).external⟩ : Call).Returns o) (df : o.values[22].get 1=0)
    (retained : let s := atPrefix l ds; let base := reg s .rsp+8
      Retained l s base (mainKeep base) H.dataPages false o.store J)
    (heap : HeapAt l finish J) (receipts : WalkReceipts l finish ds finish)
    (budget : BudgetAt l .transformerFreed J) :
    RowReturn l .freeTransformer (atPrefix l ds) ds finish J := by
  let s := atPrefix l ds
  let base := reg s .rsp+8
  obtain ⟨res,_⟩ := (show Resources l s base ∧ Cleanup.Transformer l H s base from cut.extra)
  obtain ⟨sp,fs,dfReg,rip,memory⟩ := backRegisters ag run
  let outer : Call := ⟨argsOf (ThreadContext.capture s),s.external⟩
  change outer.Returns o at abi
  have beginSP : outer.rsp=reg s .rsp := by
    change word (argsOf (ThreadContext.capture s)) 4=reg s .rsp
    unfold word; rw [argsOf_get]; rfl
  have rsp : reg (atPrefix l finish) .rsp=base := state ▸ (sp.trans (abi.2.1.trans (congrArg (fun p : BitVec 64 => p+8) beginSP)))
  have mem : (atPrefix l finish).external=o.store := state ▸ memory
  have fsRet := fsFromABI abi
  have res' : Resources l (atPrefix l finish) base := ⟨state ▸ fs.trans (fsRet.trans res.fs),mem ▸ retained.heap.errno,
    state ▸ (congrArg (Value.get 1) dfReg).trans df,res.aligned,mem ▸ retained.heap.window,res.foreignStack,res.stackBase⟩
  have kernel : KernelFacts l (atPrefix l finish) := KernelFacts.of_store retained.kernel mem
  have streams := stdioAfter retained cut.files mem (state ▸ pipe)
  have pc : AtPC l (atPrefix l finish) Cut.transformerFreed.pc := ⟨⟨finish,ex,rfl⟩,state ▸ run.current,state ▸ run.user,state ▸ rip⟩
  obtain ⟨reads,tid⟩ := readsAfter retained cut.shutdown (cut.tid (by decide))
  exact ⟨⟨pc,trivial,state ▸ safe⟩,rsp,streams.budget,heap,receipts,budget,streams,kernel,
    state ▸ Reentry.ofRunning Img.instrs rfl ag run .transformerFreed rip,
    savedAfter cut.saved receipts.prefix rsp (by rw [rsp]; exact retained) mem,mem ▸ reads,mem ▸ tid,
    fun cold => (retained.warm cold).elim,⟨by rw [rsp]; exact res',retained.warm⟩⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
