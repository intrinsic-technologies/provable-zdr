import ProvableZdr.Llama2c.BuildTokenizer.BuildObjectWords
import ProvableZdr.Llama2c.BuildTokenizer.BuildHeaderLoad
import ProvableZdr.Llama2c.BuildTokenizer.BuildFieldReplies

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng BytePieces
set_option maxRecDepth 6000

structure FirstRecord (e : OpenEnv) (pages : ReadFileVector.Pages) (H : HeapState) (caller : Call) (t : Tables)
    (fp : Ptr) (left : Nat) (v : Regs) (m : KernelData) : Prop where
  regs : RecordRegs caller 0 fp e.tp v
  heap : HeapHere e.env H e.tp (recordKeep caller) m caller.rsp 32712 56
  file : RecordFile e pages H m fp 4 left
  vocabField : memLoad m (word v 5) 64=t.vocab
  scoreField : memLoad m (word v 5+8) 64=t.scores
  vocab : t.vocab=0 ∨ (t.vocab,256000)∈H.allocs
  scores : t.scores=0 ∨ (t.scores,128000)∈H.allocs
  account : e.acct H 0

theorem FirstRecord.scoreLive {e pages H caller t fp left v m}
    (a : FirstRecord e pages H caller t fp left v m) (yes : t.scores≠0) :
    FieldState e pages H caller (recordKeep caller) t fp 0 (filePos 0) left v m := by
  have score := a.scores.resolve_left yes
  refine ⟨by decide,a.regs,a.heap,a.file,a.vocabField,a.scoreField,score,?_,a.account⟩
  rcases a.vocab with empty|live
  · exact .inl ⟨rfl,empty⟩
  · exact .inr ⟨by decide,live,score,fun _ lt => (Nat.not_lt_zero _ lt).elim,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩

/-- An absent score allocation leads to a null destination at the first
    score read, even if the vocabulary allocation succeeded. -/
theorem FirstRecord.scoreNull {e pages H caller t fp left v m}
    (a : FirstRecord e pages H caller t fp left v m) (zero : t.scores=0) : Field.score.dst v m=0 := by
  change memLoad m (word v 5+8) 64+word v 3=_
  rw [a.scoreField,a.regs.offset,zero]; rfl

/-- The frozen header updates only RBP+28 in the caller frame. At the
    first record the table pointers are still the original two malloc
    results, whether each allocation succeeded or returned null. -/
theorem BeforeMainOpen.firstRecord {e pages caller c keep v m w o rs x prior args next log testRegs y}
    (h : BeforeMainOpen e caller c keep v m) (facts : MainFiles e pages e.heap (word v 3) m)
    (vocab : memLoad m (word v 5) 64=0 ∨ (memLoad m (word v 5) 64,256000)∈e.heap.allocs)
    (scores : word v 0=0 ∨ (word v 0,128000)∈e.heap.allocs)
    (history : SafeLog prior) (arg : OpenArgs v w)
    (reply : (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o rs) (nz : word o.values 0≠0)
    (test : RegistersKeptBut [19] o.values x) (stack : caller.rsp.toNat+56≤AddressSpace.userAddressLimit)
    (buffer : (word o.values 0).toNat+1264≤AddressSpace.userAddressLimit) (issued : ReadArgs .header x args o.store)
    (post : Fread.regularSpec.post (readCtx .header x args o.store) next log) (full : word next.values 0=1)
    (countTest : RegistersKeptBut [19] next.values testRegs) (zero : y[3]=⟨64,0⟩)
    (first : RegistersKeptBut [3,19,20,21] testRegs y) (rules : AcctRules e) (front2 : e.front e.heap 2) :
    ∃ H left, FirstRecord e pages H caller ⟨memLoad m (word v 5) 64,word v 0⟩ (word x 0) left y next.store ∧
      H.allocs=(word x 0,allocationBytes)::e.heap.allocs ∧ SafeLog ((prior++rs)++log) := by
  let d := readCtx .header x args o.store
  have reached := h.opened history arg reply nz test
  obtain ⟨H,allocs,g,⟨r0,ch⟩,base⟩ := h.headerGuard facts history arg reply nz test stack buffer issued
  obtain ⟨heap,⟨left,file⟩,frame⟩ := g.afterFull post full
  have r := (reached.firstRegs issued post countTest).2 y zero first
  have fp : Fread.fp d=word x 0 := issued.file
  have num : (Fread.size d).toNat=4 := (show Fread.size d=4 from issued.size) ▸ rfl
  have kept {k : Nat} (depth : k≤600) (sep : 580≤k) :=
    h.headerLoad (bits:=64) (k:=k) arg reply nz reached issued g frame (by omega) (by decide)
      (by change 8≤k+56; omega) (.inl (by change 580≤k; omega))
  obtain ⟨vKept,sKept,_,_⟩ := openedWords (mainByteLayout h.layout h.heap h.regs (by decide))
  have fromV : memLoad (openedMem v m) (caller.rsp-600) 64=memLoad m (word v 5) 64 := by
    rw [←h.regs.object]; exact vKept
  have fromS : memLoad (openedMem v m) (caller.rsp-592) 64=word v 0 := by
    have addr : word v 5+8=caller.rsp-592 := by rw [h.regs.object]; bv_omega
    rw [←addr]; exact sKept
  refine ⟨H,left,⟨r,heap,(by change RecordFile e pages H next.store (Fread.fp d) (0+(Fread.size d).toNat) left at file; rw [fp,num] at file; exact file),?_,?_,vocab.imp_right (fun own => allocs ▸ List.mem_cons_of_mem _ own),
    scores.imp_right (fun own => allocs ▸ List.mem_cons_of_mem _ own),
    rules.frontDone H (rules.frontStep e.heap H 2 r0 front2 (by decide) ch base)⟩,allocs,safeAppend reached.history (readReplies post)⟩
  · rw [r.object]; exact (kept (k:=600) (by decide) (by decide)).trans fromV
  · have addr : word y 5+8=caller.rsp-592 := by rw [r.object]; bv_omega
    rw [addr]; exact (kept (k:=592) (by decide) (by decide)).trans fromS

end ProvableZdr.Llama2c.BuildTokenizer.Build
