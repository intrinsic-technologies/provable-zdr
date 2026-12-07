import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordLoads
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordFields
import ProvableZdr.Llama2c.BuildTokenizer.BuildReadReplies
import ProvableZdr.Llama2c.BuildTokenizer.FileFields
import ProvableZdr.Llama2c.BuildTokenizer.DataLimit

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng
open Llama2c.ReadCheckpoint (StdioLayout)
open Basic.Frame (Survives freadWrites)
set_option maxRecDepth 6000

structure FieldState (e : OpenEnv) (pages : ReadFileVector.Pages) (H : HeapState) (caller : Call)
    (keep : List Range) (t : Tables) (fp : Ptr) (i pos left : Nat) (v : Regs) (m : KernelData) : Prop where
  inside : i<32000
  regs : RecordRegs caller i fp e.tp v
  heap : HeapHere e.env H e.tp keep m caller.rsp 32712 56
  file : RecordFile e pages H m fp pos left
  vocabField : memLoad m (word v 5) 64=t.vocab
  scoreField : memLoad m (word v 5+8) 64=t.scores
  scores : (t.scores,128000)∈H.allocs
  records : (i=0 ∧ t.vocab=0) ∨ Records t H m i
  account : e.acct H i

theorem FieldState.enter {e pages H caller keep t fp i pos left v m f w}
    (a : FieldState e pages H caller keep t fp i pos left v m)
    (which : f=.score ∨ f=.length) (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (inode : Spec.Llama2c.FileIs e.initial e.streams.tok Spec.Llama2c.tokBytes.toList)
    (stack : caller.rsp.toNat+56≤AddressSpace.userAddressLimit)
    (limits : ∀ x∈H.allocs,x.1.toNat+x.2≤AddressSpace.userAddressLimit)
    (issued : ReadArgs f v w m) : EnteredItem e pages H caller (readCtx f v w m) keep pos left :=
  a.regs.enteredField a.inside which a.file a.heap layout inode (fun _ => a.scoreField ▸ a.scores) stack limits issued

theorem FieldState.lengthTarget {e pages H caller keep t fp i pos left v m w}
    (a : FieldState e pages H caller keep t fp i pos left v m) (issued : ReadArgs .length v w m)
    (g : EnteredItem e pages H caller (readCtx .length v w m) keep pos left) :
    let d := readCtx .length v w m
    Within (Fread.dst d,(Fread.size d).toNat) (windowRange d.rsp 2208 1112) := by
  let d := readCtx .length v w m
  have dst : Fread.dst d=caller.rsp-1036 := issued.dst.trans a.regs.lengthAddr
  have size : Fread.size d=4 := issued.size
  have rsp : d.rsp.toNat=caller.rsp.toNat-1056 := g.sp ▸ a.heap.window.at_ (by decide : 1056≤32712)
  have dstN : (Fread.dst d).toNat=caller.rsp.toNat-1036 := dst ▸ a.heap.window.at_ (by decide : 1036≤32712)
  have low := a.heap.window.low
  change (d.rsp-BitVec.ofNat 64 2208).toNat≤(Fread.dst d).toNat ∧ (Fread.dst d).toNat+(Fread.size d).toNat≤(d.rsp-BitVec.ofNat 64 2208).toNat+(2208+1112)
  rw [g.window.base,rsp,dstN,size]
  change _ ∧ caller.rsp.toNat-1036+4≤_; omega

theorem FieldState.target {e pages H caller keep t fp i pos left v m f w}
    (a : FieldState e pages H caller keep t fp i pos left v m)
    (which : f=.score ∨ f=.length) (issued : ReadArgs f v w m)
    (g : EnteredItem e pages H caller (readCtx f v w m) keep pos left) :
    RecordTarget (readCtx f v w m) t H i := by
  let d := readCtx f v w m
  rcases which with rfl|rfl
  · apply RecordTarget.score
    · change word w 7=_; rw [issued.dst]; change memLoad m (word v 5+8) 64+word v 3=_
      rw [a.scoreField,a.regs.offset]; rfl
    · exact (show Fread.size (readCtx .score v w m)=4 from issued.size) ▸ rfl
  · exact .length (a.lengthTarget issued g)

/-- The full return of either fixed-size record field preserves prior records
    and the two table addresses as it advances the logical offset by four. -/
theorem FieldState.afterRead {e pages H caller keep t fp i pos left v m f w o log x}
    (a : FieldState e pages H caller keep t fp i pos left v m)
    (which : f=.score ∨ f=.length) (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (issued : ReadArgs f v w m) (g : EnteredItem e pages H caller (readCtx f v w m) keep pos left)
    (post : Fread.regularSpec.post (readCtx f v w m) o log) (yes : word o.values 0=1)
    (test : RegistersKeptBut [19] o.values x) :
    ∃ next, FieldState e pages H caller keep t fp i (pos+4) next x o.store := by
  let d := readCtx f v w m
  have stored : f.store v m=m := by rcases which with rfl|rfl <;> rfl
  have kind : f≠.header := by rcases which with rfl|rfl <;> intro eq <;> cases eq
  have four : Fread.size d=4 := issued.size.trans (by rcases which with rfl|rfl <;> rfl)
  have num : (Fread.size d).toNat=4 := four ▸ rfl
  have fpEq : Fread.fp d=fp := issued.file.trans (by rcases which with rfl|rfl <;> exact a.regs.file)
  have fr : KeptBytes m d.mem [(slot v,8)] := stored ▸ (show KeptBytes (f.store v m) d.mem [(slot v,8)] from KeptBytes.store _ _ f.pc)
  have payload := mainAllocationsStack layout a.heap.inv a.heap.window fr a.regs.guardIn
  obtain ⟨heap,⟨next,file⟩,frame⟩ := g.afterFull post yes
  have newRegs := a.regs.afterRead kind issued post test
  have priorRecords : (i=0 ∧ t.vocab=0) ∨ Records t H o.store i := by
    rcases a.records with absent|old
    · exact .inl absent
    · have atCall := old.acrossHeap g.heap.inv (fun _ h => h) payload
      exact .inr (atCall.acrossWrites g.heap.inv frame (g.prefixApart atCall a.inside (a.target which issued g)))
  have safe {k : Nat} (min : 8≤k) (depth : k≤600) :
      NumDisjoint (caller.rsp-BitVec.ofNat 64 k,8) (Fread.dst d,(Fread.size d).toNat) := by
    have win := a.heap.window
    have lo := win.low
    have at_ := win.at_ (k:=k) (by omega)
    rcases which with rfl|rfl
    · have cell : Fread.dst (readCtx .score v w m)=t.score i := by
        change word w 7=_; rw [issued.dst]; change memLoad m (word v 5+8) 64+word v 3=_
        rw [a.scoreField,a.regs.offset]; rfl
      have base := (FileHeap.allocationAccess a.heap.inv a.scores).1
      have inside := a.inside
      have addr : (t.score i).toNat=t.scores.toNat+4*i := toNat_add_ofNat base.1 (by omega : 4*i<128000)
      apply NumDisjoint.within (HeapHere.within win (x:=(caller.rsp-BitVec.ofNat 64 k,8)) ⟨k,by omega,by omega,rfl⟩) _
        (alloc_foreign a.heap.inv a.scores layout.stackForeign).symm
      change t.scores.toNat≤(Fread.dst d).toNat ∧ (Fread.dst d).toNat+(Fread.size d).toNat≤t.scores.toNat+128000
      rw [num,cell,addr]; omega
    · have dst : Fread.dst (readCtx .length v w m)=caller.rsp-1036 := issued.dst.trans a.regs.lengthAddr
      right; change (Fread.dst d).toNat+(Fread.size d).toNat≤(caller.rsp-BitVec.ofNat 64 k).toNat
      have dstN : (Fread.dst d).toNat=caller.rsp.toNat-1036 := dst ▸ win.at_ (k:=1036) (by decide)
      rw [num,dstN,at_]; omega
  have kept {k : Nat} (min : 8≤k) (depth : k≤600) :
      memLoad o.store (caller.rsp-BitVec.ofNat 64 k) 64=memLoad m (caller.rsp-BitVec.ofNat 64 k) 64 := by
    have eq := a.regs.guardLoad (m:=m) (c:=d) (f:=f) (w:=w) (bits:=64) (by rw [stored]; exact a.heap.window) rfl (by omega : k≤1048) (by change 8≤k+56; omega)
    rw [stored] at eq
    exact (g.stackLoad (bits:=64) frame (by omega) (by change 8≤k+56; omega) (safe min depth)).trans eq
  refine ⟨next,a.inside,newRegs,heap,fpEq ▸ num ▸ file,?_,?_,a.scores,priorRecords,a.account⟩
  · rw [newRegs.object]; exact (kept (k:=600) (by decide) (by decide)).trans (a.regs.object ▸ a.vocabField)
  · have addr : caller.rsp-600+8=caller.rsp-592 := by bv_omega
    rw [newRegs.object,addr]; exact (kept (k:=592) (by decide) (by decide)).trans (addr ▸ a.regs.object ▸ a.scoreField)

end ProvableZdr.Llama2c.BuildTokenizer.Build
