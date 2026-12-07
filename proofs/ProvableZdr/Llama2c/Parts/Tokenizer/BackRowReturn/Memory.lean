import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopExtra
import ProvableZdr.Llama2c.Main.Cleanup.ReleaseStdio
import ProvableZdr.Llama2c.Main.Cleanup.DestructorFrame
import ProvableZdr.Llama2c.Main.Cleanup.ReturnCut
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words

namespace ProvableZdr.Llama2c.Parts.Tokenizer.BackRowReturn

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Musl.Stdio

open Llama2c.Main.Cleanup

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

/-- The image and the saved main frame are separated from the call stack.
    The list head is the one static stdio word deliberately updated by fclose. -/
structure ReturnMemory (l : Launch) (base : Ptr) (m next : KernelData) : Prop where
  access : ReleasePermissions (heapEnv l) m next
  byte : ∀ {r : Range}, FileHeap.Foreign (heapEnv l) r.1 r.2 →
    r.1.toNat + r.2 ≤ Memory.userLimit →
    (r.1.toNat + r.2 ≤ 0x419000 ∨ base.toNat ≤ r.1.toNat) →
    NumDisjoint r (ListAdd.head,8) → NumDisjoint r (ctxAddr,ctxSize) →
    NumDisjoint r (0x4180ac,4) → ∀ i < r.2,
    memByte next (r.1 + BitVec.ofNat 64 i) = memByte m (r.1 + BitVec.ofNat 64 i)

local instance (r v : Range) : Decidable (NumDisjoint r v) := by unfold NumDisjoint; infer_instance

private abbrev staticCell (r : Range) : Prop :=
  0x416fa0 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x416fa0+0x1220 ∧
  NumDisjoint r (ListAdd.head,8) ∧ NumDisjoint r (ctxAddr,ctxSize) ∧ NumDisjoint r (0x4180ac,4)

private theorem dataForeign {l : Launch} {a : Ptr} {n : Nat}
    (lo : 0x416fa0 ≤ a.toNat) (hi : a.toNat + n ≤ 0x416fa0+0x1220) :
    FileHeap.Foreign (heapEnv l) a n :=
  ⟨(0x416fa0,0x1220),List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),lo,hi⟩

private theorem ReturnMemory.data {l base m k} (mem : ReturnMemory l base m k)
    {a bits} (cell : staticCell (a,bits/8)) : memLoad k a bits = memLoad m a bits := by
  obtain ⟨lo,hi,head,ctx,errno⟩ := cell
  apply memLoad_congr
  exact mem.byte (r := (a,bits/8)) (dataForeign lo hi) (Nat.le_trans hi (by decide))
    (.inl (Nat.le_trans hi (by decide))) head ctx errno

private theorem ReturnMemory.read {l base m k} (mem : ReturnMemory l base m k)
    {a n} (cell : staticCell (a,n)) (rd : Readable m a n) : Readable k a n :=
  mem.access.readable (dataForeign cell.1 cell.2.1) rd

theorem shutdownAfter {l base m k} (mem : ReturnMemory l base m k)
    (old : ExitReads m) (tid : memLoad m 0x4180a8 32 = BitVec.ofNat 32 l.tid.val) :
    ExitReads k ∧ memLoad k 0x4180a8 32 = BitVec.ofNat 32 l.tid.val := by
  refine ⟨⟨⟨mem.read (by decide) old.fini.1,(mem.data (by decide)).trans old.fini.2⟩,
    ⟨mem.read (by decide) old.weak.1,(mem.data (by decide)).trans old.weak.2⟩,
    ⟨mem.read (by decide) old.lock.1,(mem.data (by decide)).trans old.lock.2⟩,
    mem.read (by decide) old.tid,mem.read (by decide) old.flag⟩,(mem.data (by decide)).trans tid⟩

private abbrev streams : List (Ptr × Musl.Stdio.FileKind) := [(stdin,.stdin),(stdout,.stdout),(stderr,.stderr)]

theorem rowStdio {l base H J s z fp} (mem : ReturnMemory l base s.external z.external)
    (old : FileStateAt l J s fp (Llama2c.BuildTokenizer.Build.filePos 32000))
    (img : StdioImageFacts l s) (inj : AllInjective z.external) (pipe : PipeFrame l z)
    (pr : Pristine l z) (zero : memLoad z.external ListAdd.head 64 = 0) :
    Concrete.StdioInv l z H := by
  have rep {p k} (member : (p,k) ∈ streams) (obj : FileRep s.external p k) : FileRep z.external p k := by
    have bound : ∀ q ∈ streams, staticCell (q.1,fileBytes) ∧
        0x416fa0 ≤ (q.2.buffer q.1).toNat ∧ (q.2.buffer q.1).toNat + q.2.capacity ≤ 0x416fa0+0x1220 := by decide +kernel
    obtain ⟨cell,lo,hi⟩ := bound _ member
    have kept : BytesKept s.external z.external [(p,fileBytes)] := by
      rintro r hr
      obtain rfl := List.mem_singleton.mp hr
      exact mem.byte (dataForeign cell.1 cell.2.1) (Nat.le_trans cell.2.1 (by decide))
        (.inl (Nat.le_trans cell.2.1 (by decide))) cell.2.2.1 cell.2.2.2.1 cell.2.2.2.2
    exact obj.words (mem.read cell obj.readable)
      (mem.access.writable (dataForeign cell.1 cell.2.1) obj.writable)
      (mem.access.readable (dataForeign lo hi) obj.bufRead)
      (mem.access.writable (dataForeign lo hi) obj.bufWrite)
      (fun off bits member => FileHeap.fieldKept kept List.mem_cons_self (repWordsFit _ member).2)
  have pair {a bits} {v : BitVec bits} (cell : staticCell (a,bits/8))
      (h : Readable s.external a (bits/8) ∧ memLoad s.external a bits = v) :
      Readable z.external a (bits/8) ∧ memLoad z.external a bits = v :=
    ⟨mem.read cell h.1,(mem.data cell).trans h.2⟩
  have ro : FileHeap.Foreign (heapEnv l) 0x413000 0x2de8 :=
    ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),by decide,by decide⟩
  have rod : RodataAtLaunch z.external := by
    refine ⟨fun a n lo hi => mem.access.readable ⟨(0x413000,0x2de8),List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self),lo,hi⟩ (img.1.access _ _ lo hi),?_,inj⟩
    intro a lo hi
    have keep := mem.byte (r := (0x413000,0x2de8)) ro (by decide) (.inl (by decide))
      (by decide) (by decide) (by decide) (a.toNat-0x413000) (by change _ < 0x2de8; omega)
    have addr : (0x413000 : Ptr) + BitVec.ofNat 64 (a.toNat-0x413000) = a := by bv_omega
    change memByte z.external (0x413000 + _) = memByte s.external (0x413000 + _) at keep
    rw [addr] at keep
    exact keep.trans (img.1.byte _ lo hi)
  have st := old.stdio
  have headForeign : FileHeap.Foreign (heapEnv l) ListAdd.head 8 := dataForeign (by decide) (by decide)
  refine ⟨rep (by decide) st.staticIn,rep (by decide) st.staticOut,rep (by decide) st.staticErr,?_,
    pair (bits:=8) (by decide) st.noThreads,pair (bits:=8) (by decide) st.needLocks,
    pair (bits:=32) (by decide) st.listLock,
    ⟨mem.access.readable headForeign st.listHead.1,mem.access.writable headForeign st.listHead.2⟩,
    ⟨[],zero,by simp,by simp,by decide,by simp,by simp,by simp⟩,
    ⟨0,Nat.zero_le _,by simpa using pr.source⟩,?_,pipe,?_,zero,rod,
    (mem.data (by decide)).trans img.2.1⟩
  · intro r hr
    apply pair (bits:=64) _ (st.references r hr)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro eof
    have eq := mem.data (a:=stdin+0) (bits:=32) (by decide)
    change memLoad _ _ _ &&& _ ≠ 0 at eof
    change memLoad z.external (stdin + 0) 32 &&& 16 ≠ 0 at eof
    rw [eq] at eof
    exact ⟨pr.source.trans (old.pristine.source.symm.trans (img.2.2 eof)), pr.empty⟩
  · change (Spec.Llama2c.pipeBytes z l.ports.sink).length + stdoutPending z + stderrPending z ≤ _
    rw [pr.output]; exact Nat.zero_le _

theorem savedAtReturn {l entry ds finish H₀ J K} (old : Saved l .tokenizer entry)
    (fr : TokFrame l entry H₀ ds J (atPrefix l ds) 72) (extends_ : entry <+: finish)
    (mem : ReturnMemory l (reg (atPrefix l entry) .rsp + 8) (atPrefix l ds).external (atPrefix l finish).external)
    (popped : reg (atPrefix l finish) .rsp = reg (atPrefix l entry) .rsp + 8)
    (tok : Tokenized l K (atPrefix l finish) (reg (atPrefix l finish) .rsp)) :
    Saved l .tokenizerBack finish := by
  let base := reg (atPrefix l entry) .rsp + 8
  let top := base + 968
  let win := fr.heap.window
  have low : 32712 ≤ top.toNat := win.low
  have high : top.toNat+56 ≤ Memory.userLimit := win.high
  have baseAddr : base = top - 968 := by dsimp [top]; bv_omega
  have baseN : base.toNat = top.toNat - 968 := baseAddr ▸ win.at_ (k:=968) (by decide)
  have floor : 0x419000 ≤ top.toNat-32712 := fr.layout.stackBase
  have words {off : Nat} {v : Ptr} (lo : 912 ≤ off) (hi : off+8 ≤ 976)
      (oldW : Composition.Word (atPrefix l entry) (base+BitVec.ofNat 64 off) 8 v.toNat) :
      Composition.Word (atPrefix l finish) (base+BitVec.ofNat 64 off) 8 v.toNat := by
    let r : Range := (base+BitVec.ofNat 64 off,8)
    have pos : r.1.toNat = base.toNat+off :=
      toNat_add_ofNat (n:=976) (by omega) (by omega)
    have foreign : FileHeap.Foreign (heapEnv l) r.1 r.2 := by
      obtain ⟨area,member,bottom,bound⟩ := fr.layout.stackForeign
      change area.1.toNat ≤ (top - 32712).toNat at bottom
      change (top - 32712).toNat + (32712+56) ≤ area.1.toNat + area.2 at bound
      have startN : (top - 32712).toNat = top.toNat-32712 := win.base
      refine ⟨area,member,by omega,?_⟩
      change r.1.toNat+8 ≤ _; omega
    have after := mem.byte (r:=r) foreign (by change r.1.toNat+8≤_; omega) (.inr (by change base.toNat ≤ r.1.toNat; omega))
      (Or.inr (by change 0x4177c0+8≤r.1.toNat; omega))
      (Or.inr (by change 0x417400+0x3a0≤r.1.toNat; omega))
      (Or.inr (by change 0x4180ac+4≤r.1.toNat; omega))
    have full : Readable (atPrefix l finish).external base 976 := by
      have rd := tok.heap.keepMapped _ (show (reg (atPrefix l finish) .rsp,976) ∈ samplerKeep _ _ from List.mem_cons_self ..)
      change Readable _ (reg (atPrefix l finish) .rsp) 976 at rd
      rw [popped] at rd
      exact rd
    apply Llama2c.Main.BuildTokenizerSampler.wordOfLoad (full.sub (by change base.toNat ≤ r.1.toNat; omega)
      (by change r.1.toNat+8≤_; omega)) (by decide) (oldW.bound (by decide))
    apply Eq.trans _ (Epilogue.loadSaved oldW)
    apply memLoad_congr
    intro i i8
    have first := fr.kept (base+912,64) (by simp [frameKeep,base]) (off-912+i) (by change _ < 64; omega)
    have addr : base+912+BitVec.ofNat 64 (off-912+i) = r.1+BitVec.ofNat 64 i := by dsimp [r]; bv_omega
    change memByte _ (base+912+_) = memByte _ (base+912+_) at first
    rw [addr] at first
    exact (after i i8).trans first
  obtain ⟨entered,tail,split,main,_,sp,ret,saves⟩ := old
  change base = reg (atPrefix l entered) .rsp - 968 at sp
  obtain ⟨turns,history⟩ := extends_
  refine ⟨entered,tail++turns,history.symm.trans ((congrArg (·++turns) split).trans (List.append_assoc ..)),
    main,trivial,?_,?_,?_⟩
  · change reg (atPrefix l finish) .rsp+0=_
    simpa using popped.trans sp
  · rw [←sp] at ret ⊢
    exact words (off:=968) (v:=0x405ef3) (by decide) (by decide) ret
  · intro a member
    have initial := saves a member
    rw [←sp] at initial ⊢
    apply words _ _ initial <;> simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at member <;>
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end ProvableZdr.Llama2c.Parts.Tokenizer.BackRowReturn
