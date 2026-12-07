import ProvableZdr.Mallocng.Public.DedicatedMapView
import ProvableZdr.Llama2c.Img.Evals198

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word savedControls)
open AllocSlot (unmapSeq unmapSeq_add CounterState sequenceAddr)

private theorem mallocLocal {dst : Nat} {body : Placement → Body KernelData}
    (found : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks dst = some (body place___libc_malloc_impl))
    (pc : Nat) (w : Regs) (m : KernelData) (s : Frames) :
    Thread.transfer image "__libc_malloc_impl" pc s (.jump ⟨.local dst,w,m⟩) = .next (blk dst body w m s) := by
  simp only [Thread.transfer_jump_local,Thread.enter_of_func func_malloc,found,Option.map_some,Thread.Outcome.ofOption_some]

def seqValues (v : Regs) : List Value := [v[3],v[4],v[5],v[12],v[14],v[22],v[39],v[53]]
abbrev seqKept (v w : Regs) := seqValues w = seqValues v

private theorem seq28 : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks 28 = some (Fn.__libc_malloc_impl.b28 place___libc_malloc_impl) := rfl
private theorem seq34 : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks 34 = some (Fn.__libc_malloc_impl.b34 place___libc_malloc_impl) := rfl
private theorem seq35 : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks 35 = some (Fn.__libc_malloc_impl.b35 place___libc_malloc_impl) := rfl
private theorem seq36 : (Fn.__libc_malloc_impl.ir place___libc_malloc_impl).blocks 36 = some (Fn.__libc_malloc_impl.b36 place___libc_malloc_impl) := rfl

private theorem seqStart (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 33 Fn.__libc_malloc_impl.b33 v m s).blockStep image = .next (blk 35 Fn.__libc_malloc_impl.b35 w m s) ∧
      word w 0 = unmapSeq 0 ∧ word w 2 = unmapSeq 32 ∧ seqKept v w := by
  have pc : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 141 + 7 + (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 17).signExtend 64 =
      unmapSeq 0 := by decide +kernel
  rw [Thread.blockStep_enter func_malloc, Fn.__libc_malloc_impl.b33_eval, pc]
  exact ⟨_, mallocLocal seq35 _ _ _ _, BitVec.setWidth_eq _, (BitVec.setWidth_eq _).trans (unmapSeq_add 0 32), rfl⟩

private theorem seqTest (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 35 Fn.__libc_malloc_impl.b35 v m s).blockStep image = .next
      (if word v 0 = word v 2 then blk 36 Fn.__libc_malloc_impl.b36 w m s else blk 34 Fn.__libc_malloc_impl.b34 w m s) ∧
      word w 0 = word v 0 ∧ word w 2 = word v 2 ∧ seqKept v w := by
  have out := Fn.__libc_malloc_impl.b35_eval image.code m place___libc_malloc_impl v
  simp only [cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne] at out
  by_cases eq : word v 0 = word v 2
  · simp only [ite_eq_left eq]
    unfold word at eq
    simp only [eq, ne_self_iff_false, ite_false] at out
    rw [Thread.blockStep_enter func_malloc, out]
    exact ⟨_, mallocLocal seq36 _ _ _ _, rfl, rfl, rfl⟩
  · simp only [ite_eq_right eq]
    unfold word at eq
    rw [ite_eq_left (Ne.symm eq)] at out
    rw [Thread.blockStep_enter func_malloc, out]
    exact ⟨_, mallocLocal seq34 _ _ _ _, rfl, rfl, rfl⟩

private theorem seqPair {E H entry m} (v : Regs) (s : List (Frame KernelData)) (i : Nat)
    (state : CounterState E H entry m) (code : E.code = image.code) (small : i+2 ≤ 32)
    (current : word v 0 = unmapSeq i) :
    ∃ w z, (blk 34 Fn.__libc_malloc_impl.b34 v m s).blockStep image = .next (blk 35 Fn.__libc_malloc_impl.b35 w z s) ∧
      word w 0 = unmapSeq (i+2) ∧ word w 2 = word v 2 ∧ seqKept v w ∧ CounterState E H entry z := by
  let m' := memStore m (unmapSeq i) (0 : BitVec 8)
  have one : CounterState E H entry m' := state.put (k:=0x350+i) (by omega) (by omega) (0 : BitVec 8)
  have wr := (state.byte code (0x350+i) (by unfold ctxSize; omega)).2
  have wr' := (one.byte code (0x350+(i+1)) (by unfold ctxSize; omega)).2
  change Writable image.code m (unmapSeq i) 1 at wr
  change Writable image.code m' (unmapSeq (i+1)) 1 at wr'
  have after := one.put (k:=0x350+(i+1)) (by omega) (by omega) (0 : BitVec 8)
  have out := Fn.__libc_malloc_impl.b34_eval image.code m place___libc_malloc_impl v
  unfold word at current
  dsimp only at out
  rw [current, show unmapSeq i + 1 = unmapSeq (i+1) from unmapSeq_add i 1, ite_eq_left wr, ite_eq_left wr'] at out
  rw [Thread.blockStep_enter func_malloc, out]
  exact ⟨_, _, mallocLocal seq35 _ _ _ _, (BitVec.setWidth_eq _).trans (unmapSeq_add i 2), rfl, rfl, after⟩

private theorem seqFinish (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 36 Fn.__libc_malloc_impl.b36 v m s).blockStep image = .next (blk 28 Fn.__libc_malloc_impl.b28 w m s) ∧
      word w 2 = 1 ∧ seqKept v w := by
  rw [Thread.blockStep_enter func_malloc, Fn.__libc_malloc_impl.b36_eval]
  exact ⟨_, mallocLocal seq28 _ _ _ _, rfl, rfl⟩

private theorem seqLoop {E H entry} (code : E.code = image.code) (s : List (Frame KernelData))
    (n : Nat) (fit : n ≤ 16) (v : Regs) (m : KernelData) (state : CounterState E H entry m)
    (current : word v 0 = unmapSeq (32-2*n)) (stop : word v 2 = unmapSeq 32) :
    ∃ w z, StepsLe image (6*n+4) (blk 35 Fn.__libc_malloc_impl.b35 v m s) (blk 28 Fn.__libc_malloc_impl.b28 w z s) ∧
      word w 2 = 1 ∧ seqKept v w ∧ CounterState E H entry z := by
  induction n generalizing v m with
  | zero =>
    obtain ⟨u, test, _, _, ku⟩ := seqTest v m s
    rw [ite_eq_left (current.trans stop.symm)] at test
    obtain ⟨w, next, one, kw⟩ := seqFinish u m s
    exact ⟨w, m, (StepsLe.blockAt (n:=2) func_malloc test (by decide)).trans
      (StepsLe.blockAt (n:=2) func_malloc next (by decide)), one, kw.trans ku, state⟩
  | succ n ih =>
    let i := 32-2*(n+1)
    have within : i+2 ≤ 32 := by dsimp [i]; omega
    have ne : unmapSeq i ≠ unmapSeq 32 := (show ∀ k, k<32 → unmapSeq k ≠ unmapSeq 32 by decide +kernel) i (by omega)
    obtain ⟨u, test, ptr, end_, ku⟩ := seqTest v m s
    rw [ite_eq_right (by rw [current, stop]; exact ne)] at test
    obtain ⟨x, z, next, advance, last, kx, after⟩ := seqPair u s i state code within (ptr.trans current)
    obtain ⟨w, z', rest, one, kw, final⟩ := ih (by omega) x z after
      (by rw [advance]; congr 1; dsimp [i]; omega) (last.trans (end_.trans stop))
    exact ⟨w, z', (((StepsLe.blockAt (n:=2) func_malloc test (by decide)).trans
      (StepsLe.blockAt (n:=4) func_malloc next (by decide))).trans rest).mono (by omega), one, kw.trans (kx.trans ku), final⟩

/-- The sequence rollover resets the 32 unmap-history bytes in sixteen
loop iterations and sets the next sequence byte to one. -/
theorem dedicated_rollover {E H entry m} (v : Regs) (s : List (Frame KernelData))
    (state : CounterState E H entry m) (code : E.code = image.code) :
    ∃ w z, StepsLe image 103 (blk 33 Fn.__libc_malloc_impl.b33 v m s) (blk 28 Fn.__libc_malloc_impl.b28 w z s) ∧
      word w 2 = 1 ∧ seqKept v w ∧ CounterState E H entry z := by
  obtain ⟨u, open_, at0, last, ku⟩ := seqStart v m s
  obtain ⟨w, z, rest, one, kw, final⟩ := seqLoop code s 16 (by decide) u m state at0 last
  exact ⟨w, z, (StepsLe.blockAt (n:=3) func_malloc open_ (by decide)).trans rest, one, kw.trans ku, final⟩

def mapPreserved (v : Regs) := (word v 4,word v 5,word v 12,v[22],savedControls v)

theorem b25_result (v : Regs) (m : KernelData) (s : Frames) :
    ∃ w, (blk 25 Fn.__libc_malloc_impl.b25 v m s).blockStep image = .next
      (if word v 0 = -1 then blk 23 Fn.__libc_malloc_impl.b23 w m s else blk 26 Fn.__libc_malloc_impl.b26 w m s) ∧
      word w 3 = word v 0 ∧ mapPreserved w = mapPreserved v := by
  have out := Fn.__libc_malloc_impl.b25_eval image.code m place___libc_malloc_impl v
  simp only [cmpSpec_ZF,beq_iff_eq] at out
  by_cases fail : word v 0 = -1
  · simp only [ite_eq_left fail]
    change Value.get 64 v[0] = 18446744073709551615 at fail
    rw [ite_eq_left fail] at out
    rw [Thread.blockStep_enter func_malloc,out]
    exact ⟨_,mallocLocal rfl _ _ _ _,rfl,rfl⟩
  · simp only [ite_eq_right fail]
    change Value.get 64 v[0] ≠ 18446744073709551615 at fail
    rw [ite_eq_right fail] at out
    rw [Thread.blockStep_enter func_malloc,out]
    exact ⟨_,mallocLocal rfl _ _ _ _,rfl,rfl⟩

private theorem b26_single {E H} (v : Regs) (m : KernelData) (s : Frames) (mem : HeapMem E m H) :
    ∃ w, (blk 26 Fn.__libc_malloc_impl.b26 v m s).blockStep image = .next
      (blk 27 Fn.__libc_malloc_impl.b27 w m s) ∧ word w 14 = mallocLockAddr ∧
      word w 3=word v 3 ∧ mapPreserved w=mapPreserved v := by
  have need : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 111+7+
    (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 9).signExtend 64=needLocksAddr := by decide +kernel
  have lock : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 112+7+
    (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 10).signExtend 64=mallocLockAddr := by decide +kernel
  have ready : Readable m needLocksAddr 1 ∧ memLoad m needLocksAddr 8=0 :=
    mem.fields (⟨needLocksAddr,1,0⟩ : Field) (Ntf.static_mem_fields (List.mem_append_right _ (by simp [globalFields])))
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b26_eval]
  simp only [need,lock,ready.1,ready.2,Refine.testFlags_ZF,BitVec.and_self,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  exact ⟨_,mallocLocal rfl _ _ _ _,rfl,rfl,rfl⟩

private theorem b27_next {E H m} (v : Regs) (s : Frames) (mem : HeapMem E m H) :
    ∃ w, ((blk 27 Fn.__libc_malloc_impl.b27 v m s).blockStep image = .next (blk 33 Fn.__libc_malloc_impl.b33 w m s) ∨
      (blk 27 Fn.__libc_malloc_impl.b27 v m s).blockStep image = .next (blk 28 Fn.__libc_malloc_impl.b28 w m s)) ∧
      seqKept v w := by
  have addr : place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 115+7+
    (place___libc_malloc_impl.rel32 Fn.__libc_malloc_impl.code 11).signExtend 64=sequenceAddr := by decide +kernel
  have read : Readable m sequenceAddr 1 := mem.ctxRW.1.sub (by decide) (by decide)
  have out := Fn.__libc_malloc_impl.b27_eval image.code m place___libc_malloc_impl v
  simp only [addr,read,↓reduceIte] at out
  split at out
  · rw [Thread.blockStep_enter func_malloc,out]
    exact ⟨_,.inl (mallocLocal rfl _ _ _ _),rfl⟩
  · rw [Thread.blockStep_enter func_malloc,out]
    exact ⟨_,.inr (mallocLocal rfl _ _ _ _),rfl⟩

private theorem seq_projection {v w : Regs} (h : seqKept v w) :
    word w 3=word v 3 ∧ word w 14=word v 14 ∧ mapPreserved w=mapPreserved v := by
  simp only [seqKept,seqValues,List.cons.injEq,and_true] at h
  obtain ⟨bx,sp,bp,len,lock,df,mx,fs⟩ := h
  simp only [mapPreserved,word,savedControls,bx,sp,bp,len,lock,df,mx,fs,and_self]

/-- Register and memory facts shared by the straight and rollover arrivals
at block 28. The history reset only touches unpinned context bytes. -/
theorem dedicated_sequence_run {E H} (v : Regs) (m : KernelData) (s : Frames)
    (success : word v 0 ≠ -1) (inv : HeapInv E m H) (inj : ProvableZdr.Llama2c.AllInjective m)
    (code : E.code=image.code) :
    ∃ w z, StepsLe image 128 (blk 25 Fn.__libc_malloc_impl.b25 v m s) (blk 28 Fn.__libc_malloc_impl.b28 w z s) ∧
      CounterState E H m z ∧ word w 3=word v 0 ∧ word w 14=mallocLockAddr ∧ mapPreserved w=mapPreserved v := by
  obtain ⟨b,first,base,kb⟩ := b25_result v m s
  rw [ite_eq_right success] at first
  obtain ⟨a,next,lock,groupB,ka⟩ := b26_single b m s inv.2.1
  obtain ⟨u,br,ku⟩ := b27_next a s inv.2.1
  have path := (StepsLe.blockAt (n:=4) func_malloc first (by decide)).trans
    (StepsLe.blockAt (n:=4) func_malloc next (by decide))
  rcases br with roll|straight
  · obtain ⟨w,z,loop,_,kw,state⟩ := dedicated_rollover u s (CounterState.start inv inj) code
    obtain ⟨bx,l,k⟩ := seq_projection (v:=a) (w:=w) (kw.trans ku)
    exact ⟨w,z,((path.trans (StepsLe.blockAt (n:=4) func_malloc roll (by decide))).trans loop).mono (by decide),
      state,bx.trans (groupB.trans base),l.trans lock,k.trans (ka.trans kb)⟩
  · obtain ⟨bx,l,k⟩ := seq_projection ku
    exact ⟨u,m,(path.trans (StepsLe.blockAt (n:=4) func_malloc straight (by decide))).mono (by decide),
      CounterState.start inv inj,bx.trans (groupB.trans base),l.trans lock,k.trans (ka.trans kb)⟩

theorem dedicated_sequence : PureEdge Mapped25 Meta28 128 := by
  rintro c s rs t hp ⟨v,m,rfl,atMap,success⟩
  cases atMap with
  | @mk before after t d args m o start call ctx pre post trace =>
    obtain ⟨a,regs,arg,dc,entry,mem⟩ := map_origin hp start call ctx
    have dregs : d.args=args := congrArg ProvableZdr.Llama2c.Call.args dc
    have dmem : d.mem=m := by simpa [mem] using congrArg ProvableZdr.Llama2c.Call.mem dc
    obtain ⟨extra,effect⟩ := dedicated_map_effect hp regs (dmem.trans mem) (dregs ▸ entry)
      (dregs ▸ dmem ▸ pre) post.1.1
    have atMap := ReturnedTo.mk (body:=Fn.__libc_malloc_impl.b25) start call ctx pre post trace
    obtain ⟨w,z,path,_⟩ := dedicated_sequence_run o.values o.store s success effect.inv effect.inj hp.code
    exact ⟨_,path,.mk atMap path⟩

end ProvableZdr.Mallocng.Malloc.Public
