import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Interior
import ProvableZdr.Llama2c.Img.Fn.build_tokenizer
import ProvableZdr.Llama2c.BuildTokenizer.Machine.Slot
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainStack
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.BuildTokenizer.BuildAllocate

/-! The straight-line front of `build_tokenizer`: the prologue and vocabulary
table request (block 0) and the vocabulary store and score request (block 1)
touch only anonymous stack and heap bytes, never file pages. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Main.BuildTokenizerSampler Composition Composition.Concrete
open Img.Fn.build_tokenizer

set_option maxRecDepth 8000

theorem frontBodies : BodyKeeps (b0 Img.place_build_tokenizer) ∧ BodyKeeps (b1 Img.place_build_tokenizer) := by
  simp only [b0,b1,BodyKeeps,and_true]
  repeat' constructor
  all_goals intro args m val k ev start h
  all_goals first
    | (change some (_,m)=some (val,k) at ev; cases ev; exact h)
    | (rw [exec_rip_kernel (by intro t; first | rfl | (simp only [movR64R64Effect_components,movsxdR64R32Effect_components,
        subR64Imm8Effect_components,leaR64Effect_components,shlR64Effect_components]; rfl))] at ev; cases ev; exact h)
    | (rw [exec_push_kernel] at ev; split at ev <;> cases ev; exact h.store (by assumption))
    | skip
  all_goals
    simp only [cfg_eval,pushR64Effect,movM32R32Effect] at ev
    first
      | (split at ev <;> cases ev; exact h.store (by assumption))
      | (erw [exec_store_kernel (by intro t; simp only [storeEffect_components]; rfl)] at ev
         simp only [applyWrites_storeEffect_external_on,Op.state_external_kernel] at ev
         split at ev <;> cases ev
         exact h.store (by assumption))

/-! ### Main's frame at the physical entry

The cut is at the callee. Main's registers just before its CALL are the
entry registers with RSP above the pushed return word, and main's caller
frame (the original 32 KiB window) sits at `RSP+8+968`. -/

/-- Main's registers at its CALL to build_tokenizer. -/
noncomputable def siteRegs (s : KernelState) : Regs :=
  (argsOf (Machine.ThreadContext.capture s)).set 4 ⟨64,Composition.reg s .rsp+8⟩

/-- The callee's entry call: its registers and store are the physical ones. -/
noncomputable def entryCall (s : KernelState) : Call :=
  ⟨argsOf (Machine.ThreadContext.capture s),s.external⟩

/-- Main's own caller frame: RSP at main's original return word. -/
noncomputable def mainCaller (s : KernelState) : Call :=
  ⟨(argsOf (Machine.ThreadContext.capture s)).set 4 ⟨64,Composition.reg s .rsp+8+968⟩,s.external⟩

private theorem word_set_same (v : Regs) (x : BitVec 64) : word (v.set 4 ⟨64,x⟩) 4=x := by
  unfold word; rw [Vector.getElem_set_self]; rfl

private theorem word_set_other (v : Regs) (x : BitVec 64) {i} (hi : i<Reg.count) (ne : i≠4) :
    (v.set 4 ⟨64,x⟩)[i]=v[i] := by
  simp [Vector.getElem_set,Ne.symm ne]

theorem entryCall_rsp (s : KernelState) : (entryCall s).rsp=Composition.reg s .rsp := by
  simp only [entryCall,Call.rsp,word,argsOf_get]; rfl

theorem mainCaller_rsp (s : KernelState) : (mainCaller s).rsp=Composition.reg s .rsp+8+968 :=
  word_set_same _ _

theorem siteRegs_sp (s : KernelState) : word (siteRegs s) 4=Composition.reg s .rsp+8 :=
  word_set_same _ _

private theorem staticTop : ∀ r ∈ Musl.Stdio.FileHeap.staticRanges, r.1.toNat+r.2≤0x419000 := by decide +kernel

/-- Main's tokenizer-call frame, restated at the callee's physical entry. -/
theorem slotMainHeap {l H s} (slot : TokenizerSlot l H s) :
    Build.MainHeap (mainCaller s) (siteRegs s) s.external (heapEnv l) H 0x418078
      (ProvableZdr.Llama2c.Main.BuildTokenizerSampler.samplerKeep s.external (Composition.reg s .rsp+8)) 32712 56 := by
  have R : (mainCaller s).rsp=Composition.reg s .rsp+8+968 := mainCaller_rsp s
  have w := slot.heap.window
  have low := w.low
  have floor := slot.layout.stackBase
  have at_ (k : Nat) (hk : k≤32712) : (Composition.reg s .rsp+8+968-BitVec.ofNat 64 k).toNat=(Composition.reg s .rsp+8+968).toNat-k := w.at_ hk
  refine ⟨R ▸ slot.heap,?_,by decide,by decide,R ▸ slot.abi,?_,?_,rfl,R ▸ slot.layout.errnoOut,?_⟩
  · rw [siteRegs_sp]; unfold Llama2c.Main.Argv.sp; rw [R]; bv_omega
  · change (siteRegs s)[53].get 64=_
    rw [siteRegs,word_set_other _ _ (by decide) (by decide)]; exact slot.fs
  · change ((argsOf (Machine.ThreadContext.capture s)).set 4 _)[22].get 1=0
    rw [word_set_other _ _ (by decide) (by decide)]; exact slot.df
  · intro x hx
    have scratch : ((mainCaller s).rsp-2080).toNat=(Composition.reg s .rsp+8+968).toNat-2080 := by rw [R]; exact at_ 2080 (by decide)
    unfold NumDisjoint Mallocng.stackScratch
    rw [scratch]
    simp only [ProvableZdr.Llama2c.Main.BuildTokenizerSampler.samplerKeep,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl|rfl|rfl|rfl)|(rfl|rfl))|stat
    · have b := at_ 968 (by decide)
      rw [show Composition.reg s .rsp+8+968-BitVec.ofNat 64 968=Composition.reg s .rsp+8 by bv_omega] at b
      dsimp only; omega
    · have high := slot.argvHigh; dsimp only; omega
    · dsimp only
      exact .inl (Nat.le_trans (by decide : (ProvableZdr.Llama2c.Main.Mode.Test.literal .generate).toNat+9≤0x419000) (by omega))
    · dsimp only
      exact .inl (Nat.le_trans (by decide : (ProvableZdr.Llama2c.Main.Mode.Test.literal .chat).toNat+5≤0x419000) (by omega))
    · have b : (Composition.reg s .rsp+8-1729).toNat=(Composition.reg s .rsp+8+968).toNat-2697 := by
        rw [show Composition.reg s .rsp+8-1729=Composition.reg s .rsp+8+968-BitVec.ofNat 64 2697 by bv_omega]; exact at_ 2697 (by decide)
      dsimp only; omega
    · have b : (Composition.reg s .rsp+8-1217).toNat=(Composition.reg s .rsp+8+968).toNat-2185 := by
        rw [show Composition.reg s .rsp+8-1217=Composition.reg s .rsp+8+968-BitVec.ofNat 64 2185 by bv_omega]; exact at_ 2185 (by decide)
      dsimp only; omega
    · have := staticTop x stat; omega

/-! ### The builder's arguments at the physical entry -/

private theorem capturedWord (s : KernelState) :
    let v := argsOf (Machine.ThreadContext.capture s)
    word v 2=Composition.reg s .rdx ∧ word v 3=Composition.reg s .rbx ∧ word v 5=Composition.reg s .rbp ∧
    word v 6=Composition.reg s .rsi ∧ word v 7=Composition.reg s .rdi ∧ word v 12=Composition.reg s .r12 ∧
    word v 13=Composition.reg s .r13 ∧ word v 14=Composition.reg s .r14 := by
  simp only [word,argsOf_get]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The cut's saved main frame fixes RDI and RSI at the entry. -/
theorem tokenizerArgsAt {l ds H} (cut : CutState l .tokenizer ds H) :
    let s := atPrefix l ds
    Composition.reg s .rdi=Composition.reg s .rsp+8+368 ∧
      Composition.reg s .rsi=memLoad s.external (Composition.reg s .rsp+8+16) 64 := by
  intro s
  have h := cut.saved
  simp only [Saved] at h
  obtain ⟨entered,tail,-,-,inner,sp,-⟩ := h
  simp only [innerFrame] at inner
  change Composition.reg s .rsp+BitVec.ofNat 64 8=_ at sp
  rw [←sp] at inner
  exact inner

/-- Main's CALL, seen from the physical entry state, in the builder's callee-side form. -/
theorem entryEntered {l ds H} (cut : CutState l .tokenizer ds H)
    (slot : TokenizerSlot l H (atPrefix l ds)) :
    let s := atPrefix l ds
    Build.Entered (siteRegs s) s.external (entryCall s) := by
  intro s
  obtain ⟨rdi,rsi⟩ := tokenizerArgsAt cut
  obtain ⟨dx,bx,bp,si,di,r12,r13,r14⟩ := capturedWord s
  have sp := siteRegs_sp s
  have keep (i : Nat) (hi : i<Reg.count) (ne : i≠4) : (siteRegs s)[i]=(argsOf (Machine.ThreadContext.capture s))[i] :=
    word_set_other _ _ hi ne
  have kw (i : Nat) (hi : i<Reg.count) (ne : i≠4) : word (siteRegs s) i hi=word (argsOf (Machine.ThreadContext.capture s)) i hi :=
    congrArg (Value.get 64) (keep i hi ne)
  -- the return word at the entry RSP
  have w := slot.heap.window
  have low := w.low
  have at976 : (Composition.reg s .rsp+8+968-BitVec.ofNat 64 976).toNat=(Composition.reg s .rsp+8+968).toNat-976 := w.at_ (by decide)
  have rspEq : Composition.reg s .rsp=Composition.reg s .rsp+8+968-BitVec.ofNat 64 976 := by bv_omega
  have read : Readable s.external (Composition.reg s .rsp) 8 := rspEq ▸ w.readAt (by decide : 976≤32712) (by decide)
  have top := slot.top
  have cap : (Composition.reg s .rsp).toNat+8≤AddressSpace.userAddressLimit := by
    rw [rspEq,at976]; change (Composition.reg s .rsp+8+968).toNat+56≤_ at top; omega
  have ret := loadOfWord read (by decide) cap slot.ret (by decide)
  refine ⟨⟨?_,?_,?_,KeptBytes.refl _ _,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · change word (argsOf _) 7=_; rw [di,rdi,sp]
  · change word (argsOf _) 6=_; rw [si,rsi,sp]
  · rw [entryCall_rsp,sp]; bv_omega
  · change memLoad s.external (word (siteRegs s) 4-8) 64=0x401220; rw [sp]
    rw [show Composition.reg s .rsp+8-8=Composition.reg s .rsp by bv_omega]; exact ret
  · change word (argsOf _) 3=_; rw [kw 3 (by decide) (by decide)]
  · change word (argsOf _) 5=_; rw [bp,sp]; exact slot.object
  · change word (argsOf _) 12=_; rw [kw 12 (by decide) (by decide)]
  · change word (argsOf _) 13=_; rw [kw 13 (by decide) (by decide)]
  · change word (argsOf _) 14=_; rw [kw 14 (by decide) (by decide)]
  · simp [savedControls,siteRegs,entryCall,Vector.getElem_set]
  · exact (keep 22 (by decide) (by decide)).symm
  · change (word (argsOf _) 2).setWidth 32=32000; rw [dx]; exact slot.vocab

/-! ### Block 0: prologue to the vocabulary-table malloc -/

/-- Main's frame below the builder: the return to 0x401220 in main's block. -/
noncomputable abbrev entryStack : List (Frame KernelData) := Llama2c.Main.LegPlans.Site.tokenizer.frames []

/-- The builder's entry thread at the physical cut. -/
noncomputable abbrev entryThread (s : KernelState) : Thread KernelData :=
  Build.block 0 b0 (entryCall s).args (entryCall s).mem entryStack

/-- The public malloc entered by block 0. -/
noncomputable abbrev tableTarget (s : KernelState) (w : Regs) : Thread KernelData :=
  ⟨"malloc",0,0,⟨w,Img.Fn.malloc.b0 Img.place_malloc,Build.firstMem (entryCall s)⟩,Build.frames 1 0x40420f entryStack⟩

/-- At each entry the builder's prologue reaches the vocabulary-table malloc in
exactly fifteen instructions, with the builder's malloc arguments. -/
theorem tableProgram {l ds H} (cut : CutState l .tokenizer ds H)
    (slot : TokenizerSlot l H (atPrefix l ds)) :
    let s := atPrefix l ds
    ∃ w, Build.TableArgs (entryCall s) w ∧
      Thread.enterFn Img.image "malloc" w (Build.firstMem (entryCall s)) (Build.frames 1 0x40420f entryStack)=
        some (tableTarget s w) ∧
      StepsN Img.image 15 (entryThread s) (tableTarget s w) := by
  intro s
  have room := Build.mainEntryRoom (slotMainHeap slot) (entryEntered cut slot)
  obtain ⟨w,call,args⟩ := Build.tableMalloc (entryCall s) entryStack room.1 room.2.1 room.2.2
  have fn : Img.image.func "malloc"=some (Img.Fn.malloc.ir Img.place_malloc) := rfl
  have entered : Thread.enterFn Img.image "malloc" w (Build.firstMem (entryCall s)) (Build.frames 1 0x40420f entryStack)=
      some (tableTarget s w) := by
    rw [Thread.enterFn_of_func fn,Thread.enter_of_func fn]; rfl
  rw [entered] at call
  have path := StepsN.of_blockStep (F:=Img.Fn.build_tokenizer.ir Img.place_build_tokenizer) Build.lookup call
  have len : max 1 (((Img.Fn.build_tokenizer.ir Img.place_build_tokenizer).counts 0).length-0)=15 := by decide +kernel
  exact ⟨w,args,entered,len ▸ path⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
