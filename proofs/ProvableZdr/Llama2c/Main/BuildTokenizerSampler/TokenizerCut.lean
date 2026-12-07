import ProvableZdr.Llama2c.BuildTokenizer.Machine.Slot
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenObjects

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

set_option maxRecDepth 14000

/-- Only the CALL's pushed return word changes memory on the tokenizer path. -/
theorem localsAfterPush {l H s z base} (before : MainLocals l H s base)
    (fr : KeptBytes s.external z.external [(base-8,8)])
    (resources : Llama2c.Calls.HeapHere (heapEnv l) H 0x418078 (samplerKeep s.external base)
      z.external (base+968) 32712 56)
    (regs : ∀ r ∈ ([X86.Syntax.Reg.r12,.r13,.r14,.rbx] : List _), reg z r = reg s r)
    (fs : word (argsOf (Machine.ThreadContext.capture z)) 53 = 0x418078)
    (df : (argsOf (Machine.ThreadContext.capture z))[22].get 1 = 0) :
    MainLocals l H z base := by
  let w := before.heap.window
  have pos := w.at_ (by decide : 968≤32712)
  change ((base+968)-968).toNat=(base+968).toNat-968 at pos
  simp only [BitVec.add_sub_cancel] at pos
  have low := w.low
  have high := w.high
  have bottom := before.layout.stackBase
  have push : (base-8).toNat=base.toNat-8 := rsp_sub_toNat before.mode.low
  have view := before.mode.afterWrites fr
  have ptr := view.pointer
  have loc {off bits : Nat} (fits : off+bits/8≤968) :
      memLoad z.external (base+BitVec.ofNat 64 off) bits =
        memLoad s.external (base+BitVec.ofNat 64 off) bits := by
    have addr := toNat_add_ofNat (a:=base) (n:=969) (by omega : base.toNat+969≤LinuxUserProofs.Memory.userLimit)
      (by omega : off<969)
    apply fr.load_disj w.injective (by rw [addr]; omega)
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact ⟨by dsimp; omega,Or.inr (by change (base-8).toNat+8≤_; rw [addr]; omega)⟩
  have sentinel (k : Nat) (depth : k=1729 ∨ k=1217) :
      memLoad z.external (base-BitVec.ofNat 64 k) 8 =
        memLoad s.external (base-BitVec.ofNat 64 k) 8 := by
    have off : base-BitVec.ofNat 64 k = (base+968)-BitVec.ofNat 64 (968+k) := by
      rcases depth with rfl|rfl <;> bv_normalize
    have addr := w.at_ (show 968+k≤32712 by omega)
    rw [off]
    apply fr.load_disj w.injective (by rw [addr]; omega)
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨by dsimp; omega,Or.inl (by change ((base+968)-BitVec.ofNat 64 (968+k)).toNat+1≤(base-8).toNat
                                      rw [addr]; omega)⟩
  have static (a : BitVec 64) (bits : Nat) (range : a.toNat+bits/8≤0x419000) :
      memLoad z.external a bits = memLoad s.external a bits := by
    apply fr.load_disj w.injective (Nat.le_trans range (by decide : 0x419000 ≤ LinuxUserProofs.Memory.userLimit))
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact ⟨by dsimp; omega,Or.inl (by change a.toNat+bits/8≤(base-8).toNat; omega)⟩
  have fields := before.beforeChat.ofFields (static _ _ (by decide)) (static _ _ (by decide)) (static _ _ (by decide))
  have queue (port) : Llama2c.pipeBytes z port = Llama2c.pipeBytes s port := by
    obtain ⟨_,store⟩ := fr.eq
    unfold Llama2c.pipeBytes
    rw [store]; rfl
  have clean := before.pristine.ofFields (queue _) (queue _) fields.empty (by
    intro f hf off ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ho
    rcases hf with rfl|rfl <;> rcases ho with rfl|rfl <;> exact static _ _ (by decide))
  refine ⟨⟨?_,?_,(loc (off:=24) (bits:=64) (by decide)).trans before.user,
    (loc (off:=32) (bits:=64) (by decide)).trans before.system,fs,df,before.abi,before.top,?_,before.layout,
    (static _ _ (by decide)).trans before.noFiles,⟨(sentinel 1729 (.inl rfl)).trans before.sentinels.1,
      (sentinel 1217 (.inr rfl)).trans before.sentinels.2⟩,
    fields,clean⟩,
    (regs _ (by decide)).trans before.steps,(regs _ (by decide)).trans before.seed,
    (regs _ (by decide)).trans before.options,(regs _ (by decide)).trans before.transformer⟩
  · rw [ptr]; exact view
  · rw [ptr]; exact before.argvHigh
  · simpa only [samplerKeep,ptr] using resources

/-- The remaining public fields are read on B4's actual entry processor. The
pathname is out of the stack write and the kernel descriptor/mapping views
are unchanged by the CALL. -/
theorem tokenizerSlotAfterPush {l ds H s z} (before : TransformerBackSlot l ds H s)
    (fr : KeptBytes s.external z.external [(reg s .rsp-8,8)])
    (stack : reg z .rsp+8 = reg s .rsp)
    (common : MainLocals l H z (reg z .rsp+8))
    (ret : Composition.Word z (reg z .rsp) 8 0x401220) (vocab : (reg z .rdx).setWidth 32=32000)
    (object : reg z .rbp = reg s .rsp+368) (name : reg z .rsi = memLoad s.external (reg s .rsp+16) 64)
    (control : MxcsrDefault z) :
    Llama2c.BuildTokenizer.Machine.TokenizerSlot l H z := by
  let ptr := memLoad s.external (reg s .rsp+16) 64
  obtain ⟨rd,slash,t,zero,above,pathHigh,offHeap⟩ := before.path
  have w := before.heap.window
  have pos := w.at_ (by decide : 968≤32712)
  change ((reg s .rsp+968)-968).toNat=(reg s .rsp+968).toNat-968 at pos
  simp only [BitVec.add_sub_cancel] at pos
  have low := w.low
  have high := w.high
  have push : (reg s .rsp-8).toNat=(reg s .rsp).toNat-8 := rsp_sub_toNat before.mode.low
  have keep (i : Nat) (hi : i<8) : memLoad z.external (ptr+BitVec.ofNat 64 i) 8 =
      memLoad s.external (ptr+BitVec.ofNat 64 i) 8 := by
    have addr := toNat_add_ofNat rd.1 hi
    apply fr.load_disj w.injective (by rw [addr]; have := rd.1; omega)
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact ⟨by dsimp; omega,Or.inr (by change (reg s .rsp-8).toNat+8≤_; rw [addr]; omega)⟩
  obtain ⟨b,store⟩ := fr.eq
  refine ⟨common,ret,vocab,stack ▸ object,?_,?_,?_,?_,?_,?_,control,?_⟩
  · rw [name,stack]
    have first : memLoad z.external ptr 8 = memLoad s.external ptr 8 := by
      simpa only [BitVec.add_zero] using keep 0 (by decide)
    exact ⟨fr.readable rd,first.trans slash,
      (keep 1 (by decide)).trans t,(keep 2 (by decide)).trans zero,above,pathHigh,offHeap⟩
  · rw [store]; exact before.modelFd
  · rw [store]; exact before.freeFd
  · rw [store]; exact before.unmapped
  · rw [store]; exact before.zero
  · rw [stack]
    apply transformerAfterStores before.toMainLocalsMem before.built fr
    · intro r hr
      exact .inl (List.mem_singleton.mp hr)
    · exact stack ▸ common.transformer
  · rw [stack]
    exact transformerComputeAfterStores before.toMainLocalsMem before.compute fr
      (fun _ hr => .inl (List.mem_singleton.mp hr))

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
