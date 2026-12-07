import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReturnRegisters
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerMemory
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerObjects

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private theorem fsFromSaved {a b : Regs} (h : savedControls a = savedControls b) :
    word a 53 = word b 53 := congrArg Prod.fst h

private theorem captured (s : KernelState) :
    let v := argsOf (Machine.ThreadContext.capture s)
    word v 0 = reg s .rax ∧ word v 3 = reg s .rbx ∧ word v 4 = reg s .rsp ∧
    word v 5 = reg s .rbp ∧ word v 12 = reg s .r12 ∧ word v 13 = reg s .r13 ∧ word v 14 = reg s .r14 := by
  simp only [word,argsOf_get]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Instantiate the sampler return slot from the same native post, saved
registers and heap that the annotation sees at the actual RET successor. -/
theorem samplerReturnedSlot {l H s o rs es z}
    (entry : At l .sampler s) (slot : SamplerSlot l H s)
    (post : (mallocSpec (HeapReply (some l.tid))).post (samplerMappedCall l H s) o rs)
    (stored : o.store=z.external) (registers : RegsAt mainReturnMask o.values z)
    (closed : heapCallsClosed l es) :
    ∃ J, HeapPost (samplerMappedCall l H s) o J ∧ SamplerBackSlot l es J z := by
  obtain ⟨trace,J,hp,kept,allocation⟩ := post
  have regular := (samplerMappedPost hp).1
  have plain : (mallocSpec (HeapReply (some l.tid))).post (heapCallAt l H s) o rs :=
    ⟨trace,J,regular,kept,allocation⟩
  let v := argsOf (Machine.ThreadContext.capture z)
  have copied (i : Nat) (hi : i<Reg.count) (live : Live mainReturnMask i) : v[i]=o.values[i] := by
    simp only [v,argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
    exact (registers i hi live).symm
  have val (i : Nat) (hi : i<Reg.count) (live : Live mainReturnMask i) : word v i hi=word o.values i hi :=
    congrArg (Value.get 64) (copied i hi live)
  have saved := regular.returns.2.2
  change CalleeSavedKept (argsOf (Machine.ThreadContext.capture s)) o.values at saved
  obtain ⟨bx,bp,steps,seed,opts,_,ctrl⟩ := saved
  have fs : word v 53=0x418078 := by
    rw [val 53 (by decide) (by decide +kernel),fsFromSaved (a:=o.values) (b:=argsOf (Machine.ThreadContext.capture s)) ctrl]
    exact slot.1.fs
  have df : v[22].get 1=0 := (congrArg (Value.get 1) (copied 22 (by decide) (by decide))).trans hp.df
  have mxcsr : MxcsrDefault z :=
    MxcsrDefault.of_savedControls ctrl (copied 39 (by decide) (by decide +kernel)) slot.1.control
  obtain ⟨ax',bx',sp',bp',steps',seed',opts'⟩ := captured z
  obtain ⟨_,bx₀,_,bp₀,steps₀,seed₀,opts₀⟩ := captured s
  have stack : reg z .rsp=reg s .rsp+8 := by
    rw [←sp',val 4 (by decide) (by decide),regular.returns.2.1,heapCallAt_rsp]
  have result : reg z .rax=word o.values 0 := ax'.symm.trans (val 0 (by decide) (by decide))
  have owned : ∀ a∈H.allocs, a∈J.allocs := by
    rcases allocation with null|fresh
    · rw [null.2]; exact fun _ h => h
    · rw [fresh.2.1]; exact fun _ h => List.mem_cons_of_mem _ h
  have loc : MainLocals l J z (reg s .rsp+8) := by
    refine ⟨samplerMemoryAfter slot regular owned stored fs df,?_,?_,?_,?_⟩
    · rw [←steps',val 12 (by decide) (by decide),steps,steps₀,slot.1.steps]
    · rw [←seed',val 13 (by decide) (by decide),seed,seed₀,slot.1.seed]
    · rw [←opts',val 14 (by decide) (by decide),opts,opts₀,slot.1.options]
    · rw [←bx',val 3 (by decide) (by decide),bx,bx₀,slot.1.transformer]
  have rbp : reg z .rbp=reg s .rsp+8+368 := by
    rw [←bp',val 5 (by decide) (by decide),bp,bp₀,slot.1.tokenizer]
  have objects := samplerObjectsAfter slot hp stored owned (stored ▸ kept) loc rbp mxcsr
  have fields := slot.2.ofHeapKeep regular.keep
  have nonnull := samplerReturnSeparation slot plain stored.symm stack result
  have allocated : reg z .rax=0 ∨ (reg z .rax,256000)∈J.allocs := by
    rw [result]
    rcases allocation with null|fresh
    · exact .inl null.1
    · right
      have size : (word (samplerMappedCall l H s).call.args 7).toNat=256000 := by
        change (word (heapCallAt l H s).call.args 7).toNat=256000
        rw [heapCallAt_rdi,show reg s .rdi=256000 from entry.2.1.2]
        decide
      rw [fresh.2.1,size]
      exact List.mem_cons_self
  exact ⟨J,hp,stack ▸ objects,stack ▸ stored ▸ fields,closed,allocated,nonnull⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
