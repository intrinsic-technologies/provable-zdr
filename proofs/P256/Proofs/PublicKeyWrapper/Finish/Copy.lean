import P256.Proofs.PublicKeyWrapper.Finish.CopyPre

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program

/-- The copy's three phase counts depend on the actual destination alignment. -/
abbrev copyWords (s : RamState) := (65 - memcpyHead s 65) / 8
abbrev copyTail (s : RamState) := (65 - memcpyHead s 65) % 8
abbrev copyRetTick (s : RamState) := CopySchedule.retTick (memcpyHead s 65) (copyWords s) (copyTail s)

structure CopyPath [Bindings] (initial s c u : RamState) : Prop where
  enter : Advances (returnBoundary initial) 1 s c
  state : State initial c 352
  valid : CalleePre c (returnBoundary initial) 0x11c930 65 65 0
  returnWord : stackTop c = 0x10202b
  source : c.regValue .rsi = stackPtr initial - 344
  destination : c.regValue .rdi = initial.regValue .rcx + 8
  schedule : CopySchedule c (returnBoundary initial) 65 (memcpyHead c 65) (copyWords c) (copyTail c)
  returned : Advances (returnBoundary initial) (copyRetTick c + 1) c u

set_option maxHeartbeats 800000 in
theorem copy_correct_traced [Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (state : State initial s 344) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rip : s.RIP = 0x102025) (source : s.regValue .rsi = stackPtr initial-344)
    (destination : s.regValue .rdi = initial.regValue .rcx+8)
    (count : s.regValue .rdx = 65) (length : s.regValue .r15 = 65)
    (bytes : (MemoryRegion.mk (stackPtr initial-344).toNat 65).HasBytes s.external
      (Keys.publicKeyOfSecret #[input])) : ∃ c u, CopyPath initial s c u ∧ Copied initial u input := by
  have size : (Keys.publicKeyOfSecret #[input]).size = 65 := bytes.1
  have pre := pre_of_call call size
  have push : pushAddr s = stackPtr initial-352 := by
    rw [pushAddr,state.rsp,BitVec.sub_sub]
    rfl
  have writable : MemWritable s (pushAddr s) 8 := by
    rw [push]
    exact writable_of_grow (stack_sub_writable8 pre.stack
      (fun a ha hp => pre.stackAvoids a ha (.inr hp)) (by decide) (by decide)) state.allocated
  have apart : RangeApart (pushAddr s) 8 0x102025 6 := by
    rw [push]
    intro i hi j hj eq
    apply pre.stackAvoids _ (pre.stack_contains (off := 352) (by decide) (by decide) ⟨i,hi,rfl⟩)
    apply Or.inl
    change InProgram (stackPtr initial - 352 + BitVec.ofNat 64 i)
    rw [eq]
    have h := inProgram_of_textOffset (0x2025+j) (by omega)
    simpa only [BitVec.ofNat_add,← BitVec.add_assoc,Extracted.textAddress,BitVec.reduceAdd,BitVec.ofNat_eq_ofNat] using h
  have pointer := memcpy_pointer state.loaded
  have target : callMemPtr 0x102025 (.rip 0x1024cd) s = 0x11c930 := pointer.2
  obtain ⟨a,step,ready,effect⟩ := call_m64_effect_step 0x102025 (.rip 0x1024cd)
    trivial rfl rfl s (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x2025 _
      (by decide) (by decide +kernel))
    ⟨⟨⟨rip,writable,apart⟩,by rw [target]; decide⟩,pointer.1⟩
  have effect' : (callEffect (fun _ => 0x11c930) 0x10202b s).Holds s a := by
    change (callEffect (callMemPtr 0x102025 (.rip 0x1024cd)) 0x10202b s).Holds s a at effect
    simpa only [callEffect,pushEffect,target] using effect
  have run : Advances (returnBoundary initial) 1 s a := Advances.of_step step (.inl (by
    rw [effect'.rip]
    exact boundary_ne_program outside (inProgram_of_textOffset 0x1c930 (by decide))))
  have agA : AgreesExcept [.reg 4,.mem (stackPtr initial-352) 8,.rip] s a := by
    simpa only [pushEffect_components,push] using effect'.agrees
  have stateA : State initial a 352 := state.after_effect call run ready agA
    (by
      intro c hc x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact hx.elim
      · exact ⟨workRegion initial,by simp,work_contains pre.stack (by decide) (by decide) hx⟩
      · exact hx.elim)
    (effect'.writes.1.trans push) (by simp) (by simp)
  have srcA : a.regValue .rsi = stackPtr initial-344 :=
    (agA.read (n := 64) (r := 6) (by simp)).trans source
  have dstA : a.regValue .rdi = initial.regValue .rcx+8 :=
    (agA.read (n := 64) (r := 7) (by simp)).trans destination
  have child := copy_pre pre stateA outside effect'.rip srcA dstA (by
    change InProgram (stackTop a)
    rw [(callEffect_stack effect').1]
    exact inProgram_of_textOffset 0x202b (by decide))
  have countA := (agA.read (n := 64) (r := 2) (by simp)).trans count
  obtain ⟨u,schedule,ticks,result,copied,agCopy⟩ := memcpy_with_schedule child countA (by decide)
  let changes : List Component := [.reg 0,.reg 1,.reg 2,.reg 4,.reg 6,.reg 7,.reg 8,
    .flags,.rip,.mem (initial.regValue .rcx+8) 65,.mem (stackPtr initial-352) 8]
  have ag : AgreesExcept changes s u := (agA.trans agCopy).mono (by
    simp [changes,Copy.copyComponents,Copy.registerComponents,dstA])
  have outputEq : outputRegion secretKeyPublicKey initial [input] = registerRegion initial .rcx 73 := by
    change registerRegion initial .rcx (8+(Keys.publicKeyOfSecret #[input]).size) = _
    rw [size]
  have localFrame : MemoryWriteFrame s u (outputRegions initial input) := ag.memoryWriteFrame (by
    intro c hc x hx
    simp only [changes,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact hx.elim
    · refine ⟨outputRegion secretKeyPublicKey initial [input],by simp [outputRegions],?_⟩
      rw [outputEq]
      exact pre.output_contains (by decide) hx
    · exact ⟨callStack secretKeyPublicKey initial,by simp [outputRegions],
        stack_contains_callStack (pre.stack_contains (by decide) (by decide) hx)⟩)
  have initialFrame : MemoryWriteFrame initial s (outputRegions initial input) := by
    intro x hx
    apply state.frame x
    intro r hr ha
    exact hx r (by simpa [outputRegions,wrapperRegions] using Or.inr hr) ha
  have saved (off : Nat) (bound : off ≤ 48) :
      memLoad u.external (stackPtr initial-BitVec.ofNat 64 off) 64 =
        memLoad s.external (stackPtr initial-BitVec.ofNat 64 off) 64 := by
    apply memLoad_agrees_apart ag
    intro addr len hc
    simp only [changes,List.mem_cons,List.not_mem_nil,or_false,Component.mem.injEq,
      reduceCtorEq,false_or] at hc
    rcases hc with h | h
    · rcases h with ⟨haddr,hlen⟩
      subst addr
      subst len
      exact pre.output_apart_stack (off := off) (len := 8) (outOff := 8) (outLen := 65) (by omega) (by omega) (by decide)
    · rcases h with ⟨haddr,hlen⟩
      subst addr
      subst len
      exact stack_sub_apart pre.stack (a := 352) (b := off) (na := 8) (nb := 8) (by decide) (by omega) (by decide) (by omega) (.inl (by omega))
  obtain ⟨fuel,runU⟩ := result.execution
  obtain ⟨previous,runS⟩ := state.execution
  refine ⟨a,u,⟨run,stateA,child,(callEffect_stack effect').1,srcA,dstA,schedule,ticks⟩,⟨⟨previous+1+fuel,(runS.trans run).trans runU⟩,
    result.bindingsSupported,result.machine,result.loaded,result.directionFlag,
    (result.rsp.trans (callEffect_stack effect').2).trans state.rsp,
    (ag.read (n := 64) (r := 3) (by simp [changes])).trans state.output,
    (ag.read (n := 64) (r := 14) (by simp [changes])).trans state.capacity,
    (ag.read (n := 64) (r := 15) (by simp [changes])).trans length,
    (saved 48 (by decide)).trans state.savedRbx,
    (saved 24 (by decide)).trans state.savedR14,
    (saved 16 (by decide)).trans state.savedR15,?_,?_,
    fun x hx => ag.grow x (state.allocated x hx),memoryWriteFrame_trans initialFrame localFrame,
    result.rip.trans (callEffect_stack effect').1,?_⟩⟩
  · have h := saved 0 (by decide)
    simp only [BitVec.sub_zero] at h
    exact h.trans state.returnAddress
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (saved 8 (by decide)).trans (state.otherRegisters .rbp (by simp))
    · exact (saved 40 (by decide)).trans (state.otherRegisters .r12 (by simp))
    · exact (saved 32 (by decide)).trans (state.otherRegisters .r13 (by simp))
  · refine ⟨size,?_⟩
    intro i
    have hi : i.val < 65 := by have := i.isLt; omega
    have raw := bytes.2 i
    change s.external[BitVec.ofNat 64 ((stackPtr initial-344).toNat+i.val)]? = _ at raw
    change u.external[BitVec.ofNat 64 ((initial.regValue .rcx+8).toNat+i.val)]? = _
    simp only [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] at raw ⊢
    rw [← dstA,copied i.val hi,srcA]
    rw [agA.byte ?_]
    · exact raw
    · intro c hc hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact hv.elim
      · obtain ⟨j,hj,eq⟩ := hv
        exact stack_sub_apart pre.stack (a := 352) (b := 344) (by decide) (by decide)
          (by decide) (by decide) (.inl (by decide)) j hj i.val hi eq.symm
      · exact hv.elim

set_option maxHeartbeats 800000 in
theorem copy_correct [Bindings] {initial s : RamState} {input : ByteArray}
    {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (state : State initial s 344) (outside : ¬ InProgram (returnBoundary initial).rip)
    (rip : s.RIP = 0x102025) (source : s.regValue .rsi = stackPtr initial-344)
    (destination : s.regValue .rdi = initial.regValue .rcx+8)
    (count : s.regValue .rdx = 65) (length : s.regValue .r15 = 65)
    (bytes : (MemoryRegion.mk (stackPtr initial-344).toNat 65).HasBytes s.external
      (Keys.publicKeyOfSecret #[input])) : ∃ u, Copied initial u input := by
  obtain ⟨_,u,_,post⟩ := copy_correct_traced call state outside rip source destination count length bytes
  exact ⟨u,post⟩

end P256.Proofs.PublicKeyWrapper.Finish
