import Hkdf.Proofs.Standard.Finalize

set_option autoImplicit false

/-! The HMAC context copy and the finalizer call at exact ticks, with the copy's
memcpy supplied by the caller. -/

namespace Hkdf.Proofs.Standard.Finalize

open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.CallFrame
open Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common

theorem call_copy_exact [Bindings] {initial s : RamState}
    {salt : Option ByteArray} {inputs : Array Input}
    (ctx : Context initial salt inputs) (buffered : Buffered initial s salt (concatenation inputs))
    (rip : s.RIP = 0x20001739) :
    ∃ t, Advances (returnBoundary initial) 1 s t ∧ MemWritable s (pushAddr s) 8 ∧
      pushAddr s = stackPtr initial - 528 ∧ State initial t ∧
      (callEffect (callMemPtr 0x20001739 (.rip 0xfffbd9)) 0x2000173f s).Holds s t ∧
      t.RIP = 0x2000dd60 ∧ stackPtr t = stackPtr initial - 528 ∧
      returnBoundary t = ⟨0x2000173f, frameBase initial⟩ := by
  have outside := (returnBoundary_valid ctx).2.2
  have avoid : (Stack.region initial 1792).Avoids
      (fun a ↦ InProgram a ∨ Hkdf.Proofs.Program.InPageTables a) := by
    change (Stack.region initial hkdfSha256Extract.minStackBytes).Avoids _
    exact (ctx.call.stackSeparation.2 _ (by simp)).2
  have sp : stackPtr s = frameBase initial := buffered.rsp
  have pushed : pushAddr s = stackPtr initial - 528 := by
    rw [pushAddr, sp, frameBase, BitVec.sub_sub]
    rfl
  have writable : MemWritable s (pushAddr s) 8 := by
    rw [pushed]
    exact stack_writable8 ctx.call.stack avoid buffered.allocated (by decide) (by decide)
  have apart : RangeApart (pushAddr s) 8 0x20001739 6 := by
    rw [pushed]
    exact Hkdf.Proofs.Standard.stack_codeApart ctx (offset := 528) (len := 8)
      (codeOffset := 0x1739) (codeLen := 6) (by decide) (by decide) (by decide)
  have pointer := Common.Memory.memcpy_pointer buffered.loaded
  have target : callMemPtr 0x20001739 (.rip 0xfffbd9) s = 0x2000dd60 := by
    exact pointer.2
  have instruction := programText_slice (programLoaded_codeIn buffered.loaded) 0x1739
    (encodeCallM64 (.rip 0xfffbd9)) (by decide +kernel) (by decide +kernel)
  obtain ⟨t, callRun, running, effect, ret⟩ := buffered.toRunning.call_exact
    (call_m64_effect_step 0x20001739 (.rip 0xfffbd9) (by decide) rfl rfl)
    instruction ⟨⟨⟨rip, writable, apart⟩, by rw [target]; decide⟩, pointer.1⟩
    (by rw [target]; exact boundary_ne_program outside (inProgram_of_textOffset 0xdd60 (by decide)))
    (call_stack_writes buffered.rsp ctx.call.stack)
    (by intro region member a contains inside
        have equal : region = Stack.region initial hkdfSha256Extract.minStackBytes := by simpa using member
        subst region
        exact avoid a contains (.inl inside))
  have saved := buffered.saved.of_agrees
    (call_saved buffered.rsp effect (by unfold OffsetsApart; decide +kernel) (by decide))
  refine ⟨t, callRun, writable, pushed, ⟨running, saved⟩, effect, effect.rip.trans target, ?_, ?_⟩
  · exact effect.writes.1.trans pushed
  · change returnBoundary t = ⟨0x2000173f, stackPtr s⟩ at ret
    simpa only [sp] using ret


theorem call_finalizer_exact [Bindings] {initial s : RamState}
    {salt : Option ByteArray} {inputs : Array Input}
    (ctx : Context initial salt inputs) (preserved : Preserved initial s)
    (rip : s.RIP = 0x20001747) :
    ∃ t, Advances (returnBoundary initial) 1 s t ∧ MemWritable s (pushAddr s) 8 ∧
      pushAddr s = stackPtr initial - 528 ∧ State initial t ∧ (callEffect (fun _ ↦ 0x2000dd90) 0x2000174c s).Holds s t ∧
      t.RIP = 0x2000dd90 ∧ stackPtr t = stackPtr initial - 528 ∧
      returnBoundary t = ⟨0x2000174c, frameBase initial⟩ := by
  have outside := (returnBoundary_valid ctx).2.2
  have avoid : (Stack.region initial hkdfSha256Extract.minStackBytes).Avoids
      (fun a ↦ InProgram a ∨ Hkdf.Proofs.Program.InPageTables a) := (ctx.call.stackSeparation.2 _ (by simp)).2
  have sp : stackPtr s = frameBase initial := preserved.rsp
  have pushed : pushAddr s = stackPtr initial - 528 := by
    rw [pushAddr, sp, frameBase, BitVec.sub_sub]
    rfl
  have writable : MemWritable s (pushAddr s) 8 := by
    rw [pushed]
    exact stack_writable8 ctx.call.stack avoid preserved.allocated (by decide) (by decide)
  have apart : RangeApart (pushAddr s) 8 0x20001747 5 := by
    rw [pushed]
    exact Hkdf.Proofs.Standard.stack_codeApart ctx (offset := 528) (len := 8)
      (codeOffset := 0x1747) (codeLen := 5) (by decide) (by decide) (by decide)
  have step := call_rel32_effect_step 0x20001747 0xc644 (by decide +kernel)
  change StepEffect (PushPre 0x20001747 5) (codeRange 0x20001747 (encodeCallRel32 0xc644))
    (callEffect (fun _ ↦ 0x2000dd90) 0x2000174c) at step
  have instruction := programText_slice (programLoaded_codeIn preserved.loaded) 0x1747
    (encodeCallRel32 0xc644) (by decide +kernel) (by decide +kernel)
  obtain ⟨t, callRun, running, effect, ret⟩ := preserved.toRunning.call_exact step instruction
    ⟨rip, writable, apart⟩
    (boundary_ne_program outside (inProgram_of_textOffset 0xdd90 (by decide)))
    (call_stack_writes preserved.rsp ctx.call.stack)
    (by intro region member a contains inside
        have equal : region = Stack.region initial hkdfSha256Extract.minStackBytes := by
          simpa using member
        subst region
        exact avoid a contains (.inl inside))
  have saved := preserved.saved.of_agrees
    (call_saved preserved.rsp effect (by unfold OffsetsApart; decide +kernel) (by decide))
  refine ⟨t, callRun, writable, pushed, ⟨running, saved⟩, effect, effect.rip, effect.writes.1.trans pushed, ?_⟩
  simpa only [sp] using ret

theorem prepare_copy_exact [Bindings] {initial s : RamState}
    {salt : Option ByteArray} {inputs : Array Input}
    (ctx : Context initial salt inputs) (completed : Completed initial s salt inputs) :
    ∃ t, Advances (returnBoundary initial) 4 s t ∧ ReadyToStep t ∧
      Buffered initial t salt (concatenation inputs) ∧
      t.RIP = 0x20001739 ∧
      t.regValue .rbx = frameBase initial + 328 ∧
      t.regValue .rsi = hmacBase initial ∧
      t.regValue .rdx = 144 ∧
      t.regValue .rdi = frameBase initial + 328 := by
  have outside := (returnBoundary_valid ctx).2.2
  obtain ⟨t, run, ready, _, effect, _⟩ := copySetup_run_checked (returnBoundary initial) outside _
    (_root_.Crypto.BlockRow.ignore copySetup_runRows).checked s
    (Hkdf.Proofs.Common.Machine.supportedMachine_readyToStep completed.machine)
    (copySetup_code completed.loaded) completed.rip
  have frame : AgreesExcept [.reg 3, .reg 6, .reg 2, .reg 7, .rip] s t := effect.agrees
  have memory := frame.external (by simp [Component.Covers])
  have preserved := Preserved.of_noMem ctx completed.toPreserved run ready frame
    (by simp [Component.Covers]) (by simp) (by simp)
  have hmac : HmacAt t (hmacBase initial) (saltKey salt) (concatenation inputs) := by
    apply completed.hmac.of_copy
    intro i hi
    rw [memory]
  have stores := effect.writes
  simp only [copySetupEffect, Write.AllHold] at stores
  change t.regValue .rbx = stackPtr s + 328 ∧ t.regValue .rsi = stackPtr s + 120 ∧
    t.regValue .rdx = 144 ∧ t.regValue .rdi = stackPtr s + 328 at stores
  have sp : stackPtr s = frameBase initial := completed.rsp
  refine ⟨t, run, ready, ⟨preserved, hmac⟩, effect.rip, ?_, ?_, stores.2.2.1, ?_⟩
  · simpa only [sp] using stores.1
  · simpa only [sp, hmacBase] using stores.2.1
  · simpa only [sp] using stores.2.2.2

theorem copy_hmac_with [Bindings] {initial s : RamState}
    {salt : Option ByteArray} {inputs : Array Input}
    (ctx : Context initial salt inputs) (completed : Completed initial s salt inputs)
    (selected : RamState → Prop)
    (memcpy : ∀ {u a : RamState}, Advances (returnBoundary initial) 4 s u → u.RIP = 0x20001739 →
      stackPtr u = frameBase initial → MemWritable u (pushAddr u) 8 → pushAddr u = stackPtr initial - 528 →
      Advances (returnBoundary initial) 1 u a → stackPtr a = stackPtr initial - 528 →
      CalleePre a (returnBoundary initial) 0x2000dd60 144 144 0 → a.regValue .rdx = 144 →
      a.regValue .rsi = stackPtr initial - 400 → a.regValue .rdi = stackPtr initial - 192 →
      ∃ t, selected t ∧ CalleeResult a t (returnBoundary initial) 144 0 ∧
        (∀ i < 144, t.external[a.regValue .rdi + BitVec.ofNat 64 i]? =
          a.external[a.regValue .rsi + BitVec.ofNat 64 i]?) ∧
        AgreesExcept (Common.Memory.Copy.copyComponents a 144 ++ [.reg 4, .rip]) a t) :
    ∃ t, selected t ∧ ReadyToStep t ∧ Preserved initial t ∧ t.RIP = 0x2000173f ∧
      t.regValue .rbx = stackPtr initial - 192 ∧
      HmacAt t (stackPtr initial - 192) (saltKey salt) (concatenation inputs) := by
  obtain ⟨u, setupRun, readyU, buffered, rip, bx, si, dx, di⟩ := prepare_copy_exact ctx completed
  have source : hmacBase initial = stackPtr initial - 400 := by
    change stackPtr initial - 520 + 120 = stackPtr initial - 400
    bv_omega
  have destination : frameBase initial + 328 = stackPtr initial - 192 := by
    change stackPtr initial - 520 + 328 = stackPtr initial - 192
    bv_omega
  rw [destination] at bx di
  obtain ⟨a, callRun, writable, pushed, stateA, call, ripA, rspA, returnA⟩ := call_copy_exact ctx buffered rip
  have siA : a.regValue .rsi = stackPtr initial - 400 :=
    (call.agrees.read (n := 64) (r := 6) (by simp [callEffect, pushEffect_components])).trans
      (si.trans source)
  have diA : a.regValue .rdi = stackPtr initial - 192 :=
    (call.agrees.read (n := 64) (r := 7) (by simp [callEffect, pushEffect_components])).trans di
  have pre := copy_pre ctx stateA.toRunning ripA rspA siA diA (by
    rw [returnA]
    exact inProgram_of_textOffset 0x173f (by decide))
  have length : a.regValue .rdx = 144 :=
    (call.agrees.read (n := 64) (r := 2) (by simp [callEffect, pushEffect_components])).trans dx
  obtain ⟨t, picked, result, bytes, agrees⟩ := memcpy setupRun rip buffered.rsp writable pushed callRun rspA pre length siA diA
  have stateT := copy_state ctx stateA result rspA diA
  have saved := copy_saved ctx result.frame rspA diA
  have callSaved := call_saved buffered.rsp call
    (offset := 48) (size := 56) (by unfold OffsetsApart; decide +kernel) (by decide)
  have persistent := copy_persistent ctx result.frame rspA diA
  have current : Preserved initial t := by
    apply buffered.toPreserved.of_observations stateT.toRunning
      (fun i hi ↦ (saved i hi).trans (callSaved i hi))
    · intro offset member i hi
      have bound : offset ≤ 520 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;> decide
      have address : frameBase initial + BitVec.ofNat 64 offset =
          stackPtr initial - BitVec.ofNat 64 (520 - offset) := by
        simpa only [show rspOf u = frameBase initial from buffered.rsp] using
          Standard.stack_address (s := u) buffered.rsp bound
      have callSame := call_saved buffered.rsp call (offset := 520 - offset) (size := 8)
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl <;>
            unfold OffsetsApart <;> decide +kernel) (by decide)
      rw [← address] at callSame
      exact (persistent offset member i hi).trans (callSame i hi)
    · rw [show t.regValue .rsp = (returnBoundary a).rsp from result.rsp, returnA]
  have hmacA : HmacAt a (stackPtr initial - 400) (saltKey salt) (concatenation inputs) := by
    apply buffered.hmac.of_copy
    intro i hi
    have same := call_saved buffered.rsp call (offset := 400) (size := 144)
      (by unfold OffsetsApart; decide +kernel) (by decide)
    rw [source]
    exact same i hi
  have hmacT : HmacAt t (stackPtr initial - 192) (saltKey salt) (concatenation inputs) := by
    apply hmacA.of_copy
    intro i hi
    simpa only [siA, diA] using bytes i hi
  refine ⟨t, picked, supportedMachine_readyToStep result.machine, current, ?_, ?_, hmacT⟩
  · rw [result.rip, returnA]
  · exact (result.abi.1 .rbx (by simp)).trans
      ((call.agrees.read (n := 64) (r := 3) (by simp [callEffect, pushEffect_components])).trans bx)


theorem prepare_with [Bindings] {initial s : RamState}
    {salt : Option ByteArray} {inputs : Array Input}
    (ctx : Context initial salt inputs) (completed : Completed initial s salt inputs)
    (selected : RamState → Prop)
    (memcpy : ∀ {u a : RamState}, Advances (returnBoundary initial) 4 s u → u.RIP = 0x20001739 →
      stackPtr u = frameBase initial → MemWritable u (pushAddr u) 8 → pushAddr u = stackPtr initial - 528 →
      Advances (returnBoundary initial) 1 u a → stackPtr a = stackPtr initial - 528 →
      CalleePre a (returnBoundary initial) 0x2000dd60 144 144 0 → a.regValue .rdx = 144 →
      a.regValue .rsi = stackPtr initial - 400 → a.regValue .rdi = stackPtr initial - 192 →
      ∃ t, selected t ∧ CalleeResult a t (returnBoundary initial) 144 0 ∧
        (∀ i < 144, t.external[a.regValue .rdi + BitVec.ofNat 64 i]? =
          a.external[a.regValue .rsi + BitVec.ofNat 64 i]?) ∧
        AgreesExcept (Common.Memory.Copy.copyComponents a 144 ++ [.reg 4, .rip]) a t) :
    ∃ u v t, selected u ∧ u.RIP = 0x2000173f ∧ Advances (returnBoundary initial) 2 u v ∧ v.RIP = 0x20001747 ∧
      MemWritable v (pushAddr v) 8 ∧ pushAddr v = stackPtr initial - 528 ∧
      Advances (returnBoundary initial) 1 v t ∧ State initial t ∧
      CalleePre t (returnBoundary initial) 0x2000dd90 144 176 1264 ∧
      HmacAt t (t.regValue .rsi) (saltKey salt) (concatenation inputs) ∧
      stackPtr t = stackPtr initial - 528 ∧
      t.regValue .rsi = stackPtr initial - 192 ∧
      t.regValue .rdi = stackPtr initial - 400 ∧
      returnBoundary t = ⟨0x2000174c, frameBase initial⟩ ∧
      memLoad t.external (frameBase initial + 96) 64 = initial.regValue .r9 ∧
      64 + (concatenation inputs).size < 2^61 := by
  obtain ⟨u, picked, readyU, preserved, rip, bx, hmac⟩ := copy_hmac_with ctx completed selected memcpy
  have outside := (returnBoundary_valid ctx).2.2
  obtain ⟨v, run, ready, _, setup, _⟩ := finalizerSetup_run_checked (returnBoundary initial) outside _
    (_root_.Crypto.BlockRow.ignore finalizerSetup_runRows).checked u readyU
    (finalizerSetup_code preserved.loaded) rip
  have frame : AgreesExcept [.reg 7, .reg 6, .rip] u v := setup.agrees
  have current := Preserved.of_noMem ctx preserved run ready frame
    (by simp [Component.Covers]) (by simp) (by simp)
  have inputHmac : HmacAt v (stackPtr initial - 192) (saltKey salt) (concatenation inputs) := by
    apply hmac.of_copy
    intro i hi
    rw [frame.external (by simp [Component.Covers])]
  have values := setup.writes
  simp only [finalizerSetupEffect, Write.AllHold] at values
  change v.regValue .rdi = stackPtr u + 120 ∧ v.regValue .rsi = u.regValue .rbx at values
  have source : v.regValue .rsi = stackPtr initial - 192 := values.2.trans bx
  have target : v.regValue .rdi = stackPtr initial - 400 := by
    have sp : stackPtr u = frameBase initial := preserved.rsp
    rw [values.1, sp]
    change stackPtr initial - 520 + 120 = stackPtr initial - 400
    bv_omega
  obtain ⟨t, callRun, writable, pushed, stateT, call, ripT, rspT, returnT⟩ := call_finalizer_exact ctx current setup.rip
  have sourceT : t.regValue .rsi = stackPtr initial - 192 :=
    (call.agrees.read (n := 64) (r := 6) (by simp [callEffect, pushEffect_components])).trans source
  have targetT : t.regValue .rdi = stackPtr initial - 400 :=
    (call.agrees.read (n := 64) (r := 7) (by simp [callEffect, pushEffect_components])).trans target
  have pre := finalizer_pre ctx stateT.toRunning ripT rspT sourceT targetT (by
    rw [returnT]
    exact inProgram_of_textOffset 0x174c (by decide))
  have outputSame := call_saved current.rsp call (offset := 424) (size := 8)
    (by unfold OffsetsApart; decide +kernel) (by decide)
  have outputAddress : frameBase initial + 96 = stackPtr initial - 424 := by
    change stackPtr initial - 520 + 96 = stackPtr initial - 424
    bv_omega
  have outputPointer : memLoad t.external (frameBase initial + 96) 64 = initial.regValue .r9 := by
    calc
      _ = memLoad v.external (frameBase initial + 96) 64 := by
        simpa only [outputAddress] using agrees_memLoad outputSame
      _ = initial.regValue .r9 := current.outputPointer
  refine ⟨u, v, t, picked, rip, run, setup.rip, writable, pushed, callRun, stateT, pre, ?_, rspT, sourceT, targetT, returnT, outputPointer,
    extract_message_bound ctx.call⟩
  rw [sourceT]
  apply inputHmac.of_copy
  exact call_saved current.rsp call (by unfold OffsetsApart; decide +kernel) (by decide)

end Hkdf.Proofs.Standard.Finalize
