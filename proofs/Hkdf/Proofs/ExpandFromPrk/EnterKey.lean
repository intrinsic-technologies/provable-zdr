import Hkdf.Proofs.ExpandFromPrk.Dispatch
import Hkdf.Proofs.ExpandFromPrk.Prepare
import Hkdf.Proofs.ExpandFromPrk.KeyContext

set_option autoImplicit false

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.CallFrame
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem prepare_stack_entry [bindings : Bindings] {initial s : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (run : Running initial s) (sp : stackPtr s = stackPtr initial - 376) (pc : s.RIP = 0x20001246) :
    PreparePre s ∧ ∀ c ∈ (prepareEffect s).components, ∀ a, c.Covers a →
      (stackPtr initial).toNat - hkdfSha256ExpandMinStackBytes ≤ a.toNat ∧ a.toNat < (stackPtr initial).toNat := by
  have avoid := (call.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  have slot88 : rspOf s + 88 = stackPtr initial - 288 := by
    change stackPtr s + 88 = _
    rw [sp]
    bv_omega
  have slot96 : rspOf s + 96 = stackPtr initial - 280 := by
    change stackPtr s + 96 = _
    rw [sp]
    bv_omega
  have avoidCode := fun a ha hp => avoid a ha (.inl hp)
  have pre : PreparePre s := by
    refine ⟨pc, ?_, ?_⟩
    · intro i hi
      rcases (show i = 88 ∨ i = 96 by simpa using hi) with rfl | rfl
      · rw [show BitVec.ofNat 64 88 = 88 from rfl, slot88]
        exact stack_writable8 call.stack avoid run.allocated (by decide +kernel) (by decide)
      · rw [show BitVec.ofNat 64 96 = 96 from rfl, slot96]
        exact stack_writable8 call.stack avoid run.allocated (by decide +kernel) (by decide)
    · intro i hi
      rcases (show i = 88 ∨ i = 96 by simpa using hi) with rfl | rfl
      · rw [show BitVec.ofNat 64 88 = 88 from rfl, slot88]
        exact stack_codeApart (codeOffset := 0x1246) call.stack avoidCode (by decide +kernel) (by decide) (by decide)
      · rw [show BitVec.ofNat 64 96 = 96 from rfl, slot96]
        exact stack_codeApart (codeOffset := 0x1246) call.stack avoidCode (by decide +kernel) (by decide) (by decide)
  have writes : ∀ c ∈ (prepareEffect s).components, ∀ a, c.Covers a →
      (stackPtr initial).toNat - hkdfSha256ExpandMinStackBytes ≤ a.toNat ∧ a.toNat < (stackPtr initial).toNat := by
    intro c hc a ha
    simp [prepareEffect, Effect.components, Write.component, Operand.component] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    · exact stackBytesBelowEntry call.stack.2.2.1
        (offset := 288) (len := 8) (by decide +kernel) (by decide) (slot88 ▸ ha)
    · exact stackBytesBelowEntry call.stack.2.2.1
        (offset := 280) (len := 8) (by decide +kernel) (by decide) (slot96 ▸ ha)
  exact ⟨pre, writes⟩

theorem prepare_stack [bindings : Bindings] {initial s : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (run : Running initial s) (sp : stackPtr s = stackPtr initial - 376) (pc : s.RIP = 0x20001246) :
    PreparePre s ∧ WritesWithin (prepareEffect s).components #v[Stack.region initial hkdfSha256ExpandMinStackBytes] := by
  obtain ⟨pre,writes⟩ := prepare_stack_entry call run sp pc
  refine ⟨pre, ?_⟩
  intro c member a covers
  obtain ⟨lo,hi⟩ := writes c member a covers
  refine ⟨Stack.region initial hkdfSha256ExpandMinStackBytes, by simp, lo, ?_⟩
  rw [stack_region_end]
  omega

theorem enterKey_exact_source [bindings : Bindings] {initial s : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (env : MachineRamUnitStrideDecodable bindings initial)
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (enough : 32 ≤ prk.size) (run : Running initial s)
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (args : DispatchArgs initial s) (sp : stackPtr s = stackPtr initial - 376)
    (pc : s.RIP = 0x20001246) :
    ∃ u t, t.regValue .rsi = initial.regValue .rdi ∧ Advances (returnBoundary initial) 5 s u ∧ u.RIP = 0x2000125e ∧ stackPtr u = stackPtr initial - 376 ∧
      MemWritable u (pushAddr u) 8 ∧ Advances (returnBoundary initial) 1 u t ∧ (prepareEffect s).Holds s u ∧ (callEffect (fun _ => 0x20016320) 0x20001263 u).Holds u t ∧
      Running initial t ∧ Key.Context t (returnBoundary initial) prk ∧
      stackPtr t = stackPtr initial - 384 ∧ t.regValue .rdi = stackPtr initial - 192 ∧
      returnBoundary t = ⟨0x20001263, stackPtr initial - 376⟩ := by
  have avoid := (call.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  obtain ⟨pre, writes⟩ := prepare_stack call run sp pc
  have code := programText_slice (programLoaded_codeIn run.loaded) 0x1246 prepareBytes
    (by decide) (by decide +kernel)
  obtain ⟨u, exec, ready, _, effect, _⟩ := prepareKeyCall_checked (returnBoundary initial) outside _
    (_root_.Crypto.BlockRow.ignore _).checked s
    (supportedMachine_readyToStep run.machine) code pre
  have runU := run.of_agrees exec ready effect.agrees writes (stack_avoids avoid)
    (by simp [prepareEffect, Effect.components])
  have spU : stackPtr u = stackPtr initial - 376 :=
    (effect.agrees.read (n := 64) (r := 4) (by simp [prepareEffect, Effect.components])).trans sp
  have step := call_rel32_effect_step 0x2000125e 0x150bd (by decide)
  obtain ⟨t, invoked, writable, runT, pushed, ret⟩ := runU.call_stack_exact call.stack avoid spU (by decide +kernel) (by decide)
    0x125e 5 (by decide) effect.rip step
    (programText_slice (programLoaded_codeIn runU.loaded) 0x125e (encodeCallRel32 0x150bd) (by decide) (by decide +kernel))
    (fun h => h) (boundary_ne_program outside (inProgram_of_textOffset 0x16320 (by decide)))
  obtain ⟨_, src, _, _, dst⟩ := effect.writes
  have spT : stackPtr t = stackPtr initial - 384 := by
    change stackPtr t = stackPtr initial - 384
    have value : stackPtr t = stackPtr u - 8 := pushed.writes.1
    rw [value, spU, BitVec.sub_sub]
    rfl
  have dstU : u.regValue .rdi = stackPtr initial - 192 := by
    change u.regValue .rdi = rspOf s + 184 at dst
    rw [dst]
    change stackPtr s + 184 = _
    rw [sp]
    bv_omega
  have keep (r : BitVec 5) (ne : r ≠ 4) := pushed.agrees.read (n := 64) (r := r)
    (by simpa [callEffect, pushEffect_components] using ne)
  refine ⟨u, t, (keep 6 (by decide)).trans (src.trans args.prk), exec, effect.rip, spU, writable, invoked, effect, pushed, runT, keyContext env call enough runT outside pushed.rip spT
    ((keep 7 (by decide)).trans dstU) ((keep 6 (by decide)).trans (src.trans args.prk))
    ((keep 2 (by decide)).trans ((effect.agrees.read (n := 64) (r := 2)
      (by simp [prepareEffect, Effect.components])).trans args.length)) (congrArg ReturnBoundary.rip ret), spT, (keep 7 (by decide)).trans dstU, ret⟩

theorem enterKey_exact [bindings : Bindings] {initial s : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (env : MachineRamUnitStrideDecodable bindings initial)
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (enough : 32 ≤ prk.size) (run : Running initial s)
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (args : DispatchArgs initial s) (sp : stackPtr s = stackPtr initial - 376)
    (pc : s.RIP = 0x20001246) :
    ∃ u t, Advances (returnBoundary initial) 5 s u ∧ u.RIP = 0x2000125e ∧ stackPtr u = stackPtr initial - 376 ∧
      MemWritable u (pushAddr u) 8 ∧ Advances (returnBoundary initial) 1 u t ∧ (prepareEffect s).Holds s u ∧ (callEffect (fun _ => 0x20016320) 0x20001263 u).Holds u t ∧
      Running initial t ∧ Key.Context t (returnBoundary initial) prk ∧
      stackPtr t = stackPtr initial - 384 ∧ t.regValue .rdi = stackPtr initial - 192 ∧
      returnBoundary t = ⟨0x20001263, stackPtr initial - 376⟩ := by
  obtain ⟨u,t,_,post⟩ := enterKey_exact_source env call enough run outside args sp pc
  exact ⟨u,t,post⟩

theorem enterKey [bindings : Bindings] {initial s : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (env : MachineRamUnitStrideDecodable bindings initial)
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (enough : 32 ≤ prk.size) (run : Running initial s)
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (args : DispatchArgs initial s) (sp : stackPtr s = stackPtr initial - 376)
    (pc : s.RIP = 0x20001246) :
    ∃ u t, (prepareEffect s).Holds s u ∧ (callEffect (fun _ => 0x20016320) 0x20001263 u).Holds u t ∧
      Running initial t ∧ Key.Context t (returnBoundary initial) prk ∧
      stackPtr t = stackPtr initial - 384 ∧ t.regValue .rdi = stackPtr initial - 192 ∧
      returnBoundary t = ⟨0x20001263, stackPtr initial - 376⟩ := by
  obtain ⟨u,t,_,_,_,_,_,post⟩ := enterKey_exact env call enough run outside args sp pc
  exact ⟨u,t,post⟩

end Hkdf.Proofs.ExpandFromPrk
