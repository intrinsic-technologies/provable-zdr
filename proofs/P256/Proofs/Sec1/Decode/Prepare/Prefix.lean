import P256.Proofs.Sec1.Decode.Prepare.Prefix.Setup
import P256.Proofs.Sec1.Decode.Prepare.Prefix.CopySetup
import P256.Proofs.Sec1.Decode.Prepare.Prefix.Copy

set_option autoImplicit false

namespace P256.Proofs.Sec1.Decode.Prepare

open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem fill_arguments [Bindings] {initial s : RamState} {boundary : ReturnBoundary} {bytes : ByteArray}
    (pre : DecodePre initial boundary bytes) (state : Frame initial s)
    (rip : s.RIP = 0x10e522) (destination : s.regValue .rdi = initial.regValue .rdi)
    (source : s.regValue .rsi = initial.regValue .rsi)
    (count : s.regValue .rdx = BitVec.ofNat 64 bytes.size) (shape : EncodingShape bytes) :
    ∃ t, Advances boundary 12 s t ∧ Frame initial t ∧ t.RIP = 0x10e54c ∧
      t.regValue .rdi = stackPtr initial - 312#64 + BitVec.ofNat 64 bytes.size ∧ t.regValue .rsi = 0 ∧
      t.regValue .rdx = BitVec.ofNat 64 (65-bytes.size) ∧ t.regValue .r15 = initial.regValue .rdi ∧
      t.regValue .r12 = 0 ∧ t.regValue .rbx = initial.regValue .rsi ∧ t.regValue .r14 = BitVec.ofNat 64 bytes.size := by
  obtain ⟨t1,run1,ready1,_,effect1,_⟩ := setup_checked boundary pre.outerBoundary bytes.size shape.size _
    (_root_.Crypto.BlockRow.ignore setupRows).checked s
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0xe522 setupBytes
      (by decide) (by decide +kernel)) ⟨rip,count⟩
  have frame1 := state.after_registers pre ready1 effect1.agrees
    (by simp [setupEffect,Effect.components,Component.Covers])
    (by simp [setupEffect,Effect.components])
    (by simp [setupEffect,Effect.components])
    (by simp [setupEffect,Effect.components])
    (by simp [setupEffect,Effect.components])
  have w15 : t1.regValue .r15 = initial.regValue .rdi := effect1.writes.1.trans destination
  have w12 : t1.regValue .r12 = 0 := effect1.writes.2.2.1
  have wbx : t1.regValue .rbx = initial.regValue .rsi := effect1.writes.2.2.2.2.2.1.trans source
  have w14 : t1.regValue .r14 = BitVec.ofNat 64 bytes.size := effect1.writes.2.2.2.2.2.2.2.1
  have dst1 : t1.regValue .rdi = stackPtr initial - 312#64 + BitVec.ofNat 64 bytes.size := by
    have h : t1.regValue .rdi = stackPtr s + BitVec.ofNat 64 bytes.size :=
      effect1.writes.2.2.2.2.1
    rw [h,state.rsp]
    bv_omega
  exact ⟨t1,run1,frame1,effect1.rip,dst1,effect1.writes.2.2.2.2.2.2.1,effect1.writes.2.2.2.2.2.2.2.2,
    w15,w12,wbx,w14⟩

theorem copy_arguments [Bindings] {initial t2 : RamState} {boundary : ReturnBoundary} {bytes : ByteArray}
    (pre : DecodePre initial boundary bytes) (frame2 : Frame initial t2) (rip2 : t2.RIP = 0x10e552)
    (w15 : t2.regValue .r15 = initial.regValue .rdi) (w12 : t2.regValue .r12 = 0)
    (wbx : t2.regValue .rbx = initial.regValue .rsi) (w14 : t2.regValue .r14 = BitVec.ofNat 64 bytes.size)
    (padding2 : ∀ i < 65, bytes.size ≤ i → t2.external[stackPtr initial - 312#64 + BitVec.ofNat 64 i]? = some 0) :
    ∃ t, Advances boundary 3 t2 t ∧ Frame initial t ∧ t.RIP = 0x10e55b ∧
      t.regValue .rdi = stackPtr initial - 312#64 ∧ t.regValue .rsi = initial.regValue .rsi ∧
      t.regValue .rdx = BitVec.ofNat 64 bytes.size ∧ t.regValue .r15 = initial.regValue .rdi ∧
      t.regValue .r12 = 0 ∧ (∀ i < 65, bytes.size ≤ i → t.external[stackPtr initial - 312#64 + BitVec.ofNat 64 i]? = some 0) := by
  obtain ⟨t3,run3,ready3,_,effect3,_⟩ := copy_setup_checked boundary pre.outerBoundary _
    (_root_.Crypto.BlockRow.ignore copySetupRows).checked t2
    (readyToStep frame2.machine frame2.bindingsSupported)
    (programText_slice (programLoaded_codeIn frame2.loaded) 0xe552 copySetupBytes
      (by decide) (by decide +kernel)) rip2
  have frame3 := frame2.after_registers pre ready3 effect3.agrees
    (by simp [copySetupEffect,Effect.components,Component.Covers])
    (by simp [copySetupEffect,Effect.components])
    (by simp [copySetupEffect,Effect.components])
    (by simp [copySetupEffect,Effect.components])
    (by simp [copySetupEffect,Effect.components])
  have dst3 : t3.regValue .rdi = stackPtr initial - 312#64 := by
    have h : t3.regValue .rdi = stackPtr t2 := effect3.writes.1
    rw [h,frame2.rsp]
    bv_omega
  have source3 : t3.regValue .rsi = initial.regValue .rsi :=
    effect3.writes.2.1.trans wbx
  have count3 : t3.regValue .rdx = BitVec.ofNat 64 bytes.size :=
    effect3.writes.2.2.trans w14
  have output3 : t3.regValue .r15 = initial.regValue .rdi :=
    (effect3.agrees.read (n := 64) (r := 15) (by simp [copySetupEffect,Effect.components])).trans
      w15
  have zero3 : t3.regValue .r12 = 0 :=
    (effect3.agrees.read (n := 64) (r := 12) (by simp [copySetupEffect,Effect.components])).trans
      w12
  have padding3 : ∀ i < 65, bytes.size ≤ i →
      t3.external[stackPtr initial - 312#64 + BitVec.ofNat 64 i]? = some 0 := by
    rw [effect3.agrees.external (by simp [copySetupEffect,Effect.components,Component.Covers])]
    exact padding2
  exact ⟨t3,run3,frame3,effect3.rip,dst3,source3,count3,output3,zero3,padding3⟩

theorem «prefix» [Bindings] {initial s : RamState} {boundary : ReturnBoundary} {bytes : ByteArray}
    (pre : DecodePre initial boundary bytes) (state : Frame initial s)
    (rip : s.RIP = 0x10e522) (destination : s.regValue .rdi = initial.regValue .rdi)
    (source : s.regValue .rsi = initial.regValue .rsi)
    (count : s.regValue .rdx = BitVec.ofNat 64 bytes.size) (shape : EncodingShape bytes) :
    ∃ n t, Advances boundary n s t ∧ BufferReady initial t bytes := by
  obtain ⟨t1,run1,frame1,ip,dst,zero,len,w15,w12,wbx,w14⟩ := fill_arguments pre state rip destination source count shape
  obtain ⟨n2,t2,run2,frame2,rip2,saved2,padding2⟩ := fill pre frame1 shape ip dst zero len
  obtain ⟨t3,run3,frame3,rip3,dst3,source3,count3,output3,zero3,padding3⟩ :=
    copy_arguments pre frame2 rip2 ((saved2 .r15 (by simp)).trans w15) ((saved2 .r12 (by simp)).trans w12)
      ((saved2 .rbx (by simp)).trans wbx) ((saved2 .r14 (by simp)).trans w14) padding2
  obtain ⟨n4,t4,run4,ready4⟩ := copy pre frame3 shape rip3 dst3 source3 count3 output3 zero3 padding3
  exact ⟨12+n2+3+n4,t4,((run1.trans run2).trans run3).trans run4,ready4⟩

end P256.Proofs.Sec1.Decode.Prepare
