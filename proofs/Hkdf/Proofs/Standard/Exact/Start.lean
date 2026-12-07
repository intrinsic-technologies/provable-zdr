import Hkdf.Proofs.Common.ExtractCaller.Preserved
import Hkdf.Proofs.Common.ExtractCaller.EnterKey
import Hkdf.Proofs.Standard.Initialization.Pad

set_option autoImplicit false

/-! Exact-tick forms of the extract caller's state through the first pad.
The Standard chain fixes the same states with existential fuel; here each
state carries the raw tick it is reached at. -/

namespace Hkdf.Proofs.Common.ExtractCaller

open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Machine

theorem middle_exact [bindings : Bindings]
    {initial : RamState} {salt : Option ByteArray} {inputs : Array Input}
    (context : Hkdf.Proofs.Standard.Context initial salt inputs) :
    ∃ s, Advances (returnBoundary initial) 11 initial s ∧ ReadyToStep s ∧
      Hkdf.Proofs.Standard.Preserved initial s ∧ s.RIP = 0x20001445 ∧
      stackPtr s = stackPtr initial - 520 ∧
      s.regValue .rcx = initial.regValue .rcx ∧ s.regValue .r8 = initial.regValue .r8 := by
  obtain ⟨p, prologueRun, ready, running, rip, rsp, memory, frame⟩ := standard_prologue context
  have saved := saved_of_prologue memory
  have outside := (Hkdf.Proofs.Common.Machine.returnBoundary_valid
    (Hkdf.Proofs.Common.Machine.entryReady bindings context.environment context.machine
      context.call.programLoaded).ready context.call.stack context.call.returnAddress).2.2
  obtain ⟨s, spillRun, readyS, current, effect, sameRsp, endpoint, rcx, r8⟩ :=
    Spill.standard context.call running outside rsp rip
  have savedRange : (Component.mem (stackPtr initial - 48) 56).Agrees p s := by
    have pointer : rspOf p = stackPtr initial - 520 := rsp
    intro i hi
    apply effect.agrees.memory
    intro component member covered
    have changed : ∃ offset ∈ ([-424, -408, -512, -416] : List (BitVec 64)),
        component = .mem (stackPtr initial + offset) 8 := by
      simp only [Spill.standardEffect, Effect.components, List.map_cons, List.map_nil,
        Write.component, Operand.component, List.append_nil, List.cons_append,
        List.nil_append, pointer, List.mem_cons, List.not_mem_nil, or_false, Nat.reduceDiv,
        BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      all_goals try exact covered.elim
      all_goals exact ⟨_, by simp, rfl⟩
    obtain ⟨offset, offsetMember, rfl⟩ := changed
    have apart : OffsetsApart (-48) 56 offset 8 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at offsetMember
      rcases offsetMember with rfl | rfl | rfl | rfl <;> unfold OffsetsApart <;> decide +kernel
    obtain ⟨j, hj, eq⟩ := covered
    exact apart.ne (stackPtr initial) hi hj (by decide)
      (by simpa only [BitVec.sub_eq_add_neg] using eq)
  have count : p.regValue .rsi = initial.regValue .rsi :=
    frame.read (n := 64) (r := 6) (by simp [Hkdf.Proofs.Common.Encoding.Serialize.saveFrame])
  have output : p.regValue .r9 = initial.regValue .r9 :=
    frame.read (n := 64) (r := 9) (by simp [Hkdf.Proofs.Common.Encoding.Serialize.saveFrame])
  have pointers : p.regValue .rdi = initial.regValue .rdi :=
    frame.read (n := 64) (r := 7) (by simp [Hkdf.Proofs.Common.Encoding.Serialize.saveFrame])
  have lengths : p.regValue .rdx = initial.regValue .rdx :=
    frame.read (n := 64) (r := 2) (by simp [Hkdf.Proofs.Common.Encoding.Serialize.saveFrame])
  have base : rspOf p = Hkdf.Proofs.Standard.frameBase initial := rsp
  have stores := effect.writes
  change
    memLoad s.external (rspOf p + 96) 64 = p.regValue .r9 ∧
    memLoad s.external (rspOf p + 112) 64 = p.regValue .rdx ∧
    memLoad s.external (rspOf p + 8) 64 = p.regValue .rsi ∧
    memLoad s.external (rspOf p + 104) 64 = p.regValue .rdi at stores
  rw [base, count, output, pointers, lengths] at stores
  have preserved : Hkdf.Proofs.Standard.Preserved initial s :=
    ⟨⟨current, saved.of_agrees savedRange⟩, sameRsp.trans base,
      stores.2.2.1, stores.1, stores.2.2.2, stores.2.1⟩
  exact ⟨s, prologueRun.trans spillRun, readyS, preserved, endpoint, sameRsp.trans rsp,
    rcx.trans (frame.read (n := 64) (r := 1)
      (by simp [Hkdf.Proofs.Common.Encoding.Serialize.saveFrame])),
    r8.trans (frame.read (n := 64) (r := 8)
      (by simp [Hkdf.Proofs.Common.Encoding.Serialize.saveFrame]))⟩


open Hkdf.Proofs.Common CallFrame in
/-- The spilled arguments and the saved registers survive the key helper call
and its return-path pad setup. -/
theorem preserved_after_key [bindings : Bindings]
    {initial s k t : RamState} {salt : Option ByteArray} {inputs : Array Input}
    (ctx : Standard.Context initial salt inputs) (preserved : Standard.Preserved initial s)
    (before : MemoryWriteFrame s k
      #v[(⟨(stackPtr initial - BitVec.ofNat 64 (EnterKey.layout false).inputOffset).toNat, 32⟩ : MemoryRegion),
        (⟨(stackPtr initial - BitVec.ofNat 64 (EnterKey.layout false).stackOffset).toNat, 8⟩ : MemoryRegion)])
    (keyRsp : stackPtr k = stackPtr initial - 528) (output : k.regValue .rdi = stackPtr initial - 400)
    (after : MemoryWriteFrame k t #v[registerRegion k .rdi 64, Stack.region k 720])
    (final : Running initial (returnBoundary initial)
      #v[Stack.region initial hkdfSha256Extract.minStackBytes] t)
    (rspT : t.regValue .rsp = stackPtr initial - 520) : Standard.Preserved initial t := by
  have bounds := Standard.stack_bounds ctx
  have observed (offset size : Nat) (low : offset ≤ 520)
      (high : size ≤ offset + 8) (side : offset ≤ 48 ∨ 400 + size ≤ offset) :
      (Component.mem (stackPtr initial - BitVec.ofNat 64 offset) size).Agrees s t := by
    have address := Hkdf.Proofs.Common.CallFrame.stack_sub_toNat ctx.call.stack (offset := offset) (by change offset ≤ 1792; omega)
    have bounded : (stackPtr initial - BitVec.ofNat 64 offset).toNat + size ≤ 2^64 := by
      rw [address]
      omega
    have first : (Component.mem (stackPtr initial - BitVec.ofNat 64 offset) size).Agrees s k := by
      apply frame_agrees_of_disjoint before bounded
      intro region member a ha hb
      have query : (stackPtr initial).toNat - offset ≤ a ∧
          a < (stackPtr initial).toNat - offset + size := by
        simpa only [MemoryRegion.Contains, address] using ha
      have cases : region = (⟨(stackPtr initial - (224 : BitVec 64)).toNat, 32⟩ : MemoryRegion) ∨
          region = (⟨(stackPtr initial - (528 : BitVec 64)).toNat, 8⟩ : MemoryRegion) := by
        simpa [EnterKey.layout, KeyContext.standardLayout] using member
      rcases cases with rfl | rfl
      · have zeroAddress := Hkdf.Proofs.Common.CallFrame.stack_sub_toNat ctx.call.stack (offset := 224) (by decide)
        change (stackPtr initial - (224 : BitVec 64)).toNat ≤ a ∧ a < (stackPtr initial - (224 : BitVec 64)).toNat + 32 at hb
        have converted : (stackPtr initial - (224 : BitVec 64)).toNat =
            (stackPtr initial).toNat - 224 := zeroAddress
        rw [converted] at hb
        rcases side with side | side <;> omega
      · have slotAddress := Hkdf.Proofs.Common.CallFrame.stack_sub_toNat ctx.call.stack (offset := 528) (by decide)
        change (stackPtr initial - (528 : BitVec 64)).toNat ≤ a ∧ a < (stackPtr initial - (528 : BitVec 64)).toNat + 8 at hb
        have converted : (stackPtr initial - (528 : BitVec 64)).toNat =
            (stackPtr initial).toNat - 528 := slotAddress
        rw [converted] at hb
        omega
    have second : (Component.mem (stackPtr initial - BitVec.ofNat 64 offset) size).Agrees k t := by
      apply frame_agrees_of_disjoint after bounded
      apply stack_layout_disjoint ctx.call.stack KeyContext.standardLayout keyRsp output
      · rcases side with side | side
        · exact Or.inl (by change offset + 64 ≤ 400; omega)
        · exact Or.inr side
      · change offset + 8 ≤ 528
        omega
    exact first.trans second
  have saved := observed 48 56 (by decide) (by decide) (Or.inl (by decide))
  have persistent : ∀ offset ∈ ([8, 96, 104, 112] : List Nat),
      (Component.mem (Standard.frameBase initial + BitVec.ofNat 64 offset) 8).Agrees s t := by
    intro offset member
    have bound : offset ≤ 112 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    have offsetLow : 8 ≤ offset := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      omega
    have equal : Standard.frameBase initial + BitVec.ofNat 64 offset =
        stackPtr initial - BitVec.ofNat 64 (520 - offset) := by
      have e := Standard.stack_address preserved.rsp (offset := offset) (by omega)
      simpa only [show rspOf s = Standard.frameBase initial from preserved.rsp] using e
    rw [equal]
    exact observed (520 - offset) 8 (by omega) (by omega) (Or.inr (by omega))
  exact preserved.of_observations final saved persistent rspT

open Hkdf.Proofs.Common CallFrame in
/-- The 112 pad iterations from an exact pad entry reach the inner hash setup. -/
theorem inner_after_pad [bindings : Bindings]
    {initial t : RamState} {salt : Option ByteArray} {inputs : Array Input}
    (ctx : Standard.Context initial salt inputs) (ready : ReadyToStep t)
    (preserved : Standard.Preserved initial t)
    (pre : Pad.Pre .v1014a0 (returnBoundary initial) t (stackPtr initial - 400)
      (HMAC.keyBlock (Standard.saltKey salt))) :
    ∃ u, Advances (returnBoundary initial) 112 t u ∧ ReadyToStep u ∧
      Standard.Preserved initial u ∧ u.RIP = 0x200014be ∧
      (⟨(Standard.hmacBase initial).toNat, 64⟩ : MemoryRegion).HasBytes u.external
        (HMAC.xorPad (HMAC.keyBlock (Standard.saltKey salt)) 0x36) := by
  obtain ⟨u, loop, readyU, ripU, _, frame, stored⟩ := Pad.contract_exact pre ready pre.outside
  have writes : WritesWithin (Pad.components (stackPtr initial - 400))
      #v[Stack.region initial hkdfSha256Extract.minStackBytes] := by
    intro c hc a ha
    simp only [Pad.components, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ha.elim
    · exact ha.elim
    · exact ⟨Stack.region initial hkdfSha256Extract.minStackBytes, by simp,
        Hkdf.Proofs.Common.Machine.stackRegion_contains_sub ctx.call.stack.2.2.1
          (by decide +kernel) (by decide) ha⟩
    · exact ha.elim
  have current := preserved.toRunning.of_agrees loop readyU frame writes (by
    intro region member a contained inside
    have equal : region = Stack.region initial hkdfSha256Extract.minStackBytes := by
      simpa using member
    subst region
    exact (ctx.call.stackSeparation.2 _ (by simp)).2 a contained (.inl inside))
    (by simp [Pad.components])
  have pointer : Standard.hmacBase initial = stackPtr initial - 400 := by
    change stackPtr initial - 520 + 120 = stackPtr initial - 400
    bv_omega
  have bufferFrame : MemoryWriteFrame t u
      #v[(⟨(Standard.hmacBase initial).toNat, 64⟩ : MemoryRegion)] := by
    rw [pointer]
    exact frame.memoryWriteFrame (Pad.writesWithin pre.writable.readable.low)
  have rspU : u.regValue .rsp = Standard.frameBase initial :=
    (frame.read (n := 64) (r := 4) (by simp [Pad.components])).trans preserved.rsp
  refine ⟨u, loop, readyU, preserved.of_buffer_frame current bufferFrame rspU, ripU, ?_⟩
  rw [pointer]
  exact stored

end Hkdf.Proofs.Common.ExtractCaller
