import Hkdf.Proofs.Standard.Traced.Update.WithShort

set_option autoImplicit false

namespace Hkdf.Proofs.Standard.Update

open Hkdf.Spec Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.Field (AdvanceTriple)
open Hkdf.Proofs.Common.Instructions.MemoryAlu
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Standard.Initialization
open Hkdf.Proofs.Common.SHA256 Hkdf.Proofs.Program

theorem select_blocks_with [Bindings] {initial s : RamState} {salt : Option ByteArray} {inputs : Array Input}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (outside : ¬ InProgram (returnBoundary initial).rip) (empty : Bool)
    (rip : s.RIP = if empty then 0x20001719 else 0x200016b9)
    (rsp : stackPtr s = frameBase initial)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      t.RIP = (if (s.regValue .rbp).toNat / 64 = 0 then 0x200016da else 0x200016c2) ∧
      t.regValue .rdx = BitVec.ofNat 64 ((s.regValue .rbp).toNat / 64) ∧
      AgreesExcept [.reg 2, .flags, .rip] s t := by
  let pc : BitVec 64 := if empty then 0x20001719 else 0x200016b9
  obtain ⟨u, first, readyU, moved⟩ :=
    (mov_r64_r64_effect_step pc 0x48 0xea (by simp [RexWPrefix]) rfl).advances ready
      (by cases empty
          · exact programText_slice (programLoaded_codeIn loaded) 0x16b9 _
              (by decide) (by decide +kernel)
          · exact programText_slice (programLoaded_codeIn loaded) 0x1719 _
              (by decide) (by decide +kernel)) rip
      (by cases empty
          · exact boundary_ne_program outside (inProgram_of_textOffset 0x16bc (by decide))
          · exact boundary_ne_program outside (inProgram_of_textOffset 0x171c (by decide)))
  have frame1 : AgreesExcept [.reg 2, .rip] s u := moved.agrees
  have rdx : u.regValue .rdx = s.regValue .rbp := moved.writes
  have codeU := frame1.codeIn (by simp [Component.Covers]) (programLoaded_codeIn loaded)
  obtain ⟨v, second, readyV, shifted⟩ :=
    (shr_r64_imm8_effect_step (pc + 3) 0x48 0xea 6
      (by simp [RexWPrefix]) rfl rfl).advances readyU
      (by cases empty
          · exact programText_slice codeU 0x16bc _ (by decide) (by decide +kernel)
          · exact programText_slice codeU 0x171c _ (by decide) (by decide +kernel)) moved.rip
      (by cases empty
          · exact boundary_ne_program outside (inProgram_of_textOffset 0x16c0 (by decide))
          · exact boundary_ne_program outside (inProgram_of_textOffset 0x1720 (by decide)))
  have frame2 : AgreesExcept [.reg 2, .flags, .rip] u v := shifted.agrees
  have count : v.regValue .rdx = BitVec.ofNat 64 ((s.regValue .rbp).toNat / 64) := by
    have value := shifted.writes
    change v.regValue .rdx = u.regValue .rdx >>> 6 at value
    rw [rdx, Hkdf.Proofs.Wrapper.Absorb.block_count] at value
    exact value
  have zf : (StatusFlags.ofRFLAGS v.RFLAGS).ZF =
      decide ((s.regValue .rbp).toNat / 64 = 0) := by
    rw [shifted.flags.2.2.2.1]
    change (u.regValue .rdx >>> 6 == 0) = _
    rw [rdx, Hkdf.Proofs.Wrapper.Absorb.block_count]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have hn := congrArg BitVec.toNat h
      have bound := BitVec.isLt (s.regValue .rbp)
      change ((s.regValue .rbp).toNat / 64) % 2^64 = 0 at hn
      omega
    · intro h
      rw [h]
      rfl
  have codeV := frame2.codeIn (by simp [Component.Covers]) codeU
  obtain ⟨w, step, readyW, jumped⟩ := jcc_rel8_effect_step (pc + 7)
    (if empty then 5 else 4) (if empty then 0xa0 else 0x18) v readyV
    (by cases empty
        · exact programText_slice codeV 0x16c0 _ (by decide) (by decide +kernel)
        · exact programText_slice codeV 0x1720 _ (by decide) (by decide +kernel))
    ⟨shifted.rip.trans (by cases empty <;> rfl),
      by cases empty <;> exact fun _ ↦ by crypto_decide_ram⟩
  have target : w.RIP = if (s.regValue .rbp).toNat / 64 = 0
      then (if empty then 0x20001722 else 0x200016da) else 0x200016c2 := by
    have destination : branchTarget (pc + 7) 2
        (BitVec.signExtend 64 (if empty then (0xa0 : BitVec 8) else 0x18)) =
        (if empty then 0x200016c2 else 0x200016da) := by
      cases empty <;> decide +kernel
    have fallthrough : pc + 7 + BitVec.ofNat 64 2 =
        (if empty then 0x20001722 else 0x200016c2) := by
      cases empty <;> decide +kernel
    rw [jumped.rip]
    change (if condHolds (if empty then 5 else 4) (StatusFlags.ofRFLAGS v.RFLAGS)
      then branchTarget (pc + 7) 2
        (BitVec.signExtend 64 (if empty then (0xa0 : BitVec 8) else 0x18))
      else pc + 7 + BitVec.ofNat 64 2) = _
    rw [destination, fallthrough]
    cases empty
    · change (if (StatusFlags.ofRFLAGS v.RFLAGS).ZF then 0x200016da else 0x200016c2) = _
      rw [zf]
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    · change (if !(StatusFlags.ofRFLAGS v.RFLAGS).ZF then 0x200016c2 else 0x20001722) = _
      rw [zf]
      by_cases zero : (s.regValue .rbp).toNat / 64 = 0 <;> simp only [zero,
        decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte]
  have landed : w.RIP = 0x200016c2 ∨ w.RIP = 0x200016da ∨ w.RIP = 0x20001722 := by
    rw [target]
    by_cases zero : (s.regValue .rbp).toNat / 64 = 0
    · cases empty
      · exact .inr (.inl (by simp only [zero, ↓reduceIte, Bool.false_eq_true]))
      · exact .inr (.inr (by simp only [zero, ↓reduceIte]))
    · exact .inl (by simp only [zero, ↓reduceIte])
  have third : Advances (returnBoundary initial) 1 v w := by
    apply Advances.of_step step
    left
    rw [target]
    split
    · cases empty
      · exact boundary_ne_program outside (inProgram_of_textOffset 0x16da (by decide))
      · exact boundary_ne_program outside (inProgram_of_textOffset 0x1722 (by decide))
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x16c2 (by decide))
  have fullFrame : AgreesExcept [.reg 2, .flags, .rip] s w :=
    ((frame1.trans frame2).trans jumped.agrees).mono (by
      simp [jccEffect, branchEffect_components])
  have countW : w.regValue .rdx = BitVec.ofNat 64 ((s.regValue .rbp).toNat / 64) :=
    (jumped.agrees.read (n := 64) (r := 2) (by simp [jccEffect])).trans count
  by_cases skip : empty = true ∧ (s.regValue .rbp).toNat / 64 = 0
  · obtain ⟨isEmpty, zero⟩ := skip
    have ripW : w.RIP = 0x20001722 := by simpa only [zero, isEmpty, ↓reduceIte] using target
    have codeW := fullFrame.codeIn (by simp [Component.Covers]) (programLoaded_codeIn loaded)
    obtain ⟨t, fourth, readyT, jump⟩ :=
      (jmp_rel8_effect_step 0x20001722 0xb6 (by decide)).advances readyW
        (programText_slice codeW 0x1722 _ (by decide) (by decide +kernel)) ripW
        (boundary_ne_program outside (inProgram_of_textOffset 0x16da (by decide)))
    have rspW : stackPtr w = frameBase initial := (fullFrame.read (n := 64) (r := 4) (by simp)).trans rsp
    refine ⟨4, t, (first.trans second).trans (third.trans fourth),
      hooks.jump (hooks.select (empty := empty) sel rsp rip (first.trans (second.trans third)) landed) rspW (.inr ripW) fourth
        (fun _ => (show t.RIP = 0x200016da from jump.rip)),
      readyT, ?_, ?_, ?_⟩
    · simpa only [zero, ↓reduceIte] using (show t.RIP = 0x200016da from jump.rip)
    · exact (jump.agrees.read (n := 64) (r := 2) (by simp [jmpEffect, Effect.components])).trans countW
    · exact (fullFrame.trans jump.agrees).mono (by simp [jmpEffect, Effect.components])
  · refine ⟨3, w, first.trans (second.trans third), hooks.select (empty := empty) sel rsp rip (first.trans (second.trans third)) landed,
      readyW, ?_, countW, fullFrame⟩
    rw [target]
    by_cases zero : (s.regValue .rbp).toNat / 64 = 0
    · have notEmpty : empty = false := by cases empty <;> simp_all
      simp only [zero, notEmpty, Bool.false_eq_true, ↓reduceIte]
    · simp only [zero, ↓reduceIte]

theorem compress_buffer_with [Bindings] {initial s : RamState} {salt : Option ByteArray}
    {inputs : Array Input} {hash : Array UInt32} {block : ByteArray}
    (ctx : Context initial salt inputs) (state : Preserved initial s)
    (ready : ReadyToStep s) (rip : s.RIP = 0x200016a9)
    (output : s.regValue .rdi = stackPtr initial - BitVec.ofNat 64 336)
    (source : s.regValue .rsi = stackPtr initial - BitVec.ofNat 64 400)
    (count : s.regValue .rdx = BitVec.ofNat 64 1)
    (words : HashStateAt s (stackPtr initial - BitVec.ofNat 64 336) hash)
    (bytes : (⟨(stackPtr initial - BitVec.ofNat 64 400).toNat, 64⟩ : MemoryRegion).HasBytes
      s.external block)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      Preserved initial t ∧ t.RIP = 0x200016ae ∧
      HashStateAt t (stackPtr initial - BitVec.ofNat 64 336) (compressBlocks hash block) ∧
      Hkdf.Proofs.Program.PreservesABI s t ∧
      MemoryWriteFrame s t (innerWriteRegions initial 32 336) := by
  obtain ⟨u, callRun, readyU, runningU, callEffect, callFrame, rspU, retU⟩ :=
    hash_call ctx state ready rip (call_rel32_effect_step 0x200016a9 0x7f12 (by decide))
      (programText_slice (programLoaded_codeIn state.loaded) 0x16a9 _
        (by decide) (by decide +kernel))
      (stack_codeApart ctx (codeOffset := 0x16a9) (by decide) (by decide) (by decide))
  have outputU : u.regValue .rdi = stackPtr initial - BitVec.ofNat 64 336 :=
    (callEffect.agrees.read (n := 64) (r := 7)
      (by simp [X86Proofs.callEffect, pushEffect_components])).trans output
  have sourceU : u.regValue .rsi = stackPtr initial - BitVec.ofNat 64 400 :=
    (callEffect.agrees.read (n := 64) (r := 6)
      (by simp [X86Proofs.callEffect, pushEffect_components])).trans source
  have countU : u.regValue .rdx = BitVec.ofNat 64 1 :=
    (callEffect.agrees.read (n := 64) (r := 2)
      (by simp [X86Proofs.callEffect, pushEffect_components])).trans count
  have wordsU := Hkdf.Proofs.Wrapper.hashState_of_bytes words
    (inner_frame_agrees ctx callFrame (offset := 336) (len := 32)
      (by decide) (by decide) (by decide) (by decide))
  have bytesU := inner_hasBytes_of_frame ctx callFrame (offset := 400) (len := 64)
    (by decide) (by decide) (by decide) (by decide) bytes
  have pre := hash_compression_pre ctx (by decide) (by decide) runningU callEffect.rip
    rspU outputU sourceU (by rw [retU]; exact inProgram_of_textOffset 0x16ae (by decide))
    countU bytesU wordsU
  have pushedS : pushAddr s = stackPtr initial - 528 := by
    change stackPtr s - 8 = _
    rw [show stackPtr s = frameBase initial from state.rsp]
    change stackPtr initial - BitVec.ofNat 64 520 - BitVec.ofNat 64 8 = _
    rw [BitVec.sub_sub]
    rfl
  have writableS : MemWritable s (pushAddr s) 8 := by
    rw [pushedS]
    exact CallFrame.stack_writable8 ctx.call.stack (ctx.call.stackSeparation.2 _ (by simp)).2
      state.allocated (by decide) (by decide)
  obtain ⟨t, picked, result⟩ := hooks.compressBuffer sel state rip writableS pushedS callRun rspU outputU sourceU pre
  have resultFrame := hash_compression_frame ctx (by decide) rspU outputU result.frame
  have frame := memoryWriteFrame_trans (hash_zero_frame callFrame) resultFrame
  have runningT := runningU.of_callee result.toCalleeResult
    (by intro region member a contains
        exact ⟨Stack.region initial hkdfSha256Extract.minStackBytes, by simp,
          stack_layout_within ctx.call.stack (hashCallLayout 336 (by decide))
            rspU outputU region member a contains⟩)
  have rspT : t.regValue .rsp = frameBase initial := by rw [result.rsp, retU]
  have preserved := inner_preserved_of_frame ctx state runningT frame rspT
  obtain ⟨fuel, execution⟩ := result.execution
  refine ⟨1+fuel, t, callRun.trans execution, picked, supportedMachine_readyToStep result.machine,
    preserved, ?_, ?_, (CallFrame.call_result pre.toCalleePre callEffect
      result.toCalleeResult state.directionFlag).2, frame⟩
  · rw [result.rip, retU]
    rfl
  · simpa only [outputU] using result.hashWords

set_option maxHeartbeats 1200000 in
theorem long_to_bulk_with [Bindings] {initial s : RamState} {salt : Option ByteArray}
    {inputs : Array Input} {index : Nat}
    (ctx : Context initial salt inputs) (ready : ReadyToStep s)
    (state : PreparedInput initial s salt inputs index false)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t consumed direct, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      BulkInput initial t salt inputs ⟨index, state.remaining⟩ consumed direct := by
  let i : Fin inputs.size := ⟨index, state.remaining⟩
  let previous := prefixConcatenation inputs index
  let bytes := inputs[i].bytes
  let prior := HMAC.xorPad (HMAC.keyBlock (saltKey salt)) 0x36 ++ previous
  let position := previous.size % 64
  let capacity := 64-position
  have priorPosition : prior.size % 64 = position := by
    dsimp only [prior]
    rw [ByteArray.size_append, HMAC.xorPad_keyBlock_size]
    omega
  have positionBound : position < 64 := Nat.mod_lt _ (by decide)
  have enough : capacity ≤ bytes.size := state.branch
  have counts := Hkdf.Proofs.Wrapper.Absorb.filled_prefix_counts prior bytes
    (by simpa only [priorPosition] using enough)
  have extent : position+capacity ≤ 64 := by dsimp only [capacity]; omega
  have address (offset : Nat) (bound : offset ≤ 520) :
      frameBase initial + BitVec.ofNat 64 offset =
        stackPtr initial - BitVec.ofNat 64 (520-offset) := by
    have addr := stack_address state.rsp (offset := offset) bound
    rw [show rspOf s = frameBase initial from state.rsp] at addr
    exact addr
  have hmacAddress : hmacBase initial = stackPtr initial - BitVec.ofNat 64 400 :=
    address 120 (by decide)
  obtain ⟨d, dispatchRun, readyD, target, dispatchFrame⟩ := tail_dispatch ready state.loaded
    (returnBoundary_valid ctx).2.2 state.rip
  have selD := hooks.tailDispatch sel state.toPreserved state.rip dispatchRun
  have bufferedD := buffered_of_noMem ctx state.toBuffered dispatchRun readyD dispatchFrame
    (by simp [Component.Covers]) (by simp) (by simp)
  have sameD (r : BitVec 5) : (Operand.reg r : Operand 64).read d =
      (Operand.reg r : Operand 64).read s := dispatchFrame.read (by simp)
  by_cases zero : position = 0
  · have zeroRegister : s.regValue .r15 = 0 := by rw [state.tail]; exact congrArg _ zero
    have ripD : d.RIP = 0x20001716 := by simpa only [zeroRegister, ↓reduceIte] using target
    obtain ⟨t, movedRun, readyT, moved⟩ :=
      (mov_r64_r64_effect_step 0x20001716 0x48 0xdd (by simp [RexWPrefix]) rfl).advances readyD
        (programText_slice (programLoaded_codeIn bufferedD.loaded) 0x1716 _
          (by decide) (by decide +kernel)) ripD
        (boundary_ne_program (returnBoundary_valid ctx).2.2
          (inProgram_of_textOffset 0x1719 (by decide)))
    have movedFrame : AgreesExcept [.reg 5, .rip] d t := moved.agrees
    have bufferedT := buffered_of_noMem ctx bufferedD movedRun readyT movedFrame
      (by simp [Component.Covers]) (by simp) (by simp)
    refine ⟨3, t, 0, true, dispatchRun.trans movedRun, hooks.moved selD bufferedD.toPreserved ripD movedRun, readyT, ?_⟩
    refine ⟨?_, Nat.zero_le _, ?_, moved.rip, ?_, ?_, ?_, ?_⟩
    · simpa only [ByteArray.extract_same, ByteArray.append_empty] using bufferedT
    · simpa only [ByteArray.extract_same, ByteArray.append_empty] using zero
    · exact ((movedFrame.read (n := 64) (r := 13) (by simp)).trans
        ((sameD 13).trans state.pointer)).trans (BitVec.add_zero inputs[i].address).symm
    · have word : t.regValue .rbp = d.regValue .rbx := moved.writes
      simpa only [Nat.sub_zero, i, Fin.getElem_fin] using word.trans ((sameD 3).trans state.length)
    · exact (movedFrame.read (n := 64) (r := 14) (by simp)).trans
        ((sameD 14).trans state.indexRegister)
    · exact (movedFrame.read (n := 64) (r := 12) (by simp)).trans
        ((sameD 12).trans state.copyRegister)
  · have nonzeroRegister : s.regValue .r15 ≠ 0 := by
      intro h
      have hn := congrArg BitVec.toNat (state.tail.symm.trans h)
      change position % 2^64 = 0 at hn
      rw [Nat.mod_eq_of_lt (by omega : position < 2^64)] at hn
      exact zero hn
    have ripD : d.RIP = 0x2000167d := by simpa only [nonzeroRegister, ↓reduceIte] using target
    obtain ⟨a, setupRun, readyA, _, setup, _⟩ := fill_setup_checked (returnBoundary initial)
      (returnBoundary_valid ctx).2.2 _ (_root_.Crypto.BlockRow.ignore fill_setupRows).checked d readyD
      (fill_code bufferedD.loaded) ripD
    have selA := hooks.fillSetup selD bufferedD.toPreserved ripD setupRun
    have setupFrame : AgreesExcept [.reg 3, .reg 7, .reg 6, .flags, .rip] d a := setup.agrees
    have bufferedA := buffered_of_noMem ctx bufferedD setupRun readyA setupFrame
      (by simp [Component.Covers]) (by simp) (by simp)
    have destination : a.regValue .rdi = hmacBase initial + BitVec.ofNat 64 position := by
      have word : a.regValue .rdi = rspOf d + d.regValue .r15 + 120 := setup.writes.2.1
      have tailD : d.regValue .r15 = BitVec.ofNat 64 position :=
        (sameD 15).trans state.tail
      rw [word, tailD]
      change d.regValue .rsp + BitVec.ofNat 64 position + 120 = _
      rw [bufferedD.rsp, hmacBase]
      bv_omega
    have source : a.regValue .rsi = inputs[i].address + BitVec.ofNat 64 0 :=
      (setup.writes.2.2.trans ((sameD 13).trans state.pointer)).trans
        (BitVec.add_zero inputs[i].address).symm
    have length : a.regValue .rdx = BitVec.ofNat 64 capacity :=
      (setupFrame.read (n := 64) (r := 2) (by simp)).trans ((sameD 2).trans state.capacity)
    have copyRegister : a.regValue .r12 = 0x2000dd60 :=
      (setupFrame.read (n := 64) (r := 12) (by simp)).trans ((sameD 12).trans state.copyRegister)
    obtain ⟨copyFuel, c, copyRun, selC, readyC, preservedC, ripC, abiC, frameC, copied⟩ :=
      Short.copy_with ctx bufferedA.toPreserved .fill i (sourceOffset := 0) (position := position)
        (count := capacity) (by simpa only [Nat.zero_add, bytes] using enough) extent
        setup.rip destination source length copyRegister selected hooks selA
    have copiedSame (offset len : Nat) (bound : offset+len ≤ 144)
        (apart : offset+len ≤ position ∨ position+capacity ≤ offset) :
        (Component.mem (hmacBase initial + BitVec.ofNat 64 offset) len).Agrees a c := by
      have query := Short.copy_observation ctx frameC (offset := 400-offset) (len := len)
        extent (by omega) (by omega) (by rcases apart with h | h <;> omega)
      have addr : hmacBase initial + BitVec.ofNat 64 offset =
          stackPtr initial - BitVec.ofNat 64 (400-offset) := by
        change frameBase initial + BitVec.ofNat 64 120 + BitVec.ofNat 64 offset = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, address (120+offset) (by omega)]
        congr 2
        omega
      rw [addr]
      exact query
    have front : (⟨(hmacBase initial).toNat, (remainderBytes prior).size⟩ : MemoryRegion).HasBytes
        c.external (remainderBytes prior) := by
      refine ⟨rfl, ?_⟩
      intro j
      have hj : j.val < position := by simpa only [remainderBytes_size, priorPosition] using j.isLt
      have old := bufferedA.hmac.inner.tail.2 j
      have same := copiedSame 0 position (by omega) (.inl (by omega)) j.val hj
      simp only [BitVec.add_zero, Crypto.Compat.physical_read_ram] at same
      change c.external[BitVec.ofNat 64 ((hmacBase initial).toNat + j.val)]? = _
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, same]
      simpa only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, prior, remainderBytes]
        using old
    have back : (⟨(hmacBase initial + BitVec.ofNat 64 (remainderBytes prior).size).toNat,
        (bytes.extract 0 capacity).size⟩ : MemoryRegion).HasBytes c.external
        (bytes.extract 0 capacity) := by
      have sized : (bytes.extract 0 capacity).size = capacity := by
        rw [ByteArray.size_extract]; omega
      simpa only [remainderBytes_size, priorPosition, sized, Nat.zero_add, bytes] using copied
    have fullBytes := Hkdf.Proofs.Wrapper.Absorb.hasBytes_append front back
    have fullSize := Hkdf.Proofs.Wrapper.Absorb.filledBlock_size prior bytes
      (by simpa only [priorPosition] using enough)
    have blockC : (⟨(stackPtr initial - BitVec.ofNat 64 400).toNat, 64⟩ : MemoryRegion).HasBytes
        c.external (Hkdf.Proofs.Wrapper.Absorb.filledBlock prior bytes) := by
      change (⟨(hmacBase initial).toNat, _⟩ : MemoryRegion).HasBytes _ _ at fullBytes
      have sized : (remainderBytes prior ++ bytes.extract 0 capacity).size = 64 := by
        simpa only [Hkdf.Proofs.Wrapper.Absorb.filledBlock, priorPosition] using fullSize
      simpa only [Hkdf.Proofs.Wrapper.Absorb.filledBlock, priorPosition, hmacAddress, sized]
        using fullBytes
    have hashC := Hkdf.Proofs.Wrapper.hashState_of_bytes bufferedA.hmac.inner.hashWords
      (copiedSame 64 32 (by decide) (.inr (by omega)))
    have blocksC : X86.Machine.loadBytes c.external (hmacBase initial+96) 8 =
        .ok (BitVec.ofNat 64 (prior.size/64)) :=
      (CallFrame.agrees_loadBytes (copiedSame 96 8 (by decide) (.inr (by omega)))).trans
        bufferedA.hmac.inner.blocks
    have outerHashC := Hkdf.Proofs.Wrapper.hashState_of_bytes bufferedA.hmac.outerHash
      (copiedSame 104 32 (by decide) (.inr (by omega)))
    have outerBlocksC : X86.Machine.loadBytes c.external (hmacBase initial+136) 8 = .ok 1 :=
      (CallFrame.agrees_loadBytes (copiedSame 136 8 (by decide) (.inr (by omega)))).trans
        bufferedA.hmac.outerBlocks
    have rbxC : c.regValue .rbx = inputs[i].address + BitVec.ofNat 64 capacity := by
      have word : a.regValue .rbx = d.regValue .rdx + d.regValue .r13 := setup.writes.1
      have capD : d.regValue .rdx = BitVec.ofNat 64 capacity := (sameD 2).trans state.capacity
      have ptrD : d.regValue .r13 = inputs[i].address := (sameD 13).trans state.pointer
      rw [abiC.1 .rbx (by simp), word, capD, ptrD, BitVec.add_comm]
    have rbpC : c.regValue .rbp = BitVec.ofNat 64 (bytes.size-capacity) := by
      have word := (abiC.1 .rbp (by simp)).trans
        ((setupFrame.read (n := 64) (r := 5) (by simp)).trans ((sameD 5).trans state.rest))
      exact word.trans (BitVec.ofNat_sub_ofNat_of_le _ _ (by
        have := extract_input_bound ctx.call i; omega) enough)
    have indexC : c.regValue .r14 = BitVec.ofNat 64 index :=
      (abiC.1 .r14 (by simp)).trans
        ((setupFrame.read (n := 64) (r := 14) (by simp)).trans
          ((sameD 14).trans state.indexRegister))
    have copyC : c.regValue .r12 = 0x2000dd60 := (abiC.1 .r12 (by simp)).trans copyRegister
    have preCount : c.RIP = 0x2000168f ∧ MemWritable c (rspOf c+216) 8 ∧
        RangeApart (rspOf c+216) 8 0x2000168f 26 := by
      refine ⟨ripC.trans (by decide +kernel), ?_, ?_⟩
      · change MemWritable c (rspOf c + BitVec.ofNat 64 216) 8
        rw [stack_address preservedC.rsp (offset := 216) (by decide)]
        exact CallFrame.stack_writable8 ctx.call.stack
          (ctx.call.stackSeparation.2 _ (by simp)).2 preservedC.allocated (by decide) (by decide)
      · change RangeApart (rspOf c + BitVec.ofNat 64 216) 8 0x2000168f 26
        rw [stack_address preservedC.rsp (offset := 216) (by decide)]
        exact stack_codeApart ctx (codeOffset := 0x168f) (by decide) (by decide) (by decide)
    obtain ⟨e, countRun, readyE, _, countEffect, _⟩ :=
      fill_count_setup_checked (returnBoundary initial) (returnBoundary_valid ctx).2.2 _
        (_root_.Crypto.BlockRow.ignore fill_count_setupRows).checked c readyC
        (programText_slice (programLoaded_codeIn preservedC.loaded) 0x168f fillCountBytes
          (by decide) (by decide +kernel)) preCount
    have countWrites : WritesWithin (fillCountEffect c).components
        (innerWriteRegions initial 8 304) := by
      intro component member a cover
      simp only [fillCountEffect, Effect.components, List.map_cons, List.map_nil, Write.component,
        Operand.component, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        or_assoc] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact cover.elim
      exact ⟨⟨(stackPtr initial - BitVec.ofNat 64 304).toNat, 8⟩,
        by simp [innerWriteRegions],
        hash_output_memory ctx preservedC (by decide) (by decide) (by decide) cover⟩
    obtain ⟨preservedE, countFrame⟩ := effect_preserved ctx preservedC countRun readyE countEffect
      countWrites (by decide)
      (by simp [fillCountEffect, Effect.components, Write.component, Operand.component])
      (by simp [fillCountEffect, Effect.components, Write.component, Operand.component])
    have storesE := countEffect.writes
    simp only [fillCountEffect, Write.AllHold] at storesE
    have outputE : e.regValue .rdi = stackPtr initial - BitVec.ofNat 64 336 := by
      have value : e.regValue .rdi = rspOf c + BitVec.ofNat 64 184 := storesE.2.2.1
      rw [stack_address preservedC.rsp (offset := 184) (by decide)] at value
      exact value
    have sourceE : e.regValue .rsi = stackPtr initial - BitVec.ofNat 64 400 := by
      have value : e.regValue .rsi = rspOf c + BitVec.ofNat 64 120 := storesE.2.2.2
      rw [stack_address preservedC.rsp (offset := 120) (by decide)] at value
      exact value
    have countE : e.regValue .rdx = BitVec.ofNat 64 1 := storesE.2.1
    have blockE := inner_hasBytes_of_frame ctx countFrame (offset := 400) (len := 64)
      (by decide) (by decide) (by decide) (by decide) blockC
    have hashAddress : hmacBase initial + BitVec.ofNat 64 64 =
        stackPtr initial - BitVec.ofNat 64 336 := by
      change frameBase initial + BitVec.ofNat 64 120 + BitVec.ofNat 64 64 = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, address 184 (by decide)]
    have countAddress : hmacBase initial + BitVec.ofNat 64 96 =
        stackPtr initial - BitVec.ofNat 64 304 := by
      change frameBase initial + BitVec.ofNat 64 120 + BitVec.ofNat 64 96 = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, address 216 (by decide)]
    rw [hashAddress] at hashC
    have hashE := Hkdf.Proofs.Wrapper.hashState_of_bytes hashC
      (inner_frame_agrees ctx countFrame (offset := 336) (len := 32)
        (by decide) (by decide) (by decide) (by decide))
    have wordC : memLoad c.external (stackPtr initial - BitVec.ofNat 64 304) 64 =
        BitVec.ofNat 64 (prior.size/64) := by
      change X86.Machine.loadBytes c.external
        (hmacBase initial + BitVec.ofNat 64 96) 8 = _ at blocksC
      rw [countAddress] at blocksC
      exact Hkdf.Proofs.Common.Memory.memLoad_of_loadBytes64 blocksC
    have wordE : memLoad e.external (stackPtr initial - BitVec.ofNat 64 304) 64 =
        BitVec.ofNat 64 (prior.size/64+1) := by
      have value := storesE.1
      change memLoad e.external (rspOf c+BitVec.ofNat 64 216) 64 =
        memLoad c.external (rspOf c+BitVec.ofNat 64 216) 64+1 at value
      rw [stack_address preservedC.rsp (offset := 216) (by decide), wordC] at value
      simpa only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat] using value
    have blocksE : X86.Machine.loadBytes e.external (hmacBase initial+BitVec.ofNat 64 96) 8 =
        .ok (BitVec.ofNat 64 (prior.size/64+1)) := by
      have data := Bytes.of_memLoad (n := 64)
        (stack_readable ctx preservedE.toState (offset := 304) (len := 8)
          (by decide) (by decide)).mem
      rw [wordE] at data
      change X86.Machine.loadBytes e.external (hmacBase initial + BitVec.ofNat 64 96) 8 = _
      rw [countAddress]
      exact data.loadBytes64
    have selE := hooks.fillCount selC preservedC preCount.1 countRun
    obtain ⟨compressFuel, f, compressRun, selF, readyF, preservedF, ripF, hashF, abiF, frameF⟩ :=
      compress_buffer_with ctx preservedE readyE countEffect.rip outputE sourceE countE hashE blockE selected hooks selE
    have blocksF := (CallFrame.agrees_loadBytes
      (inner_frame_agrees ctx frameF (offset := 304) (len := 8)
        (by decide) (by decide) (by decide) (by decide))).trans
          (by simpa only [countAddress] using blocksE)
    have writableFinish : MemWritable f (rspOf f+183) 1 := by
      change MemWritable f (rspOf f+BitVec.ofNat 64 183) 1
      rw [stack_address preservedF.rsp (offset := 183) (by decide)]
      exact CallFrame.stack_writable1 ctx.call.stack
        (ctx.call.stackSeparation.2 _ (by simp)).2 preservedF.allocated (by decide)
    have apartFinish : RangeApart (rspOf f+183) 1 0x200016ae 11 := by
      change RangeApart (rspOf f+BitVec.ofNat 64 183) 1 0x200016ae 11
      rw [stack_address preservedF.rsp (offset := 183) (by decide)]
      exact stack_codeApart ctx (codeOffset := 0x16ae) (by decide) (by decide) (by decide)
    obtain ⟨g, finishRun, readyG, _, finishEffect, _⟩ := Traced.filled_setup_checked
      (returnBoundary initial) (returnBoundary_valid ctx).2.2 _ (_root_.Crypto.BlockRow.ignore Traced.filledRows).checked f readyF
        (programText_slice (programLoaded_codeIn preservedF.loaded) 0x16ae filledBytes
          (by decide) (by decide +kernel)) ⟨ripF, writableFinish, apartFinish⟩
    have finishWrites : WritesWithin (filledEffect f).components
        (innerWriteRegions initial 1 337) := by
      intro component member a cover
      simp only [filledEffect, Effect.components, List.map_cons, List.map_nil, Write.component,
        Operand.component, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        or_assoc] at member
      rcases member with rfl | rfl | rfl
      all_goals try exact cover.elim
      exact ⟨⟨(stackPtr initial - BitVec.ofNat 64 337).toNat, 1⟩,
        by simp [innerWriteRegions],
        hash_output_memory ctx preservedF (by decide) (by decide) (by decide) cover⟩
    obtain ⟨preservedG, frameG⟩ := effect_preserved ctx preservedF finishRun readyG finishEffect
      finishWrites (by decide)
      (by simp [filledEffect, Effect.components, Write.component, Operand.component])
      (by simp [filledEffect, Effect.components, Write.component, Operand.component])
    have hashG := Hkdf.Proofs.Wrapper.hashState_of_bytes hashF
      (inner_frame_agrees ctx frameG (offset := 336) (len := 32)
        (by decide) (by decide) (by decide) (by decide))
    have blocksG := (CallFrame.agrees_loadBytes
      (inner_frame_agrees ctx frameG (offset := 304) (len := 8)
        (by decide) (by decide) (by decide) (by decide))).trans blocksF
    have outerSame (offset len : Nat) (low : 264 ≤ offset ∧ offset ≤ 296) (high : offset+32 ≤ 336)
        (size : len ≤ 40) :
        (Component.mem (stackPtr initial-BitVec.ofNat 64 offset) len).Agrees c g := by
      intro j hj
      exact (inner_frame_agrees ctx frameG (offset := offset) (len := len)
        (by omega) (by omega) (by omega) (by omega) (by omega) j hj).trans
        ((inner_frame_agrees ctx frameF (offset := offset) (len := len)
          (by omega) (by omega) (by omega) (by omega) (by omega) j hj).trans
          (inner_frame_agrees ctx countFrame (offset := offset) (len := len)
            (by omega) (by omega) (by omega) (by omega) (by omega) j hj))
    have outerHashG := Hkdf.Proofs.Wrapper.hashState_of_bytes outerHashC
      (by change (Component.mem (hmacBase initial+BitVec.ofNat 64 104) 32).Agrees c g
          change (Component.mem (frameBase initial+BitVec.ofNat 64 120+
            BitVec.ofNat 64 104) 32).Agrees c g
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, address 224 (by decide)]
          exact outerSame 296 32 (by decide) (by decide) (by decide))
    have outerBlocksG : X86.Machine.loadBytes g.external (hmacBase initial+136) 8 = .ok 1 := by
      apply Eq.trans _ outerBlocksC
      apply CallFrame.agrees_loadBytes
      change (Component.mem (frameBase initial+BitVec.ofNat 64 120+
        BitVec.ofNat 64 136) 8).Agrees c g
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, address 256 (by decide)]
      exact outerSame 264 8 (by decide) (by decide) (by decide)
    have lengthG : g.external[hmacBase initial+63]? = some 0 := by
      have value := finishEffect.writes.1
      change memLoad g.external (rspOf f+BitVec.ofNat 64 183) 8 = 0 at value
      rw [stack_address preservedF.rsp (offset := 183) (by decide)] at value
      have data := Bytes.of_memLoad (n := 8)
        (stack_readable ctx preservedG.toState (offset := 337) (len := 1)
          (by decide) (by decide)).mem
      rw [value] at data
      have byte := data 0 (by decide)
      change g.external[frameBase initial+120+63]? = some 0
      change g.external[frameBase initial+BitVec.ofNat 64 120+BitVec.ofNat 64 63]? = some 0
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, address 183 (by decide)]
      rw [BitVec.add_zero, show storedByte (0 : BitVec 8) 0 = 0 from rfl] at byte
      exact byte
    have whole : prior ++ bytes.extract 0 capacity =
        HMAC.xorPad (HMAC.keyBlock (saltKey salt)) 0x36 ++
          (previous ++ bytes.extract 0 capacity) := ByteArray.append_assoc
    have aligned : (previous ++ bytes.extract 0 capacity).size % 64 = 0 := by
      rw [ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left enough, Nat.sub_zero]
      dsimp only [capacity, position]
      omega
    have bufferedG : Buffered initial g salt (previous ++ bytes.extract 0 capacity) := by
      refine ⟨preservedG, ?_, outerHashG, outerBlocksG⟩
      rw [← whole]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have computed := Hkdf.Proofs.Wrapper.Absorb.compressBlocks_filled_prefix
          Hkdf.Proofs.NIST.SHA256.initialHash prior bytes
            (by simpa only [priorPosition] using enough)
        rw [priorPosition] at computed
        change HashStateAt g (hmacBase initial+BitVec.ofNat 64 64) _
        rw [hashAddress, computed]
        simpa only [compressBlocks_single _ _ fullSize] using hashG
      · have zeroTail : (prior ++ bytes.extract 0 capacity).size % 64 = 0 := by
          simpa only [priorPosition] using counts.1
        have tailEmpty : ((prior ++ bytes.extract 0 capacity).extract
            (64*((prior ++ bytes.extract 0 capacity).size/64))
              (prior ++ bytes.extract 0 capacity).size) = ByteArray.empty := by
          have div : 64*((prior ++ bytes.extract 0 capacity).size/64) =
              (prior ++ bytes.extract 0 capacity).size := by omega
          rw [div, ByteArray.extract_same]
        rw [zeroTail, tailEmpty]
        exact ⟨rfl, fun j ↦ Fin.elim0 j⟩
      · have zeroTail : (prior ++ bytes.extract 0 capacity).size % 64 = 0 := by
          simpa only [priorPosition] using counts.1
        rw [zeroTail]
        exact lengthG
      · have blockCount : (prior ++ bytes.extract 0 capacity).size / 64 = prior.size/64+1 := by
          simpa only [priorPosition] using counts.2
        change X86.Machine.loadBytes g.external (hmacBase initial+BitVec.ofNat 64 96) 8 = _
        rw [countAddress, blockCount]
        exact blocksG
    have keptCount (r : BitVec 5) (member : r ∈ ([3,5,12,14] : List (BitVec 5))) :
        (Operand.reg r : Operand 64).read e = (Operand.reg r : Operand 64).read c := by
      apply countEffect.agrees.read
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;>
        simp [fillCountEffect, Effect.components, Write.component, Operand.component]
    have keptFinish (r : BitVec 5) (member : r ∈ ([5,12,14] : List (BitVec 5))) :
        (Operand.reg r : Operand 64).read g = (Operand.reg r : Operand 64).read f := by
      apply finishEffect.agrees.read
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;>
        simp [filledEffect, Effect.components, Write.component, Operand.component]
    refine ⟨2+4+copyFuel+4+compressFuel+2, g, capacity, false,
      ((((dispatchRun.trans setupRun).trans copyRun).trans countRun).trans compressRun).trans
        finishRun, hooks.filled selF preservedF ripF finishRun,
        readyG, ?_⟩
    refine ⟨bufferedG, enough, aligned, finishEffect.rip, ?_, ?_, ?_, ?_⟩
    · have value : g.regValue .r13 = f.regValue .rbx := finishEffect.writes.2
      exact value.trans ((abiF.1 .rbx (by simp)).trans ((keptCount 3 (by simp)).trans rbxC))
    · exact (keptFinish 5 (by simp)).trans
        ((abiF.1 .rbp (by simp)).trans ((keptCount 5 (by simp)).trans rbpC))
    · exact (keptFinish 14 (by simp)).trans
        ((abiF.1 .r14 (by simp)).trans ((keptCount 14 (by simp)).trans indexC))
    · exact (keptFinish 12 (by simp)).trans
        ((abiF.1 .r12 (by simp)).trans ((keptCount 12 (by simp)).trans copyC))

theorem compress_input_with [Bindings] {initial s : RamState}
    {salt : Option ByteArray} {inputs : Array Input} {hash : Array UInt32}
    (ctx : Context initial salt inputs) (ready : ReadyToStep s)
    (state : Preserved initial s) (i : Fin inputs.size) (offset count : Nat)
    (bound : offset + 64 * count ≤ inputs[i].bytes.size)
    (rip : s.RIP = 0x200016d5)
    (source : s.regValue .rsi = inputs[i].address + BitVec.ofNat 64 offset)
    (output : s.regValue .rdi = frameBase initial + 184)
    (blocks : s.regValue .rdx = BitVec.ofNat 64 count)
    (words : HashStateAt s (frameBase initial + 184) hash) (positive : 0 < count)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      Preserved initial t ∧ t.RIP = 0x200016da ∧
      HashStateAt t (frameBase initial + 184)
        (compressBlocks hash (inputs[i].bytes.extract offset (offset + 64 * count))) ∧
      PreservesABI s t ∧ MemoryWriteFrame s t (innerWriteRegions initial 32 336) := by
  obtain ⟨v, callRun, readyV, runningV, called, callFrame, rspV, retV⟩ :=
    hash_call ctx state ready rip
      (call_rel32_effect_step 0x200016d5 0x7ee6 (by decide))
      (programText_slice (programLoaded_codeIn state.loaded) 0x16d5 _
        (by decide) (by decide +kernel))
      (Standard.stack_codeApart ctx (codeOffset := 0x16d5) (by decide) (by decide) (by decide))
  have outputAddress : frameBase initial + 184 = stackPtr initial - BitVec.ofNat 64 336 := by
    have h := Standard.stack_address state.rsp (offset := 184) (by decide)
    rw [show rspOf s = frameBase initial from state.rsp] at h
    exact h
  have outputV : v.regValue .rdi = stackPtr initial - BitVec.ofNat 64 336 :=
    ((called.agrees.read (n := 64) (r := 7)
      (by simp [callEffect, pushEffect_components])).trans output).trans outputAddress
  have sourceV : v.regValue .rsi = inputs[i].address + BitVec.ofNat 64 offset :=
    (called.agrees.read (n := 64) (r := 6)
      (by simp [callEffect, pushEffect_components])).trans source
  have countV : v.regValue .rdx = BitVec.ofNat 64 count :=
    (called.agrees.read (n := 64) (r := 2)
      (by simp [callEffect, pushEffect_components])).trans blocks
  obtain ⟨inputV, apartV⟩ := extract_input_slice ctx.call runningV.frame i bound
  let layout : Hkdf.Proofs.Common.CallFrame.StackCallLayout hkdfSha256Extract.minStackBytes 0 32 336 :=
    ⟨528, 0, 336, by decide, by decide, by decide, by decide, by decide,
      by decide, .inr (by decide)⟩
  have callee := callee_pre_of_stack_output ctx.environment.stringStride ctx.call.stack
    (ctx.call.stackSeparation.2 _ (by simp)).2 (returnBoundary_valid ctx).2.2
    runningV.machine runningV.directionFlag runningV.loaded runningV.allocated layout
    called.rip rspV outputV
    (by rw [retV]; exact inProgram_of_textOffset 0x16da (by decide))
    (by change (v.regValue .rsi).toNat + 64 * count < 2^32; rw [sourceV]; exact inputV.1)
    (by
      intro a ha
      change (v.regValue .rsi).toNat ≤ a.toNat ∧ a.toNat < (v.regValue .rsi).toNat + 64 * count at ha
      rw [sourceV] at ha
      let start := (inputs[i].address + BitVec.ofNat 64 offset).toNat
      have size : (inputs[i].bytes.extract offset (offset + 64 * count)).size = 64 * count := inputV.2.1
      have index : a.toNat - start < (inputs[i].bytes.extract offset (offset + 64 * count)).size := by
        rw [size]
        change start ≤ a.toNat ∧ a.toNat < start + 64 * count at ha
        omega
      have byte := inputV.2.2 ⟨a.toNat - start, index⟩
      have addr : start + (a.toNat - start) = a.toNat := by
        change start ≤ a.toNat ∧ _ at ha
        omega
      change v.external[BitVec.ofNat 64 (start + (a.toNat - start))]? = _ at byte
      rw [addr, BitVec.ofNat_toNat] at byte
      exact ⟨_, byte⟩)
    (by change (⟨(v.regValue .rsi).toNat, 64 * count⟩ : MemoryRegion).Disjoint _
        rw [sourceV]; exact apartV)
  have hashV : HashStateAt v (stackPtr initial - BitVec.ofNat 64 336) hash := by
    rw [← outputAddress]
    apply Hkdf.Proofs.Wrapper.hashState_of_bytes words
    rw [outputAddress]
    exact inner_frame_agrees ctx callFrame (offset := 336) (len := 32)
      (by decide) (by decide) (by decide) (by decide)
  have pre : Common.SHA256.CompressionPre v (returnBoundary initial) hash
      (inputs[i].bytes.extract offset (offset + 64 * count)) count := by
    refine ⟨callee, ?_, countV, ?_, ?_⟩
    · rw [outputV, Hkdf.Proofs.Common.CallFrame.stack_sub_toNat ctx.call.stack (offset := 336) (by decide)]
      have aligned : (stackPtr initial).toNat % 16 = 8 := ctx.call.stack.2.2.2
      have bounds := Standard.stack_bounds ctx
      omega
    · change (⟨(v.regValue .rsi).toNat, 64 * count⟩ : MemoryRegion).HasBytes _ _
      rw [sourceV]
      exact inputV.2
    · rw [outputV]
      exact hashV
  have pushedS : pushAddr s = stackPtr initial - 528 := by
    change stackPtr s - 8 = _
    rw [show stackPtr s = frameBase initial from state.rsp]
    change stackPtr initial - BitVec.ofNat 64 520 - BitVec.ofNat 64 8 = _
    rw [BitVec.sub_sub]
    rfl
  have writableS : MemWritable s (pushAddr s) 8 := by
    rw [pushedS]
    exact CallFrame.stack_writable8 ctx.call.stack (ctx.call.stackSeparation.2 _ (by simp)).2
      state.allocated (by decide) (by decide)
  obtain ⟨t, picked, result⟩ := hooks.compressInput sel state rip writableS pushedS callRun rspV outputV sourceV bound positive pre
  have resultFrame := hash_compression_frame ctx (by decide) rspV outputV result.frame
  have fullFrame := memoryWriteFrame_trans (hash_zero_frame callFrame) resultFrame
  have runningT := runningV.of_callee result.toCalleeResult
    (by intro region member a contains
        exact ⟨Stack.region initial hkdfSha256Extract.minStackBytes, by simp,
          stack_layout_within ctx.call.stack layout rspV outputV region member a contains⟩)
  have rspT : t.regValue .rsp = frameBase initial := by rw [result.rsp, retV]
  have stateT := inner_preserved_of_frame ctx state runningT fullFrame rspT
  obtain ⟨fuel, run⟩ := result.execution
  refine ⟨1 + fuel, t, callRun.trans run, picked, supportedMachine_readyToStep result.machine,
    stateT, ?_, ?_, (call_result callee called result.toCalleeResult state.directionFlag).2,
    fullFrame⟩
  · rw [result.rip, retV]
    rfl
  · rw [outputAddress]
    simpa only [outputV] using result.hashWords

theorem bulk_count_with [Bindings] {initial s : RamState}
    {salt : Option ByteArray} {inputs : Array Input}
    (ctx : Context initial salt inputs) (state : Preserved initial s)
    (rip : s.RIP = 0x200016c2)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      Preserved initial t ∧ (bulkEffect s).Holds s t ∧
      MemoryWriteFrame s t (innerWriteRegions initial 40 336) := by
  have writable : MemWritable s (rspOf s + 216) 8 := by
    change MemWritable s (rspOf s + BitVec.ofNat 64 216) 8
    rw [Standard.stack_address state.rsp (by decide)]
    exact CallFrame.stack_writable8 ctx.call.stack
      (ctx.call.stackSeparation.2 _ (by simp)).2 state.allocated (by decide) (by decide)
  have apart : RangeApart (rspOf s + 216) 8 0x200016c2 19 := by
    change RangeApart (rspOf s + BitVec.ofNat 64 216) 8 _ _
    rw [Standard.stack_address state.rsp (by decide)]
    exact Standard.stack_codeApart ctx (codeOffset := 0x16c2) (by decide) (by decide) (by decide)
  obtain ⟨t, run, readyT, _, effect, _⟩ := bulk_setup_checked
    (returnBoundary initial) (returnBoundary_valid ctx).2.2 _ (_root_.Crypto.BlockRow.ignore bulk_setupRows).checked s
    (supportedMachine_readyToStep state.machine)
    (programText_slice (programLoaded_codeIn state.loaded) 0x16c2 bulkBytes
      (by decide) (by decide +kernel)) ⟨rip, writable, apart⟩
  have writes : WritesWithin (bulkEffect s).components (innerWriteRegions initial 40 336) := by
    intro c hc a ha
    simp only [bulkEffect, Effect.components, List.map_cons, List.map_nil, Write.component,
      Operand.component, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    exact ⟨⟨(stackPtr initial - BitVec.ofNat 64 336).toNat, 40⟩,
      by simp [innerWriteRegions],
      hash_output_memory ctx state (by decide) (by decide) (by decide) ha⟩
  have result := effect_preserved ctx state run readyT effect writes (by decide)
    (by simp [bulkEffect, Effect.components, Write.component, Operand.component])
    (by simp [bulkEffect, Effect.components, Write.component, Operand.component])
  exact ⟨3, t, run, hooks.bulkSetup sel state rip run, readyT, result.1, effect, result.2⟩

theorem bulk_blocks_with [Bindings] {initial s : RamState} {salt : Option ByteArray}
    {inputs : Array Input} {i : Fin inputs.size} {consumed : Nat} {direct : Bool}
    (ctx : Context initial salt inputs) (ready : ReadyToStep s)
    (state : BulkInput initial s salt inputs i consumed direct) 
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      BulkTail initial t salt inputs i consumed := by
  let count := (inputs[i].bytes.size - consumed) / 64
  let before := prefixConcatenation inputs i.val ++ inputs[i].bytes.extract 0 consumed
  let after := prefixConcatenation inputs i.val ++ inputs[i].bytes.extract 0 (consumed + 64 * count)
  let pad := HMAC.xorPad (HMAC.keyBlock (saltKey salt)) 0x36
  have inputBound := extract_input_bound ctx.call i
  have leftBound := state.consumedBound
  have sizeBefore : before.size = (prefixConcatenation inputs i.val).size + consumed := by
    simp only [before, ByteArray.size_append, ByteArray.size_extract,
      Nat.min_eq_left leftBound, Nat.sub_zero]
  have fullBound : consumed + 64 * count ≤ inputs[i].bytes.size := by dsimp only [count]; omega
  have sizeAfter : after.size = before.size + 64 * count := by
    simp only [after, ByteArray.size_append, ByteArray.size_extract,
      Nat.min_eq_left fullBound, Nat.sub_zero, sizeBefore]
    omega
  have alignedBefore : before.size % 64 = 0 := state.aligned
  have alignedAfter : after.size % 64 = 0 := by rw [sizeAfter]; omega
  have sizePad : pad.size = 64 := HMAC.xorPad_keyBlock_size _ _
  have innerAligned : (pad ++ before).size % 64 = 0 := by
    rw [ByteArray.size_append, sizePad]
    omega
  have messageEq : (pad ++ before) ++ inputs[i].bytes.extract consumed (consumed + 64 * count) =
      pad ++ after := by
    rw [ByteArray.append_assoc, append_prefix_slice]
  have hashEq : compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash (pad ++ after) =
      compressBlocks (compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash (pad ++ before))
        (inputs[i].bytes.extract consumed (consumed + 64 * count)) := by
    rw [← messageEq, compressBlocks_append _ _ _ innerAligned]
  have countEq : (pad ++ after).size / 64 = (pad ++ before).size / 64 + count := by
    simp only [ByteArray.size_append, sizePad, sizeAfter]
    omega
  have lengthNat : (s.regValue .rbp).toNat = inputs[i].bytes.size - consumed := by
    rw [state.length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨selectFuel, u, selectRun, selU, readyU, ripU, countU, selectFrame⟩ :=
    select_blocks_with ready state.loaded (returnBoundary_valid ctx).2.2 direct state.rip state.rsp selected hooks sel
  rw [lengthNat] at ripU countU
  change u.RIP = (if count = 0 then 0x200016da else 0x200016c2) at ripU
  change u.regValue .rdx = BitVec.ofNat 64 count at countU
  have bufferedU := buffered_of_noMem ctx state.toBuffered selectRun readyU selectFrame
    (by simp [Component.Covers]) (by simp) (by simp)
  have pointerU := (selectFrame.read (n := 64) (r := 13) (by simp)).trans state.pointer
  have lengthU := (selectFrame.read (n := 64) (r := 5) (by simp)).trans state.length
  have indexU := (selectFrame.read (n := 64) (r := 14) (by simp)).trans state.indexRegister
  have copyU := (selectFrame.read (n := 64) (r := 12) (by simp)).trans state.copyRegister
  by_cases zero : count = 0
  · refine ⟨selectFuel, u, selectRun, selU, readyU, ?_⟩
    refine ⟨?_, state.consumedBound, state.aligned, by simpa only [zero, ↓reduceIte] using ripU, pointerU, lengthU, indexU, copyU⟩
    change Buffered initial u salt (prefixConcatenation inputs i.val ++ inputs[i].bytes.extract 0 (consumed + 64 * count))
    simpa only [zero, Nat.mul_zero, Nat.add_zero] using bufferedU
  · obtain ⟨setupFuel, v, setupRun, selV, readyV, preservedV, setup, setupFrame⟩ :=
      bulk_count_with ctx bufferedU.toPreserved (by simpa only [zero, ↓reduceIte] using ripU) selected hooks selU
    have setupWrites := setup.writes
    change memLoad v.external (rspOf u + 216) 64 =
        memLoad u.external (rspOf u + 216) 64 + u.regValue .rdx ∧
      v.regValue .rdi = rspOf u + 184 ∧ v.regValue .rsi = u.regValue .r13 at setupWrites
    have spU : rspOf u = frameBase initial := bufferedU.rsp
    have outputV : v.regValue .rdi = frameBase initial + 184 := by rw [setupWrites.2.1, spU]
    have sourceV := setupWrites.2.2.trans pointerU
    have countV : v.regValue .rdx = BitVec.ofNat 64 count :=
      (setup.agrees.read (n := 64) (r := 2)
        (by simp [bulkEffect, Effect.components, Write.component, Operand.component])).trans countU
    have wordsU : HashStateAt u (frameBase initial + 184)
        (compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash (pad ++ before)) := by
      simpa only [pad, before, hmacBase, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using bufferedU.hmac.inner.hashWords
    have hashAddress : frameBase initial + 184 = stackPtr initial - BitVec.ofNat 64 336 := by
      have addr := Standard.stack_address bufferedU.rsp (offset := 184) (by decide)
      rw [spU] at addr
      exact addr
    have wordsV : HashStateAt v (frameBase initial + 184)
        (compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash (pad ++ before)) := by
      apply Hkdf.Proofs.Wrapper.hashState_of_bytes wordsU
      rw [hashAddress]
      intro j hj
      apply setup.agrees.memory
      intro c hc cover
      simp only [bulkEffect, Effect.components, List.map_cons, List.map_nil, Write.component,
        Operand.component, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      all_goals try exact cover.elim
      obtain ⟨k, hk, equal⟩ := cover
      have addr := Standard.stack_address bufferedU.rsp (offset := 216) (by decide)
      change stackPtr initial - BitVec.ofNat 64 336 + BitVec.ofNat 64 j =
        rspOf u + BitVec.ofNat 64 216 + BitVec.ofNat 64 k at equal
      rw [addr] at equal
      exact OffsetsApart.ne (by unfold OffsetsApart; decide +kernel :
        OffsetsApart (-336) 32 (-304) 8) (stackPtr initial) hj hk (by decide)
        (by simpa only [BitVec.sub_eq_add_neg, Nat.reduceSub, BitVec.ofNat_eq_ofNat] using equal)
    obtain ⟨compressionFuel, t, compressionRun, selT, readyT, preservedT, ripT, wordsT, abi, compressionFrame⟩ :=
      compress_input_with ctx readyV preservedV i consumed count fullBound setup.rip sourceV outputV countV wordsV
        (Nat.pos_of_ne_zero zero) selected hooks selV
    have laterFrame := memoryWriteFrame_trans setupFrame (inner_frame_mono compressionFrame (by decide : 32 ≤ 40))
    have pointerT : t.regValue .r13 = inputs[i].address + BitVec.ofNat 64 consumed :=
      (abi.1 .r13 (by simp)).trans ((setup.agrees.read (n := 64) (r := 13)
        (by simp [bulkEffect, Effect.components, Write.component, Operand.component])).trans pointerU)
    have lengthT : t.regValue .rbp = BitVec.ofNat 64 (inputs[i].bytes.size - consumed) :=
      (abi.1 .rbp (by simp)).trans ((setup.agrees.read (n := 64) (r := 5)
        (by simp [bulkEffect, Effect.components, Write.component, Operand.component])).trans lengthU)
    have indexT := (abi.1 .r14 (by simp)).trans ((setup.agrees.read (n := 64) (r := 14)
      (by simp [bulkEffect, Effect.components, Write.component, Operand.component])).trans indexU)
    have copyT := (abi.1 .r12 (by simp)).trans ((setup.agrees.read (n := 64) (r := 12)
      (by simp [bulkEffect, Effect.components, Write.component, Operand.component])).trans copyU)
    have countAddress : frameBase initial + 216 = stackPtr initial - BitVec.ofNat 64 304 := by
      have addr := Standard.stack_address bufferedU.rsp (offset := 216) (by decide)
      rw [spU] at addr
      exact addr
    have oldWord : memLoad u.external (frameBase initial + 216) 64 =
        BitVec.ofNat 64 ((pad ++ before).size / 64) := by
      have h := Hkdf.Proofs.Common.Memory.memLoad_of_loadBytes64 bufferedU.hmac.inner.blocks
      simpa only [pad, before, hmacBase, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using h
    have wordV : memLoad v.external (frameBase initial + 216) 64 =
        BitVec.ofNat 64 ((pad ++ after).size / 64) := by
      rw [spU, oldWord, countU, ← BitVec.ofNat_add, ← countEq] at setupWrites
      exact setupWrites.1
    have wordT : memLoad t.external (frameBase initial + 216) 64 =
        BitVec.ofNat 64 ((pad ++ after).size / 64) := by
      rw [countAddress] at wordV ⊢
      exact (CallFrame.agrees_memLoad (inner_frame_agrees ctx compressionFrame
        (offset := 304) (len := 8) (by decide) (by decide) (by decide) (by decide))).trans wordV
    have countBytes : Machine.loadBytes t.external (frameBase initial + 216) 8 =
        .ok (BitVec.ofNat 64 ((pad ++ after).size / 64)) := by
      rw [countAddress] at wordT ⊢
      have bytes := Bytes.of_memLoad (n := 64)
        (Standard.stack_readable ctx preservedT.toState (offset := 304) (len := 8) (by decide) (by decide)).mem
      rw [wordT] at bytes
      exact bytes.loadBytes64
    have newAligned : (pad ++ after).size % 64 = 0 := by
      rw [ByteArray.size_append, sizePad]
      omega
    have emptyTail : (pad ++ after).extract (64 * ((pad ++ after).size / 64))
        (pad ++ after).size = ByteArray.empty := by
      rw [show 64 * ((pad ++ after).size / 64) = (pad ++ after).size by omega,
        ByteArray.extract_same]
    have tailLength : t.external[hmacBase initial + 63]? = some (UInt8.ofNat 0) := by
      have old := bufferedU.hmac.inner.tailLength
      change u.external[hmacBase initial + 63]? = some (UInt8.ofNat ((pad ++ before).size % 64)) at old
      rw [innerAligned] at old
      have addr : hmacBase initial + 63 = stackPtr initial - BitVec.ofNat 64 337 := by
        change stackPtr initial - 520 + 120 + 63 = _
        bv_omega
      rw [addr] at old ⊢
      have same := inner_frame_agrees ctx laterFrame (offset := 337) (len := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) 0 (by decide)
      simp only [Crypto.Compat.physical_read_ram] at same
      simpa only [BitVec.add_zero] using same.trans (by simpa only [BitVec.add_zero] using old)
    have outerAddress : hmacBase initial + 104 = stackPtr initial - BitVec.ofNat 64 296 := by
      change stackPtr initial - 520 + 120 + 104 = _
      bv_omega
    have outerHash : HashStateAt t (hmacBase initial + 104)
        (compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash (HMAC.xorPad (HMAC.keyBlock (saltKey salt)) 0x5c)) :=
      Hkdf.Proofs.Wrapper.hashState_of_bytes bufferedU.hmac.outerHash (by
      rw [outerAddress]
      exact inner_frame_agrees ctx laterFrame (offset := 296) (len := 32)
        (by decide) (by decide) (by decide) (by decide))
    have outerBlocks : Machine.loadBytes t.external (hmacBase initial + 136) 8 = .ok 1 := by
      have addr : hmacBase initial + 136 = stackPtr initial - BitVec.ofNat 64 264 := by
        change stackPtr initial - 520 + 120 + 136 = _
        bv_omega
      rw [addr]
      have old := bufferedU.hmac.outerBlocks
      rw [addr] at old
      exact (CallFrame.agrees_loadBytes (inner_frame_agrees ctx laterFrame
        (offset := 264) (len := 8) (by decide) (by decide) (by decide) (by decide))).trans old
    refine ⟨selectFuel + setupFuel + compressionFuel, t,
      (selectRun.trans setupRun).trans compressionRun, selT, readyT,
      ⟨⟨preservedT, ⟨⟨?_, ?_, ?_, ?_⟩, outerHash, outerBlocks⟩⟩,
        state.consumedBound, state.aligned, ripT, pointerT, lengthT, indexT, copyT⟩⟩
    · rw [← hashEq] at wordsT
      simpa only [pad, after, count, hmacBase, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using wordsT
    · change (⟨(hmacBase initial).toNat, (pad ++ after).size % 64⟩ : MemoryRegion).HasBytes
        t.external ((pad ++ after).extract _ _)
      rw [newAligned, emptyTail]
      exact ⟨rfl, fun i ↦ Fin.elim0 i⟩
    · change t.external[hmacBase initial + 63]? = some (UInt8.ofNat ((pad ++ after).size % 64))
      rw [newAligned]
      exact tailLength
    · simpa only [pad, after, count, hmacBase, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] using countBytes

theorem bulk_tail_with [Bindings] {initial s : RamState} {salt : Option ByteArray}
    {inputs : Array Input} {i : Fin inputs.size} {consumed : Nat}
    (ctx : Context initial salt inputs) (ready : ReadyToStep s)
    (state : BulkTail initial s salt inputs i consumed)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      InputDone initial t salt inputs i.val false := by
  let remaining := inputs[i].bytes.size - consumed
  let full := consumed + 64 * (remaining / 64)
  let tail := remaining % 64
  let bytes := inputs[i].bytes.extract full (full + tail)
  let message := prefixConcatenation inputs i.val ++ inputs[i].bytes.extract 0 full
  let previous := HMAC.xorPad (HMAC.keyBlock (saltKey salt)) 0x36 ++ message
  have inputBound := extract_input_bound ctx.call i
  have consumedBound := state.consumedBound
  have tailBound : tail < 64 := Nat.mod_lt _ (by decide)
  have fullBound : full ≤ inputs[i].bytes.size := by dsimp only [full, remaining]; omega
  have total : full + tail = inputs[i].bytes.size := by dsimp only [full, tail, remaining]; omega
  have byteSize : bytes.size = tail := by
    simp only [bytes, ByteArray.size_extract, total, Nat.min_self]
    omega
  have messageAligned : message.size % 64 = 0 := by
    have old := state.aligned
    simp only [ByteArray.size_append, ByteArray.size_extract,
      Nat.min_eq_left consumedBound, Nat.sub_zero] at old
    simp only [message, ByteArray.size_append, ByteArray.size_extract,
      Nat.min_eq_left fullBound, Nat.sub_zero, full]
    omega
  have previousAligned : previous.size % 64 = 0 := by
    dsimp only [previous]
    rw [ByteArray.size_append, HMAC.xorPad_keyBlock_size]
    omega
  have short : bytes.size < 64 - previous.size % 64 := by rw [byteSize, previousAligned]; omega
  have counts := Hkdf.Proofs.Wrapper.Absorb.append_short_counts previous bytes short
  have messageEq : message ++ bytes = prefixConcatenation inputs (i.val + 1) := by
    rw [prefixConcatenation_succ inputs i.val i.isLt]
    change (prefixConcatenation inputs i.val ++ inputs[i].bytes.extract 0 full) ++
      inputs[i].bytes.extract full (full + tail) = _
    rw [append_prefix_slice, total, ByteArray.extract_zero_size]
    rfl
  have previousEq : previous ++ bytes = HMAC.xorPad (HMAC.keyBlock (saltKey salt)) 0x36 ++
      prefixConcatenation inputs (i.val + 1) := by
    change (HMAC.xorPad (HMAC.keyBlock (saltKey salt)) 0x36 ++ message) ++ bytes = _
    rw [ByteArray.append_assoc, messageEq]
  obtain ⟨a, registerRun, readyA, _, registers, _⟩ := Traced.tail_registers_checked
    (returnBoundary initial) (returnBoundary_valid ctx).2.2 _ (_root_.Crypto.BlockRow.ignore Traced.tailRegisterRows).checked s ready
    (programText_slice (programLoaded_codeIn state.loaded) 0x16da tailRegisterBytes
      (by decide) (by decide +kernel)) state.rip
  have registerFrame : AgreesExcept [.reg 0, .reg 1, .reg 5, .reg 13, .flags, .rip] s a := registers.agrees
  have bufferedA := buffered_of_noMem ctx state.toBuffered registerRun readyA registerFrame
    (by simp [Component.Covers]) (by simp) (by simp)
  have remainingNat : (s.regValue .rbp).toNat = remaining := by
    rw [state.length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have registerWrites := registers.writes
  change a.regValue .rax = 0x7fffffffffffffc0 &&& s.regValue .rbp ∧
    a.regValue .rcx = 0x7fffffffffffffc0 ∧
    a.regValue .rbp = ((s.regValue .rbp).setWidth 32 &&& 63).setWidth 64 ∧
    a.regValue .r13 = s.regValue .r13 + (0x7fffffffffffffc0 &&& s.regValue .rbp) at registerWrites
  have lengthA : a.regValue .rbp = BitVec.ofNat 64 tail := by
    rw [registerWrites.2.2.1, Hkdf.Proofs.Wrapper.Absorb.tail_length, remainingNat]
  have pointerA : a.regValue .r13 = inputs[i].address + BitVec.ofNat 64 full := by
    rw [registerWrites.2.2.2, state.pointer, Hkdf.Proofs.Wrapper.Absorb.full_length _
      (by rw [remainingNat]; dsimp only [remaining]; omega), remainingNat,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have writable : MemWritable a (rspOf a + 183) 1 := by
    change MemWritable a (rspOf a + BitVec.ofNat 64 183) 1
    rw [Standard.stack_address bufferedA.rsp (by decide)]
    exact CallFrame.stack_writable1 ctx.call.stack
      (ctx.call.stackSeparation.2 _ (by simp)).2 bufferedA.allocated (by decide)
  have apart : RangeApart (rspOf a + 183) 1 0x200016f0 19 := by
    change RangeApart (rspOf a + BitVec.ofNat 64 183) 1 _ _
    rw [Standard.stack_address bufferedA.rsp (by decide)]
    exact Standard.stack_codeApart ctx (codeOffset := 0x16f0) (by decide) (by decide) (by decide)
  have selA := hooks.tailRegisters sel state.toPreserved state.rip registerRun
  obtain ⟨b, setupRun, readyB, _, setup, _⟩ := Traced.tail_setup_checked
    (returnBoundary initial) (returnBoundary_valid ctx).2.2 _ (_root_.Crypto.BlockRow.ignore Traced.tailRows).checked a readyA
    (programText_slice (programLoaded_codeIn bufferedA.loaded) 0x16f0 tailBytes
      (by decide) (by decide +kernel)) ⟨registers.rip, writable, apart⟩
  have writes : WritesWithin (tailEffect a).components (innerWriteRegions initial 1 337) := by
    intro c hc addr ha
    simp only [tailEffect, Effect.components, List.map_cons, List.map_nil, Write.component,
      Operand.component, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    exact ⟨⟨(stackPtr initial - BitVec.ofNat 64 337).toNat, 1⟩,
      by simp [innerWriteRegions], hash_output_memory ctx bufferedA.toPreserved
        (by decide) (by decide) (by decide) ha⟩
  have setupResult := effect_preserved ctx bufferedA.toPreserved setupRun readyB setup writes
    (by decide) (by simp [tailEffect, Effect.components, Write.component, Operand.component])
    (by simp [tailEffect, Effect.components, Write.component, Operand.component])
  have setupWrites := setup.writes
  change memLoad b.external (rspOf a + 183) 8 = (a.regValue .rbp).setWidth 8 ∧
    b.regValue .rdi = rspOf a + 120 ∧ b.regValue .rsi = a.regValue .r13 ∧
    b.regValue .rdx = a.regValue .rbp at setupWrites
  have destinationB : b.regValue .rdi = hmacBase initial + BitVec.ofNat 64 0 := by
    rw [setupWrites.2.1, show rspOf a = frameBase initial from bufferedA.rsp]
    simp only [hmacBase, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  have copyB : b.regValue .r12 = 0x2000dd60 :=
    (setup.agrees.read (n := 64) (r := 12)
      (by simp [tailEffect, Effect.components, Write.component, Operand.component])).trans
      ((registerFrame.read (n := 64) (r := 12) (by simp)).trans state.copyRegister)
  have selB := hooks.tailSetup selA bufferedA.toPreserved registers.rip setupRun
  obtain ⟨copyFuel, t, copyRun, selT, readyT, preservedT, ripT, abi, copyFrame, copied⟩ :=
    Short.copy_with ctx setupResult.1 .tail i (sourceOffset := full) (position := 0) (count := tail)
      (Nat.le_of_eq total) (by omega) setup.rip destinationB
      (setupWrites.2.2.1.trans pointerA) (setupWrites.2.2.2.trans lengthA) copyB selected hooks selB
  have stored : b.external[hmacBase initial + 63]? = some (UInt8.ofNat tail) := by
    have value := setupWrites.1
    rw [lengthA, BitVec.setWidth_ofNat_of_le (by decide)] at value
    have h := Bytes.of_memLoad (n := 8)
      (fun j hj ↦ setup.agrees.grow _ (writable.mem j hj)) 0 (by decide)
    rw [value, BitVec.add_zero] at h
    have addr : rspOf a + 183 = hmacBase initial + 63 := by
      rw [show rspOf a = frameBase initial from bufferedA.rsp, hmacBase, BitVec.add_assoc]
      rfl
    rw [addr] at h
    simpa only [storedByte, BitVec.toNat_ofNat, Nat.mul_zero, Nat.shiftRight_zero,
      Nat.mod_eq_of_lt (by omega : tail < 256)] using h
  have hmacAddress (offset : Nat) (bound : offset ≤ 400) :
      hmacBase initial + BitVec.ofNat 64 offset =
        stackPtr initial - BitVec.ofNat 64 (400 - offset) := by
    change stackPtr initial - 520 + 120 + BitVec.ofNat 64 offset = _
    have sub : (400 : BitVec 64) - BitVec.ofNat 64 offset = BitVec.ofNat 64 (400-offset) :=
      BitVec.ofNat_sub_ofNat_of_le 400 offset (by omega) bound
    rw [← sub]
    bv_omega
  have unchanged (offset len : Nat) (bound : offset + len ≤ 144) (above : 64 ≤ offset) :
      ∀ j < len, t.external[hmacBase initial + BitVec.ofNat 64 offset + BitVec.ofNat 64 j]? =
        a.external[hmacBase initial + BitVec.ofNat 64 offset + BitVec.ofNat 64 j]? := by
    have addr := hmacAddress offset (by omega)
    have first := inner_frame_agrees ctx setupResult.2 (offset := 400-offset) (len := len)
      (by omega) (by omega) (by omega) (by omega)
    have second := Short.copy_observation ctx copyFrame (offset := 400-offset) (len := len)
      (by omega) (by omega) (by omega) (by omega)
    rw [addr]
    exact fun j hj ↦ (second j hj).trans (first j hj)
  have storedT : t.external[hmacBase initial + 63]? = some (UInt8.ofNat tail) := by
    have observed := Short.copy_observation ctx copyFrame (offset := 337) (len := 1)
      (by omega) (by decide) (by decide) (by omega)
    have addr : hmacBase initial + 63 = stackPtr initial - BitVec.ofNat 64 337 := by
      simpa only [Nat.reduceSub, BitVec.ofNat_eq_ofNat] using hmacAddress 63 (by decide)
    rw [addr] at stored ⊢
    have equal := observed 0 (by decide)
    simp only [BitVec.add_zero] at equal
    exact equal.trans stored
  have inner : StreamAt t (hmacBase initial) (previous ++ bytes) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Hkdf.Proofs.Wrapper.Absorb.compressBlocks_append_short _ _ _ short]
      apply Hkdf.Proofs.Wrapper.hashState_of_bytes bufferedA.hmac.inner.hashWords
      intro j hj
      simpa only [BitVec.ofNat_eq_ofNat] using unchanged 64 32 (by decide) (by decide) j hj
    · change (⟨(hmacBase initial).toNat, (previous ++ bytes).size % 64⟩ : MemoryRegion).HasBytes
        t.external (remainderBytes (previous ++ bytes))
      rw [Hkdf.Proofs.Wrapper.Absorb.remainderBytes_append_aligned _ _ previousAligned,
        Hkdf.Proofs.Wrapper.Absorb.remainderBytes_short _ (by rw [byteSize]; exact tailBound),
        counts.2, previousAligned, Nat.zero_add, byteSize]
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using copied
    · rw [counts.2, previousAligned, Nat.zero_add, byteSize]
      exact storedT
    · rw [counts.1]
      change Machine.loadBytes t.external (hmacBase initial + BitVec.ofNat 64 96) 8 = _
      rw [Hkdf.Proofs.Common.Memory.loadBytes_congr (fun j hj ↦ unchanged 96 8 (by decide) (by decide) j hj)]
      exact bufferedA.hmac.inner.blocks
  have hmac : HmacAt t (hmacBase initial) (saltKey salt) (prefixConcatenation inputs (i.val + 1)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [previousEq] at inner
      exact inner
    · apply Hkdf.Proofs.Wrapper.hashState_of_bytes bufferedA.hmac.outerHash
      intro j hj
      simpa only [BitVec.ofNat_eq_ofNat] using unchanged 104 32 (by decide) (by decide) j hj
    · change Machine.loadBytes t.external (hmacBase initial + BitVec.ofNat 64 136) 8 = _
      rw [Hkdf.Proofs.Common.Memory.loadBytes_congr (fun j hj ↦ unchanged 136 8 (by decide) (by decide) j hj)]
      exact bufferedA.hmac.outerBlocks
  refine ⟨5 + 4 + copyFuel, t, (registerRun.trans setupRun).trans copyRun, selT, readyT, {
    toBuffered := ⟨preservedT, hmac⟩
    remaining := i.isLt
    rip := ripT.trans (by decide +kernel)
    indexRegister := ?_
    copyRegister := (abi.1 .r12 (by simp)).trans copyB
  }⟩
  exact (abi.1 .r14 (by simp)).trans
    ((setup.agrees.read (n := 64) (r := 14)
      (by simp [tailEffect, Effect.components, Write.component, Operand.component])).trans
      ((registerFrame.read (n := 64) (r := 14) (by simp)).trans state.indexRegister))

theorem bulk_input_with [Bindings] {initial s : RamState} {salt : Option ByteArray}
    {inputs : Array Input} {i : Fin inputs.size} {consumed : Nat} {direct : Bool}
    (ctx : Context initial salt inputs) (ready : ReadyToStep s)
    (state : BulkInput initial s salt inputs i consumed direct)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      InputDone initial t salt inputs i.val false := by
  obtain ⟨first, u, runU, selU, readyU, stateU⟩ := bulk_blocks_with ctx ready state selected hooks sel
  obtain ⟨second, t, runT, selT, readyT, stateT⟩ := bulk_tail_with ctx readyU stateU selected hooks selU
  exact ⟨first + second, t, runU.trans runT, selT, readyT, stateT⟩

theorem long_input_with [Bindings] {initial s : RamState} {salt : Option ByteArray}
    {inputs : Array Input} {index : Nat}
    (ctx : Context initial salt inputs) (ready : ReadyToStep s)
    (state : PreparedInput initial s salt inputs index false)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      InputDone initial t salt inputs index false := by
  obtain ⟨firstFuel, u, consumed, direct, first, selU, readyU, inputU⟩ := long_to_bulk_with ctx ready state selected hooks sel
  obtain ⟨secondFuel, t, second, selT, readyT, done⟩ := bulk_input_with ctx readyU inputU selected hooks selU
  exact ⟨firstFuel+secondFuel, t, first.trans second, selT, readyT, done⟩

end Hkdf.Proofs.Standard.Update
