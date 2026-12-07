import Hkdf.Proofs.Standard.Initialization

set_option autoImplicit false

/-! The Standard HMAC initialization with each straight-line store traced and the
SHA compression supplied by the caller, so it can be paired on a physical run. -/

namespace Hkdf.Proofs.Standard.Initialization

open Hkdf.Spec Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common Hkdf.Proofs.Common.SHA256 Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.CallFrame

theorem inner_hash_with [Bindings] {initial s : RamState}
    {salt : Option ByteArray} {inputs : Array Input}
    (ctx : Standard.Context initial salt inputs) (ready : ReadyToStep s)
    (state : Standard.Preserved initial s) (rip : s.RIP = 0x200014be)
    (block : (⟨(hmacBase initial).toNat, 64⟩ : MemoryRegion).HasBytes s.external
      (HMAC.xorPad (HMAC.keyBlock (saltKey salt)) 0x36))
    (decode : RamState → Option (List Write))
    (registered : _root_.Crypto.BlockRow.Checked decode innerRows)
    (selected : RamState → Prop)
    (compress : ∀ {u c : RamState} {hash : Array UInt32} {bytes : ByteArray},
      Advances (returnBoundary initial) 12 s u →
      _root_.Crypto.StoreTrace decode (returnBoundary initial) s 12
        (fun a => (stackPtr initial).toNat - 1792 ≤ a.toNat ∧ a.toNat < (stackPtr initial).toNat) →
      u.RIP = 0x20001506 → MemWritable u (pushAddr u) 8 → pushAddr u = stackPtr initial - BitVec.ofNat 64 528 →
      Advances (returnBoundary initial) 1 u c → stackPtr c = stackPtr initial - BitVec.ofNat 64 528 →
      c.regValue .rdi = stackPtr initial - BitVec.ofNat 64 464 →
      c.regValue .rsi = stackPtr initial - BitVec.ofNat 64 400 →
      Common.SHA256.CompressionPre c (returnBoundary initial) hash bytes 1 →
      ∃ t, selected t ∧ Common.SHA256.CompressionResult c t (returnBoundary initial) hash bytes) :
    ∃ t, selected t ∧ ReadyToStep t ∧ InnerHashed initial t salt := by
  obtain ⟨u, stageRun, readyU, _, effect, trace⟩ :=
    inner_stage_run_checked (returnBoundary initial) (Standard.returnBoundary_valid ctx).2.2 decode registered
      s ready (programText_slice (programLoaded_codeIn state.loaded) 0x14be innerBytes
        (by decide) (by decide +kernel)) (inner_pre ctx state rip)
  have writes : WritesWithin (innerEffect s).components (innerWriteRegions initial) := by
    intro c hc a ha
    simp only [innerEffect, Effect.components, List.map_cons, List.map_nil, Write.component,
      Operand.component, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    all_goals refine ⟨⟨(stackPtr initial - BitVec.ofNat 64 464).toNat, 40⟩,
      by simp [innerWriteRegions], ?_⟩
    all_goals exact hash_output_memory (hashBytes := 40) ctx state (by decide) (by decide) (by decide) ha
  have stageFrame := effect.agrees.memoryWriteFrame writes
  have runningU := state.toRunning.of_agrees stageRun readyU effect.agrees
    (by intro c hc a ha
        obtain ⟨region, member, contains⟩ := writes c hc a ha
        exact ⟨Stack.region initial hkdfSha256Extract.minStackBytes, by simp,
          hash_write_regions_within (hashOffset := 464) (hashBytes := 40) ctx (by decide)
            region member a.toNat contains⟩)
    (by intro region member a contains inside
        exact (ctx.call.stackSeparation.2 region (by simpa using member)).2 a contains (.inl inside))
    (by simp [innerEffect, Effect.components, Write.component, Operand.component])
  have rspU : u.regValue .rsp = frameBase initial :=
    (effect.agrees.read (n := 64) (r := 4)
      (by simp [innerEffect, Effect.components, Write.component, Operand.component])).trans state.rsp
  have stateU := inner_preserved_of_frame ctx state runningU stageFrame rspU
  have stores := effect.writes
  simp only [innerEffect, Write.AllHold] at stores
  have outputU : u.regValue .rdi = stackPtr initial - BitVec.ofNat 64 464 := by
    have value : (Operand.reg 7 : Operand 64).read u = rspOf s + BitVec.ofNat 64 56 := stores.2.2.2.2.2.2.2.2.2.1
    have addr := Standard.stack_address state.rsp (offset := 56) (by decide)
    rw [addr] at value
    exact value
  have inputU : u.regValue .rsi = stackPtr initial - BitVec.ofNat 64 400 := by
    have value : (Operand.reg 6 : Operand 64).read u = rspOf s + BitVec.ofNat 64 120 := stores.2.2.2.2.2.2.2.2.2.2.1
    have addr := Standard.stack_address state.rsp (offset := 120) (by decide)
    rw [addr] at value
    exact value
  have countU : u.regValue .rdx = BitVec.ofNat 64 1 := stores.2.2.2.2.2.2.2.2.2.2.2
  have blockAddress : hmacBase initial = stackPtr initial - BitVec.ofNat 64 400 := by
    have addr := Standard.stack_address state.rsp (offset := 120) (by decide)
    rw [show rspOf s = frameBase initial from state.rsp] at addr
    exact addr
  have blockU := inner_hasBytes_of_frame ctx stageFrame (offset := 400) (len := 64)
    (by decide) (by decide) (by decide) (by decide) (by simpa only [blockAddress] using block)
  have packed : ∀ j < 4, memLoad u.external
      (stackPtr initial - BitVec.ofNat 64 464 + BitVec.ofNat 64 (8*j)) 64 = ivWords[j]! := by
    intro j hj
    rw [← Standard.stack_address state.rsp (offset := 56) (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · have word := stores.2.2.2.2.2.2.2.1
      change memLoad u.external _ 64 = _ at word
      have iv := (iv_loaded state.loaded 0 (by decide)).2
      simp only [ivWords, List.getElem!_cons_zero,
        Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at iv
      simpa only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        rspOf, Operand.read, BitVec.setWidth_eq, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat, BitVec.add_zero] using word.trans iv
    · have word := stores.2.2.2.2.2.2.1
      change memLoad u.external _ 64 = _ at word
      have iv := (iv_loaded state.loaded 1 (by decide)).2
      simp only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at iv
      simpa only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        rspOf, Operand.read, BitVec.setWidth_eq, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat, BitVec.add_zero] using word.trans iv
    · have word := stores.2.2.2.2.2.1
      change memLoad u.external _ 64 = _ at word
      have iv := (iv_loaded state.loaded 2 (by decide)).2
      simp only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at iv
      simpa only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        rspOf, Operand.read, BitVec.setWidth_eq, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat, BitVec.add_zero] using word.trans iv
    · have word := stores.2.2.2.2.1
      change memLoad u.external _ 64 = _ at word
      have iv := (iv_loaded state.loaded 3 (by decide)).2
      simp only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at iv
      simpa only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        rspOf, Operand.read, BitVec.setWidth_eq, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat, BitVec.add_zero] using word.trans iv
  have hashU : HashStateAt u (stackPtr initial - BitVec.ofNat 64 464)
      Hkdf.Proofs.NIST.SHA256.initialHash :=
    Key.Hash.Initialize.hashStateAt_initialHash_of_packedWords
      (Standard.stack_readable ctx stateU.toState (by decide) (by decide)) packed
  obtain ⟨v, callRun, readyV, runningV, callEffect, callFrame, rspV, retV⟩ :=
    inner_call ctx stateU readyU effect.rip
  have inputV : v.regValue .rsi = stackPtr initial - BitVec.ofNat 64 400 :=
    (callEffect.agrees.read (n := 64) (r := 6)
      (by simp [X86Proofs.callEffect, pushEffect_components])).trans inputU
  have outputV : v.regValue .rdi = stackPtr initial - BitVec.ofNat 64 464 :=
    (callEffect.agrees.read (n := 64) (r := 7)
      (by simp [X86Proofs.callEffect, pushEffect_components])).trans outputU
  have countV : v.regValue .rdx = BitVec.ofNat 64 1 :=
    (callEffect.agrees.read (n := 64) (r := 2)
      (by simp [X86Proofs.callEffect, pushEffect_components])).trans countU
  have blockV := inner_hasBytes_of_frame ctx callFrame (offset := 400) (len := 64)
    (by decide) (by decide) (by decide) (by decide) blockU
  have hashV := Hkdf.Proofs.Wrapper.hashState_of_bytes hashU
    (inner_frame_agrees ctx callFrame (offset := 464) (len := 32)
      (by decide) (by decide) (by decide) (by decide))
  have pre := hash_compression_pre ctx (by decide) (by decide) runningV callEffect.rip
    rspV outputV inputV
    (by rw [retV]; exact inProgram_of_textOffset 0x150b (by decide)) countV blockV hashV
  have pushed : pushAddr u = stackPtr initial - BitVec.ofNat 64 528 := by
    change stackPtr u - 8 = _
    rw [show stackPtr u = frameBase initial from stateU.rsp]
    change stackPtr initial - BitVec.ofNat 64 520 - BitVec.ofNat 64 8 = _
    rw [BitVec.sub_sub]
    rfl
  have bounded : _root_.Crypto.StoreTrace decode (returnBoundary initial) s 12
      (fun a => (stackPtr initial).toNat - 1792 ≤ a.toNat ∧ a.toNat < (stackPtr initial).toNat) := by
    apply trace.mono
    rintro a ⟨w, member, covers⟩
    obtain ⟨region, inRegions, contains⟩ := writes w.component
      (List.mem_append_left _ (List.mem_map_of_mem member)) a covers
    exact hash_write_regions_below_entry (hashOffset := 464) (hashBytes := 40) ctx (by decide) region inRegions a.toNat contains
  have writableU : MemWritable u (pushAddr u) 8 := by
    rw [pushed]
    exact CallFrame.stack_writable8 ctx.call.stack (ctx.call.stackSeparation.2 _ (by simp)).2
      stateU.allocated (by decide) (by decide)
  obtain ⟨t, picked, result⟩ := compress stageRun bounded effect.rip writableU pushed callRun rspV outputV inputV pre
  have resultFrame := hash_compression_frame ctx (by decide) rspV outputV result.frame
  have laterFrame := memoryWriteFrame_trans (inner_frame_mono callFrame (by decide : 0 ≤ 32)) resultFrame
  have fullFrame := memoryWriteFrame_trans stageFrame (inner_frame_mono laterFrame (by decide : 32 ≤ 40))
  have runningT := runningV.of_callee result.toCalleeResult
    (by intro region member a contains
        exact ⟨Stack.region initial hkdfSha256Extract.minStackBytes, by simp,
          stack_layout_within ctx.call.stack innerCallLayout rspV outputV region member a contains⟩)
  have rspT : t.regValue .rsp = frameBase initial := by rw [result.rsp, retV]
  have stateT := inner_preserved_of_frame ctx state runningT fullFrame rspT
  have blockT := inner_hasBytes_of_frame ctx fullFrame (offset := 400) (len := 64)
    (by decide) (by decide) (by decide) (by decide) (by simpa only [blockAddress] using block)
  have hashT : HashStateAt t (frameBase initial + 56)
      (compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash
        (HMAC.xorPad (HMAC.keyBlock (saltKey salt)) 0x36)) := by
    change HashStateAt t (frameBase initial + BitVec.ofNat 64 56) _
    have value := result.hashWords
    rw [outputV] at value
    have addr := Standard.stack_address state.rsp (offset := 56) (by decide)
    rw [show rspOf s = frameBase initial from state.rsp] at addr
    rw [addr]
    exact value
  have countWordU : memLoad u.external (stackPtr initial - BitVec.ofNat 64 432) 64 = 1 := by
    have word := stores.2.2.2.2.2.2.2.2.1
    change memLoad u.external (rspOf s + BitVec.ofNat 64 88) 64 = 1 at word
    have addr := Standard.stack_address state.rsp (offset := 88) (by decide)
    rw [addr] at word
    exact word
  have countWordT := (CallFrame.agrees_memLoad
    (inner_frame_agrees ctx laterFrame (offset := 432) (len := 8)
      (by decide) (by decide) (by decide) (by decide))).trans countWordU
  have countT : loadBytes t.external (frameBase initial + 88) 8 = .ok 1 := by
    change loadBytes t.external (frameBase initial + BitVec.ofNat 64 88) 8 = .ok 1
    have bytes := Bytes.of_memLoad (n := 64)
      (Standard.stack_readable ctx stateT.toState (offset := 432) (len := 8) (by decide) (by decide)).mem
    rw [countWordT] at bytes
    have addr := Standard.stack_address state.rsp (offset := 88) (by decide)
    rw [show rspOf s = frameBase initial from state.rsp] at addr
    rw [addr]
    exact bytes.loadBytes64
  have ivs : t.regValue .rbx = 0x5be0cd191f83d9ab ∧
      t.regValue .r14 = 0x9b05688c510e527f ∧ t.regValue .r12 = 0xa54ff53a3c6ef372 ∧
      t.regValue .r13 = 0xbb67ae856a09e667 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have same : t.regValue .rbx = u.regValue .rbx :=
        (result.abi.1 .rbx (by simp)).trans
          (callEffect.agrees.read (n := 64) (r := 3)
            (by simp [X86Proofs.callEffect, pushEffect_components]))
      rw [same]
      have iv := (iv_loaded state.loaded 3 (by decide)).2
      simp only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at iv
      exact stores.1.trans iv
    · have same : t.regValue .r14 = u.regValue .r14 :=
        (result.abi.1 .r14 (by simp)).trans
          (callEffect.agrees.read (n := 64) (r := 14)
            (by simp [X86Proofs.callEffect, pushEffect_components]))
      rw [same]
      have iv := (iv_loaded state.loaded 2 (by decide)).2
      simp only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at iv
      exact stores.2.1.trans iv
    · have same : t.regValue .r12 = u.regValue .r12 :=
        (result.abi.1 .r12 (by simp)).trans
          (callEffect.agrees.read (n := 64) (r := 12)
            (by simp [X86Proofs.callEffect, pushEffect_components]))
      rw [same]
      have iv := (iv_loaded state.loaded 1 (by decide)).2
      simp only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at iv
      exact stores.2.2.1.trans iv
    · have same : t.regValue .r13 = u.regValue .r13 :=
        (result.abi.1 .r13 (by simp)).trans
          (callEffect.agrees.read (n := 64) (r := 13)
            (by simp [X86Proofs.callEffect, pushEffect_components]))
      rw [same]
      have iv := (iv_loaded state.loaded 0 (by decide)).2
      simp only [ivWords, List.getElem!_cons_zero,
        Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at iv
      exact stores.2.2.2.1.trans iv
  refine ⟨t, picked, supportedMachine_readyToStep result.machine, ?_⟩
  refine ⟨⟨stateT, hashT, countT, ivs⟩, ?_, ?_⟩
  · rw [result.rip, retV]
  · simpa only [blockAddress] using blockT

theorem outer_pad_exact [Bindings] {initial s : RamState}
    {salt : Option ByteArray} {inputs : Array Input}
    (ctx : Standard.Context initial salt inputs) (ready : ReadyToStep s)
    (state : InnerHashed initial s salt) :
    ∃ u t, Advances (returnBoundary initial) 1 s u ∧ u.RIP = 0x20001510 ∧
      Pad.Pre .v101510 (returnBoundary initial) u (Standard.hmacBase initial)
        (HMAC.xorPad (HMAC.keyBlock (Standard.saltKey salt)) 0x36) ∧
      Advances (returnBoundary initial) 112 u t ∧ ReadyToStep t ∧ OuterReady initial t salt := by
  have outside := (Standard.returnBoundary_valid ctx).2.2
  have pointer : Standard.hmacBase initial = stackPtr initial - 400 := by
    change stackPtr initial - 520 + 120 = stackPtr initial - 400
    bv_omega
  have avoid : (Stack.region initial hkdfSha256Extract.minStackBytes).Avoids
      (fun a ↦ InProgram a ∨ Hkdf.Proofs.Program.InPageTables a) :=
    (ctx.call.stackSeparation.2 _ (by simp)).2
  obtain ⟨u, move, readyU, effect⟩ := (mov_r32_imm32_effect_step 0x2000150b 0xb8
    (by decide) 3).advances ready
    (programText_slice (programLoaded_codeIn state.loaded) 0x150b
      [0xb8,3,0,0,0] (by decide) (by decide +kernel)) state.rip
    (boundary_ne_program outside (inProgram_of_textOffset 0x1510 (by decide)))
  have moveFrame : AgreesExcept [.reg 0, .rip] s u := effect.agrees
  have moved : AgreesExcept (Pad.components (Standard.hmacBase initial)) s u :=
    moveFrame.mono (by simp [Pad.components])
  have memory : u.external = s.external := moveFrame.external (by simp [Component.Covers])
  have runningU := state.toRunning.of_agrees move readyU moveFrame (by
    intro c hc a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ha.elim) (by
      intro region member a contains inside
      have equal : region = Stack.region initial hkdfSha256Extract.minStackBytes := by
        simpa using member
      subst region
      exact avoid a contains (.inl inside)) (by simp)
  have rspU : u.regValue .rsp = Standard.frameBase initial :=
    (moveFrame.read (n := 64) (r := 4) (by simp)).trans state.rsp
  have writable := Common.Machine.stack_writable ctx.call.stack
    (used := 400) (by decide +kernel) avoid
  have converted : Refine.Writable Extracted.programImage initial.external
      (Standard.hmacBase initial) (400 + 8) := by
    rw [pointer]
    exact writable
  have bufferWritable : Refine.Writable Extracted.programImage initial.external
      (Standard.hmacBase initial) 64 :=
    converted.sub (Nat.le_refl _) (by omega)
  have pre : Pad.Pre .v101510 (returnBoundary initial) u (Standard.hmacBase initial)
      (HMAC.xorPad (HMAC.keyBlock (Standard.saltKey salt)) 0x36) := {
    machine := runningU.machine
    loaded := runningU.loaded
    directionFlag := runningU.directionFlag
    outside := outside
    rip := effect.rip
    index := effect.writes
    base := by
      change Standard.frameBase initial + 120 = u.regValue .rsp + 120
      rw [rspU]
    bytes := by rw [memory]; exact state.block
    writable := ⟨⟨bufferWritable.readable.low,
      fun i hi ↦ runningU.allocated _ (bufferWritable.readable.present i hi)⟩,
      bufferWritable.tables, bufferWritable.notCode⟩ }
  obtain ⟨t, loop, readyT, ripT, _, loopFrame, stored⟩ :=
    Pad.contract_exact pre readyU outside
  have frame := Pad.agrees_trans moved loopFrame
  have bufferFrame := frame.memoryWriteFrame (Pad.writesWithin bufferWritable.readable.low)
  have writes : WritesWithin (Pad.components (Standard.hmacBase initial))
      #v[Stack.region initial hkdfSha256Extract.minStackBytes] := by
    rw [pointer]
    intro c hc a ha
    simp only [Pad.components, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ha.elim
    · exact ha.elim
    · exact ⟨Stack.region initial hkdfSha256Extract.minStackBytes, by simp,
        Hkdf.Proofs.Common.Machine.stackRegion_contains_sub ctx.call.stack.2.2.1
          (by decide +kernel) (by decide) ha⟩
    · exact ha.elim
  have run := move.trans loop
  have final := state.toRunning.of_agrees run readyT frame writes (by
    intro region member a contains inside
    have equal : region = Stack.region initial hkdfSha256Extract.minStackBytes := by
      simpa using member
    subst region
    exact avoid a contains (.inl inside)) (by simp [Pad.components])
  have rspT : t.regValue .rsp = Standard.frameBase initial :=
    (frame.read (n := 64) (r := 4) (by simp [Pad.components])).trans state.rsp
  have preserved := state.toPreserved.of_buffer_frame final bufferFrame rspT
  have hashAddress : Standard.frameBase initial + 56 = stackPtr initial - 464 := by
    change stackPtr initial - 520 + 56 = stackPtr initial - 464
    bv_omega
  have countAddress : Standard.frameBase initial + 88 = stackPtr initial - 432 := by
    change stackPtr initial - 520 + 88 = stackPtr initial - 432
    bv_omega
  have hashSame : (Component.mem (Standard.frameBase initial + 56) 32).Agrees s t := by
    rw [hashAddress]
    exact Standard.buffer_frame_agrees bufferFrame (by decide) (by
      unfold OffsetsApart; decide +kernel)
  have countSame : (Component.mem (Standard.frameBase initial + 88) 8).Agrees s t := by
    rw [countAddress]
    exact Standard.buffer_frame_agrees bufferFrame (by decide) (by
      unfold OffsetsApart; decide +kernel)
  refine ⟨u, t, move, effect.rip, pre, loop, readyT, ⟨⟨preserved, ?_, ?_, ?_⟩, ripT, ?_⟩⟩
  · exact Hkdf.Proofs.Wrapper.hashState_of_bytes state.innerHash hashSame
  · exact (agrees_loadBytes countSame).trans state.innerBlocks
  · rcases state.ivRegisters with ⟨rbx, r14, r12, r13⟩
    exact ⟨(frame.read (n := 64) (r := 3) (by simp [Pad.components])).trans rbx,
      (frame.read (n := 64) (r := 14) (by simp [Pad.components])).trans r14,
      (frame.read (n := 64) (r := 12) (by simp [Pad.components])).trans r12,
      (frame.read (n := 64) (r := 13) (by simp [Pad.components])).trans r13⟩
  · simpa only [Pad.layout, Pad.xorPad_inner_to_outer] using stored

theorem outer_hash_with [Bindings] {initial s : RamState}
    {salt : Option ByteArray} {inputs : Array Input}
    (ctx : Standard.Context initial salt inputs) (ready : ReadyToStep s)
    (state : OuterReady initial s salt)
    (decode : RamState → Option (List Write))
    (registered : _root_.Crypto.BlockRow.Checked decode outerRows)
    (selected : RamState → Prop)
    (compress : ∀ {u c : RamState} {hash : Array UInt32} {bytes : ByteArray},
      Advances (returnBoundary initial) 8 s u →
      _root_.Crypto.StoreTrace decode (returnBoundary initial) s 8
        (fun a => (stackPtr initial).toNat - 1792 ≤ a.toNat ∧ a.toNat < (stackPtr initial).toNat) →
      u.RIP = 0x2000155a → MemWritable u (pushAddr u) 8 → pushAddr u = stackPtr initial - BitVec.ofNat 64 528 →
      Advances (returnBoundary initial) 1 u c → stackPtr c = stackPtr initial - BitVec.ofNat 64 528 →
      c.regValue .rdi = stackPtr initial - BitVec.ofNat 64 504 →
      c.regValue .rsi = stackPtr initial - BitVec.ofNat 64 400 →
      Common.SHA256.CompressionPre c (returnBoundary initial) hash bytes 1 →
      ∃ t, selected t ∧ Common.SHA256.CompressionResult c t (returnBoundary initial) hash bytes) :
    ∃ t, selected t ∧ ReadyToStep t ∧ CompressedPads initial t salt := by
  obtain ⟨u, stageRun, readyU, _, effect, trace⟩ :=
    outer_stage_run_checked (returnBoundary initial) (Standard.returnBoundary_valid ctx).2.2 decode registered
      s ready (programText_slice (programLoaded_codeIn state.loaded) 0x152e outerBytes
        (by decide) (by decide +kernel)) (outer_pre ctx state)
  have writes : WritesWithin (outerEffect s).components (innerWriteRegions initial 40 504) := by
    intro c hc a ha
    simp only [outerEffect, Effect.components, List.map_cons, List.map_nil, Write.component,
      Operand.component, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    all_goals refine ⟨⟨(stackPtr initial - BitVec.ofNat 64 504).toNat, 40⟩,
      by simp [innerWriteRegions], ?_⟩
    all_goals
      exact hash_output_memory (hashBytes := 40) ctx state.toPreserved
        (by decide) (by decide) (by decide) ha
  have stageFrame := effect.agrees.memoryWriteFrame writes
  have runningU := state.toRunning.of_agrees stageRun readyU effect.agrees
    (by intro c hc a ha
        obtain ⟨region, member, contains⟩ := writes c hc a ha
        exact ⟨Stack.region initial hkdfSha256Extract.minStackBytes, by simp,
          hash_write_regions_within (hashOffset := 504) (hashBytes := 40) ctx (by decide)
            region member a.toNat contains⟩)
    (by intro region member a contains inside
        exact (ctx.call.stackSeparation.2 region (by simpa using member)).2 a contains (.inl inside))
    (by simp [outerEffect, Effect.components, Write.component, Operand.component])
  have rspU : u.regValue .rsp = frameBase initial :=
    (effect.agrees.read (n := 64) (r := 4)
      (by simp [outerEffect, Effect.components, Write.component, Operand.component])).trans state.rsp
  have stateU := inner_preserved_of_frame ctx state.toPreserved runningU stageFrame rspU
  have stores := effect.writes
  simp only [outerEffect, Write.AllHold] at stores
  have outputU : u.regValue .rdi = stackPtr initial - BitVec.ofNat 64 504 := by
    have value : (Operand.reg 7 : Operand 64).read u = rspOf s + BitVec.ofNat 64 16 :=
      stores.2.2.2.2.2.1
    rw [Standard.stack_address state.rsp (offset := 16) (by decide)] at value
    exact value
  have inputU : u.regValue .rsi = stackPtr initial - BitVec.ofNat 64 400 := by
    have value : (Operand.reg 6 : Operand 64).read u = rspOf s + BitVec.ofNat 64 120 :=
      stores.2.2.2.2.2.2.1
    rw [Standard.stack_address state.rsp (offset := 120) (by decide)] at value
    exact value
  have countU : u.regValue .rdx = BitVec.ofNat 64 1 := stores.2.2.2.2.2.2.2
  have address (offset : Nat) (bound : offset ≤ 520) :
      frameBase initial + BitVec.ofNat 64 offset =
        stackPtr initial - BitVec.ofNat 64 (520-offset) := by
    have addr := Standard.stack_address state.rsp (offset := offset) bound
    rw [show rspOf s = frameBase initial from state.rsp] at addr
    exact addr
  have blockAddress : hmacBase initial = stackPtr initial - BitVec.ofNat 64 400 :=
    address 120 (by decide)
  have blockU := inner_hasBytes_of_frame ctx stageFrame (offset := 400) (len := 64)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa only [blockAddress] using state.block)
  have packed : ∀ j < 4, memLoad u.external
      (stackPtr initial - BitVec.ofNat 64 504 + BitVec.ofNat 64 (8*j)) 64 = ivWords[j]! := by
    intro j hj
    rw [← Standard.stack_address state.rsp (offset := 16) (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · have word := stores.2.2.2.1
      change memLoad u.external _ 64 = _ at word
      simpa only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
        using word.trans state.ivRegisters.2.2.2
    · have word := stores.2.2.1
      change memLoad u.external _ 64 = _ at word
      simpa only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
        using word.trans state.ivRegisters.2.2.1
    · have word := stores.2.1
      change memLoad u.external _ 64 = _ at word
      simpa only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
        using word.trans state.ivRegisters.2.1
    · have word := stores.1
      change memLoad u.external _ 64 = _ at word
      simpa only [ivWords, List.getElem!_cons_zero, List.getElem!_cons_succ,
        Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
        using word.trans state.ivRegisters.1
  have hashU : HashStateAt u (stackPtr initial - BitVec.ofNat 64 504)
      Hkdf.Proofs.NIST.SHA256.initialHash :=
    Key.Hash.Initialize.hashStateAt_initialHash_of_packedWords
      (Standard.stack_readable ctx stateU.toState (by decide) (by decide)) packed
  obtain ⟨v, callRun, readyV, runningV, callEffect, callFrame, rspV, retV⟩ :=
    hash_call ctx stateU readyU effect.rip
      (call_rel32_effect_step 0x2000155a 0x8061 (by decide))
      (programText_slice (programLoaded_codeIn stateU.loaded) 0x155a _
        (by decide) (by decide +kernel))
      (Standard.stack_codeApart ctx (codeOffset := 0x155a)
        (by decide) (by decide) (by decide))
  have inputV : v.regValue .rsi = stackPtr initial - BitVec.ofNat 64 400 :=
    (callEffect.agrees.read (n := 64) (r := 6)
      (by simp [X86Proofs.callEffect, pushEffect_components])).trans inputU
  have outputV : v.regValue .rdi = stackPtr initial - BitVec.ofNat 64 504 :=
    (callEffect.agrees.read (n := 64) (r := 7)
      (by simp [X86Proofs.callEffect, pushEffect_components])).trans outputU
  have countV : v.regValue .rdx = BitVec.ofNat 64 1 :=
    (callEffect.agrees.read (n := 64) (r := 2)
      (by simp [X86Proofs.callEffect, pushEffect_components])).trans countU
  have blockV := inner_hasBytes_of_frame ctx callFrame (offset := 400) (len := 64)
    (by decide) (by decide) (by decide) (by decide) blockU
  have hashV := Hkdf.Proofs.Wrapper.hashState_of_bytes hashU
    (inner_frame_agrees ctx callFrame (offset := 504) (len := 32)
      (by decide) (by decide) (by decide) (by decide))
  have pre := hash_compression_pre ctx (by decide) (by decide) runningV callEffect.rip
    rspV outputV inputV (by rw [retV]; exact inProgram_of_textOffset 0x155f (by decide))
    countV blockV hashV
  have pushed : pushAddr u = stackPtr initial - BitVec.ofNat 64 528 := by
    change stackPtr u - 8 = _
    rw [show stackPtr u = frameBase initial from stateU.rsp]
    change stackPtr initial - BitVec.ofNat 64 520 - BitVec.ofNat 64 8 = _
    rw [BitVec.sub_sub]
    rfl
  have bounded : _root_.Crypto.StoreTrace decode (returnBoundary initial) s 8
      (fun a => (stackPtr initial).toNat - 1792 ≤ a.toNat ∧ a.toNat < (stackPtr initial).toNat) := by
    apply trace.mono
    rintro a ⟨w, member, covers⟩
    obtain ⟨region, inRegions, contains⟩ := writes w.component
      (List.mem_append_left _ (List.mem_map_of_mem member)) a covers
    exact hash_write_regions_below_entry (hashOffset := 504) (hashBytes := 40) ctx (by decide) region inRegions a.toNat contains
  have writableU : MemWritable u (pushAddr u) 8 := by
    rw [pushed]
    exact CallFrame.stack_writable8 ctx.call.stack (ctx.call.stackSeparation.2 _ (by simp)).2
      stateU.allocated (by decide) (by decide)
  obtain ⟨t, picked, result⟩ := compress stageRun bounded effect.rip writableU pushed callRun rspV outputV inputV pre
  have resultFrame := hash_compression_frame ctx (by decide) rspV outputV result.frame
  have laterFrame := memoryWriteFrame_trans (hash_zero_frame callFrame) resultFrame
  have fullFrame := memoryWriteFrame_trans stageFrame
    (inner_frame_mono laterFrame (by decide : 32 ≤ 40))
  have runningT := runningV.of_callee result.toCalleeResult
    (by intro region member a contains
        exact ⟨Stack.region initial hkdfSha256Extract.minStackBytes, by simp,
          stack_layout_within ctx.call.stack (hashCallLayout 504 (by decide))
            rspV outputV region member a contains⟩)
  have rspT : t.regValue .rsp = frameBase initial := by rw [result.rsp, retV]
  have stateT := inner_preserved_of_frame ctx state.toPreserved runningT fullFrame rspT
  have hashT : HashStateAt t (frameBase initial + 16)
      (compressBlocks Hkdf.Proofs.NIST.SHA256.initialHash
        (HMAC.xorPad (HMAC.keyBlock (saltKey salt)) 0x5c)) := by
    change HashStateAt t (frameBase initial + BitVec.ofNat 64 16) _
    have value := result.hashWords
    rw [outputV] at value
    rw [address 16 (by decide)]
    exact value
  have countWordU : memLoad u.external (stackPtr initial - BitVec.ofNat 64 472) 64 = 1 := by
    have word := stores.2.2.2.2.1
    change memLoad u.external (rspOf s + BitVec.ofNat 64 48) 64 = 1 at word
    rw [Standard.stack_address state.rsp (offset := 48) (by decide)] at word
    exact word
  have countWordT := (CallFrame.agrees_memLoad
    (inner_frame_agrees ctx laterFrame (offset := 472) (len := 8)
      (by decide) (by decide) (by decide) (by decide))).trans countWordU
  have countT : loadBytes t.external (frameBase initial + 48) 8 = .ok 1 := by
    change loadBytes t.external (frameBase initial + BitVec.ofNat 64 48) 8 = .ok 1
    have bytes := Bytes.of_memLoad (n := 64)
      (Standard.stack_readable ctx stateT.toState (offset := 472) (len := 8)
        (by decide) (by decide)).mem
    rw [countWordT] at bytes
    rw [address 48 (by decide)]
    exact bytes.loadBytes64
  have innerHash := Hkdf.Proofs.Wrapper.hashState_of_bytes state.innerHash
    (by change (Component.mem (frameBase initial + BitVec.ofNat 64 56) 32).Agrees s t
        rw [address 56 (by decide)]
        exact inner_frame_agrees ctx fullFrame (by decide) (by decide) (by decide) (by decide))
  have innerBlocks : loadBytes t.external (frameBase initial + 88) 8 = .ok 1 := by
    apply Eq.trans _ state.innerBlocks
    apply CallFrame.agrees_loadBytes
    change (Component.mem (frameBase initial + BitVec.ofNat 64 88) 8).Agrees s t
    rw [address 88 (by decide)]
    exact inner_frame_agrees ctx fullFrame (by decide) (by decide) (by decide) (by decide)
  refine ⟨t, picked, supportedMachine_readyToStep result.machine, ?_⟩
  refine ⟨stateT, ?_, innerHash, innerBlocks, hashT, countT⟩
  rw [result.rip, retV]
  rfl

end Hkdf.Proofs.Standard.Initialization
