import Hkdf.Proofs.Standard.Traced.Update.Hooks

set_option autoImplicit false

namespace Hkdf.Proofs.Standard.Update

open Hkdf.Spec Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine

theorem start_with [Bindings] {initial s : RamState}
    {salt : Option ByteArray} {inputs : Array Input}
    (ctx : Context initial salt inputs) (ready : ReadyToStep s)
    (initialized : Initialized initial s salt)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      ((inputs.size = 0 ∧ Completed initial t salt inputs) ∨
        LoopState initial t salt inputs 0) := by
  have outside := (returnBoundary_valid ctx).2.2
  have readable : MemReadable s (stackPtr s + 8) 8 := by
    change MemReadable s (rspOf s + BitVec.ofNat 64 8) 8
    rw [stack_address initialized.rsp (offset := 8) (by decide)]
    exact stack_readable ctx initialized.toState (by decide) (by decide)
  obtain ⟨u, run, readyU, target, frame⟩ := dispatch ready initialized.loaded outside
    initialized.rip readable
  have selU := hooks.dispatch sel initialized run target
  have buffered := buffered_of_noMem ctx initialized.toBuffered run readyU frame
    (by simp [Component.Covers]) (by simp) (by simp)
  have word : memLoad s.external (stackPtr s + 8) 64 = initial.regValue .rsi := by
    change memLoad s.external (s.regValue .rsp + 8) 64 = _
    rw [initialized.rsp]
    exact initialized.inputCount
  have zero : memLoad s.external (stackPtr s + 8) 64 = 0 ↔ inputs.size = 0 := by
    rw [word]
    constructor
    · intro h
      rw [← ctx.call.countArgumentMatchesInputs, h]
      rfl
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [ctx.call.countArgumentMatchesInputs, h]
      rfl
  simp only [zero] at target
  by_cases empty : inputs.size = 0
  · have all : concatenation inputs = ByteArray.empty := by
      have eq : inputs = #[] := Array.eq_empty_of_size_eq_zero empty
      rw [eq]
      rfl
    exact ⟨2, u, run, selU, readyU, .inl ⟨empty, ⟨by simpa only [all] using buffered,
      by simpa only [empty, ↓reduceIte] using target⟩⟩⟩
  · have ripU : u.RIP = 0x2000160d := by simpa only [empty, ↓reduceIte] using target
    obtain ⟨t, next, readyT, ripT, index, copy, frameT⟩ :=
      enter_loop readyU buffered.loaded outside ripU
    have final := buffered_of_noMem ctx buffered next readyT frameT
      (by simp [Component.Covers]) (by simp) (by simp)
    refine ⟨5, t, run.trans next, hooks.enter selU buffered.toPreserved ripU next, readyT, .inr ?_⟩
    exact ⟨by simpa only [Hkdf.Proofs.Common.prefixConcatenation_zero] using final,
      ripT, index, copy, by omega⟩

theorem load_input_with [Bindings] {initial s : RamState} {salt : Option ByteArray}
    {inputs : Array Input} {index : Nat} (ctx : Context initial salt inputs)
    (input : LoopState initial s salt inputs index)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      Buffered initial t salt (Hkdf.Proofs.Common.prefixConcatenation inputs index) ∧
      t.RIP = 0x20001664 ∧ t.regValue .r13 = (inputs[index]'input.remaining).address ∧
      t.regValue .rbx = BitVec.ofNat 64 (inputs[index]'input.remaining).bytes.size ∧
      t.regValue .r15 = BitVec.ofNat 64
        ((Hkdf.Proofs.Common.prefixConcatenation inputs index).size % 64) ∧
      t.regValue .r14 = BitVec.ofNat 64 index ∧ t.regValue .r12 = 0x2000dd60 := by
  let i : Fin inputs.size := ⟨index, input.remaining⟩
  have pointer : MemReadable s (initial.regValue .rdi + BitVec.ofNat 64 (8 * index)) 8 := by
    have h := table_readable ctx.call input.frame
      (table := pointerTable initial inputs.size) (by simp)
      (ctx.call.pointerTableValid (by have := input.remaining; omega)) rfl i
      (ctx.call.ikmInMemory i).1
    simpa only [pointerTable, registerRegion, BitVec.ofNat_add, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, i] using h
  have length : MemReadable s (initial.regValue .rdx + BitVec.ofNat 64 (8 * index)) 8 := by
    have h := table_readable ctx.call input.frame
      (table := lengthTable initial inputs.size) (by simp)
      (ctx.call.lengthTableValid (by have := input.remaining; omega)) rfl i
      (ctx.call.ikmInMemory i).2.1
    simpa only [lengthTable, registerRegion, BitVec.ofNat_add, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, i] using h
  have shift : s.regValue .r14 <<< (3 : Nat) = BitVec.ofNat 64 (8 * index) := by
    rw [input.indexRegister, BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 index * BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have sp : rspOf s = frameBase initial := input.rsp
  have slot (offset : Nat) (small : offset ≤ 520) :
      rspOf s + BitVec.ofNat 64 offset =
        stackPtr initial - BitVec.ofNat 64 (520 - offset) :=
    stack_address input.rsp small
  have pre : LoadPre s := {
    rip := input.rip
    pointerSlot := by
      change MemReadable s (rspOf s + BitVec.ofNat 64 104) 8
      rw [slot 104 (by decide)]
      exact stack_readable ctx input.toState (by decide) (by decide)
    lengthSlot := by
      change MemReadable s (rspOf s + BitVec.ofNat 64 112) 8
      rw [slot 112 (by decide)]
      exact stack_readable ctx input.toState (by decide) (by decide)
    pointerEntry := by
      rw [sp, input.pointerTable, shift]
      exact pointer
    lengthEntry := by
      rw [sp, input.lengthTable, shift]
      exact length
    tailSlot := by
      change MemReadable s (rspOf s + BitVec.ofNat 64 183) 1
      rw [slot 183 (by decide)]
      exact stack_readable ctx input.toState (by decide) (by decide)
  }
  obtain ⟨t, run, ready, _, effect, _⟩ := load_run_checked (returnBoundary initial)
    (returnBoundary_valid ctx).2.2 _ (_root_.Crypto.BlockRow.ignore load_runRows).checked s
    (Hkdf.Proofs.Common.Machine.supportedMachine_readyToStep input.machine)
    (programText_slice (programLoaded_codeIn input.loaded) 0x1649 loadBytes
      (by decide +kernel) (by decide +kernel)) pre
  have frame : AgreesExcept [.reg 0, .reg 13, .reg 3, .reg 15, .rip] s t := effect.agrees
  have buffered := buffered_of_noMem ctx input.toBuffered run ready frame
    (by simp [Component.Covers]) (by simp) (by simp)
  have writes := effect.writes
  change t.regValue .rax = memLoad s.external (rspOf s + 112) 64 ∧
    t.regValue .r13 = memLoad s.external
      (memLoad s.external (rspOf s + 104) 64 + (s.regValue .r14 <<< (3 : Nat))) 64 ∧
    t.regValue .rbx = memLoad s.external
      (memLoad s.external (rspOf s + 112) 64 + (s.regValue .r14 <<< (3 : Nat))) 64 ∧
    t.regValue .r15 = (memLoad s.external (rspOf s + 183) 8).setWidth 64 at writes
  refine ⟨5, t, run, hooks.load sel input pointer length run, ready, buffered, effect.rip, ?_, ?_, ?_,
    (frame.read (n := 64) (r := 14) (by simp)).trans input.indexRegister,
    (frame.read (n := 64) (r := 12) (by simp)).trans input.copyRegister⟩
  · rw [writes.2.1, sp, input.pointerTable, shift]
    exact Hkdf.Proofs.Common.extract_input_pointer ctx.call input.frame i
  · rw [writes.2.2.1, sp, input.lengthTable, shift]
    exact Hkdf.Proofs.Common.extract_input_length ctx.call input.frame i
  · rw [writes.2.2.2]
    have tail := input.hmac.inner.tailLength
    have size : (Hkdf.Proofs.Common.HMAC.xorPad
        (Hkdf.Proofs.Common.HMAC.keyBlock (saltKey salt)) 0x36 ++
        Hkdf.Proofs.Common.prefixConcatenation inputs index).size % 64 =
        (Hkdf.Proofs.Common.prefixConcatenation inputs index).size % 64 := by
      rw [ByteArray.size_append, Hkdf.Proofs.Common.HMAC.xorPad_keyBlock_size]
      omega
    rw [size] at tail
    have addr : hmacBase initial + 63 = rspOf s + 183 := by
      rw [sp, hmacBase, BitVec.add_assoc]
      rfl
    rw [addr] at tail
    have bytes : Bytes s.external (rspOf s + 183) 1
        (storedByte (BitVec.ofNat 8
          ((Hkdf.Proofs.Common.prefixConcatenation inputs index).size % 64))) := by
      intro j hj
      have zero : j = 0 := by omega
      subst j
      simpa [storedByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (show (Hkdf.Proofs.Common.prefixConcatenation inputs index).size % 64 < 256 by omega)] using tail
    have word := Bytes.memLoad (n := 8) bytes (by decide) (by decide)
    rw [word]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

theorem prepare_case_exact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (outside : ¬ InProgram boundary.rip) (rip : s.RIP = 0x20001664) :
    ∃ t, Advances boundary 5 s t ∧ ReadyToStep t ∧
      t.RIP = (if (s.regValue .rbx).toNat < (64 - s.regValue .r15).toNat
        then 0x20001620 else 0x20001674) ∧
      t.regValue .rdx = 64 - s.regValue .r15 ∧
      t.regValue .rbp = s.regValue .rbx - (64 - s.regValue .r15) ∧
      AgreesExcept [.reg 2, .reg 5, .flags, .rip] s t := by
  obtain ⟨u, run, readyU, _, effect, _⟩ := prepare_run_checked boundary outside _
    (_root_.Crypto.BlockRow.ignore prepareRows).checked s ready
    (programText_slice (programLoaded_codeIn loaded) 0x1664 prepareBytes
      (by decide +kernel) (by decide +kernel)) rip
  have frame : AgreesExcept [.reg 2, .reg 5, .flags, .rip] s u := effect.agrees
  have codeU := frame.codeIn (by simp [Component.Covers]) (programLoaded_codeIn loaded)
  obtain ⟨t, step, readyT, jumped⟩ := jcc_rel8_effect_step 0x20001672 2 0xac u readyU
    (programText_slice codeU 0x1672 _ (by decide) (by decide +kernel))
    ⟨effect.rip, fun _ ↦ by crypto_decide_ram⟩
  have carry : (StatusFlags.ofRFLAGS u.RFLAGS).CF =
      decide ((s.regValue .rbx).toNat < (64 - s.regValue .r15).toNat) := by
    rw [effect.flags.1]
    change (s.regValue .rbx).ult (64 - s.regValue .r15) = _
    rw [BitVec.ult_eq_decide]
  have target : t.RIP =
      (if (s.regValue .rbx).toNat < (64 - s.regValue .r15).toNat
        then 0x20001620 else 0x20001674) := by
    rw [jumped.rip]
    change (if (StatusFlags.ofRFLAGS u.RFLAGS).CF then 0x20001620 else 0x20001674) = _
    rw [carry]
    simp only [decide_eq_true_eq]
  have next : Advances boundary 1 u t := by
    apply Advances.of_step step
    left
    rw [target]
    split
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1620 (by decide))
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1674 (by decide))
  have registers : u.regValue .rdx = 64 - s.regValue .r15 ∧
      u.regValue .rbp = s.regValue .rbx - (64 - s.regValue .r15) := effect.writes
  refine ⟨t, run.trans next, readyT, target,
    (jumped.agrees.read (n := 64) (r := 2) (by simp [jccEffect])).trans registers.1,
    (jumped.agrees.read (n := 64) (r := 5) (by simp [jccEffect])).trans registers.2, ?_⟩
  exact (frame.trans jumped.agrees).mono (by
    intro c hc
    simp only [jccEffect, branchEffect_components, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl | rfl) | rfl <;> simp)

theorem prepare_input_with [Bindings] {initial s : RamState} {salt : Option ByteArray}
    {inputs : Array Input} {index : Nat} (ctx : Context initial salt inputs)
    (state : LoopState initial s salt inputs index)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ short fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      PreparedInput initial t salt inputs index short := by
  obtain ⟨first, a, runA, selA, readyA, buffered, ripA, pointer, length, tail, ix, copy⟩ :=
    load_input_with ctx state selected hooks sel
  obtain ⟨t, runT, readyT, ripT, capacity, rest, frame⟩ :=
    prepare_case_exact readyA buffered.loaded (returnBoundary_valid ctx).2.2 ripA
  have current := buffered_of_noMem ctx buffered runT readyT frame
    (by simp [Component.Covers]) (by simp) (by simp)
  let position := (prefixConcatenation inputs index).size % 64
  let count := (inputs[index]'state.remaining).bytes.size
  have positionBound : position < 64 := Nat.mod_lt _ (by decide)
  have countBound : count < 2^32 := extract_input_bound ctx.call ⟨index, state.remaining⟩
  have cap : 64 - a.regValue .r15 = BitVec.ofNat 64 (64 - position) := by
    rw [tail]
    have h : (64 : BitVec 64) - BitVec.ofNat 64 position =
        BitVec.ofNat 64 (64 - position) :=
      BitVec.ofNat_sub_ofNat_of_le 64 position (by omega) (by omega)
    exact h
  rw [length, cap] at ripT rest
  rw [cap] at capacity
  have target : t.RIP = if count < 64 - position then 0x20001620 else 0x20001674 := by
    change t.RIP = if count % 2^64 < (64 - position) % 2^64 then _ else _ at ripT
    simpa only [Nat.mod_eq_of_lt (by omega : count < 2^64),
      Nat.mod_eq_of_lt (by omega : 64 - position < 2^64)] using ripT
  have selT := hooks.prepare selA buffered.toPreserved ripA runT (by
    rw [ripT]; split <;> simp)
  refine ⟨decide (count < 64 - position), first + 5, t, runA.trans runT, selT, readyT, {
    toBuffered := current
    remaining := state.remaining
    rip := by simpa only [decide_eq_true_eq] using target
    pointer := (frame.read (n := 64) (r := 13) (by simp)).trans pointer
    length := (frame.read (n := 64) (r := 3) (by simp)).trans length
    tail := (frame.read (n := 64) (r := 15) (by simp)).trans tail
    capacity := capacity
    rest := rest
    indexRegister := (frame.read (n := 64) (r := 14) (by simp)).trans ix
    copyRegister := (frame.read (n := 64) (r := 12) (by simp)).trans copy
    branch := ?_
  }⟩
  change if decide (count < 64 - position) then count < 64 - position
    else 64 - position ≤ count
  by_cases small : count < 64 - position
  · simp only [small, decide_true, ↓reduceIte]
  · simp only [small, decide_false, Bool.false_eq_true, ↓reduceIte]
    change 64 - position ≤ count
    omega

theorem finish_input_with [Bindings] {initial s : RamState} {salt : Option ByteArray}
    {inputs : Array Input} {index : Nat} {short : Bool}
    (ctx : Context initial salt inputs) (ready : ReadyToStep s)
    (state : InputDone initial s salt inputs index short)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      ((index + 1 = inputs.size ∧ Completed initial t salt inputs) ∨
        LoopState initial t salt inputs (index + 1)) := by
  have outside := (returnBoundary_valid ctx).2.2
  have incCode : CodeIn (codeRange (finishPC short) [0x49, 0xff, 0xc6]) s := by
    cases short
    · exact programText_slice (programLoaded_codeIn state.loaded) 0x1706 _
        (by decide) (by decide +kernel)
    · exact programText_slice (programLoaded_codeIn state.loaded) 0x163b _
        (by decide) (by decide +kernel)
  have afterInc : InProgram (finishPC short + 3) := by
    cases short
    · exact inProgram_of_textOffset 0x1709 (by decide)
    · exact inProgram_of_textOffset 0x163e (by decide)
  obtain ⟨u, incRun, incReady, inc⟩ :=
    (inc_r64_effect_step (finishPC short) 0x49 0xc6
      (by simp [RexWPrefix]) rfl rfl).advances ready incCode state.rip
      (boundary_ne_program outside afterInc)
  have incFrame : AgreesExcept [.reg 14, .flags, .rip] s u := inc.agrees
  have current := buffered_of_noMem ctx state.toBuffered incRun incReady incFrame
    (by simp [Component.Covers]) (by simp) (by simp)
  have indexU : u.regValue .r14 = BitVec.ofNat 64 (index + 1) := by
    have word : u.regValue .r14 = s.regValue .r14 + 1 := inc.writes
    rw [word, state.indexRegister, BitVec.ofNat_add]
    rfl
  have readable : MemReadable u (stackPtr u + 8) 8 := by
    change MemReadable u (rspOf u + BitVec.ofNat 64 8) 8
    rw [stack_address current.rsp (offset := 8) (by decide)]
    exact stack_readable ctx current.toState (by decide) (by decide)
  have countU : memLoad u.external (stackPtr u + 8) 64 = initial.regValue .rsi := by
    change memLoad u.external (u.regValue .rsp + 8) 64 = _
    rw [current.rsp]
    exact current.inputCount
  have cmpCode : CodeIn (codeRange (finishPC short + 3) [0x4c, 0x39, 0x74, 0x24, 8]) u := by
    cases short
    · exact programText_slice (programLoaded_codeIn current.loaded) 0x1709 _
        (by decide) (by decide +kernel)
    · exact programText_slice (programLoaded_codeIn current.loaded) 0x163e _
        (by decide) (by decide +kernel)
  have afterCmp : InProgram (finishPC short + 3 + 5) := by
    cases short
    · exact inProgram_of_textOffset 0x170e (by decide)
    · exact inProgram_of_textOffset 0x1643 (by decide)
  obtain ⟨v, cmpRun, cmpReady, cmp⟩ :=
    (cmp_m64_r64_effect_step (finishPC short + 3) 0x4c (by simp [RexWPrefix]) 6
      (.sib 4 none 0 (.d8 8)) (by decide) rfl rfl).advances incReady cmpCode
      ⟨inc.rip, by change MemReadable u (stackPtr u + 8) 8; exact readable⟩
      (boundary_ne_program outside afterCmp)
  have cmpFrame : AgreesExcept [.flags, .rip] u v := cmp.agrees
  have currentV := buffered_of_noMem ctx current cmpRun cmpReady cmpFrame
    (by simp [Component.Covers]) (by simp) (by simp)
  have countBound := input_count_bound ctx.call.pointerTableValid
  have indexBound : index + 1 < 2^64 := by have := state.remaining; omega
  have equalWords : (initial.regValue .rsi == BitVec.ofNat 64 (index + 1)) =
      decide (index + 1 = inputs.size) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro eq
      have natEq := congrArg BitVec.toNat eq
      rw [ctx.call.countArgumentMatchesInputs, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt indexBound] at natEq
      omega
    · intro eq
      apply BitVec.eq_of_toNat_eq
      rw [ctx.call.countArgumentMatchesInputs, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt indexBound, eq]
  have zero : (StatusFlags.ofRFLAGS v.RFLAGS).ZF = decide (index + 1 = inputs.size) := by
    have flags := cmp.flag .ZF
    change (StatusFlags.ofRFLAGS v.RFLAGS).ZF =
      (cmpSpec (memLoad u.external (stackPtr u + 8) 64) (u.regValue .r14)).ZF at flags
    rw [cmpSpec_ZF, countU, indexU] at flags
    exact flags.trans equalWords
  have branchCode : CodeIn (codeRange (finishPC short + 8)
      (0x0f :: jccOpcode32 (finishBranchCC short) :: immBytes 32 (finishBranchDisplacement short))) v := by
    cases short
    · exact programText_slice (programLoaded_codeIn currentV.loaded) 0x170e _
        (by decide) (by decide +kernel)
    · exact programText_slice (programLoaded_codeIn currentV.loaded) 0x1643 _
        (by decide) (by decide +kernel)
  have targetBound : (branchTarget (finishPC short + 8) 6
      ((finishBranchDisplacement short).signExtend 64)).toNat < 2^32 := by
    cases short <;> decide +kernel
  obtain ⟨w, branchStep, branchReady, branch⟩ :=
    jcc_rel32_effect_step (finishPC short + 8) (finishBranchCC short)
      (finishBranchDisplacement short) v cmpReady branchCode
      ⟨by cases short <;> exact cmp.rip, fun _ ↦ targetBound⟩
  have target : w.RIP = if index + 1 = inputs.size then
      (if short then 0x20001724 else 0x20001714) else 0x20001649 := by
    rw [branch.rip]
    cases short
    · change (if !(StatusFlags.ofRFLAGS v.RFLAGS).ZF then 0x20001649 else 0x20001714) = _
      rw [zero]
      by_cases last : index + 1 = inputs.size <;> simp [last]
    · change (if (StatusFlags.ofRFLAGS v.RFLAGS).ZF then 0x20001724 else 0x20001649) = _
      rw [zero]
      simp only [decide_eq_true_eq, ite_true]
  have branchRun : Advances (returnBoundary initial) 1 v w := by
    apply Advances.of_step branchStep
    left
    rw [target]
    split
    · cases short
      · exact boundary_ne_program outside (inProgram_of_textOffset 0x1714 (by decide))
      · exact boundary_ne_program outside (inProgram_of_textOffset 0x1724 (by decide))
    · exact boundary_ne_program outside (inProgram_of_textOffset 0x1649 (by decide))
  have branchFrame : AgreesExcept [.rip] v w := branch.agrees
  have selW := hooks.finish (short := short) sel state.toPreserved state.rip ((incRun.trans cmpRun).trans branchRun)
  have currentW := buffered_of_noMem ctx currentV branchRun branchReady branchFrame
    (by simp [Component.Covers]) (by simp) (by simp)
  by_cases last : index + 1 = inputs.size
  · have final : Buffered initial w salt (concatenation inputs) := by
      simpa only [last, prefixConcatenation_size] using currentW
    cases short
    · have jumpRip : w.RIP = 0x20001714 := by simpa [last] using target
      obtain ⟨t, run, readyT, jump⟩ :=
        (jmp_rel8_effect_step 0x20001714 0x0e (by decide)).advances branchReady
          (programText_slice (programLoaded_codeIn final.loaded) 0x1714 [0xeb, 0x0e]
            (by decide) (by decide +kernel)) jumpRip
          (boundary_ne_program outside (inProgram_of_textOffset 0x1724 (by decide)))
      have frame : AgreesExcept [.rip] w t := jump.agrees
      have finalT := buffered_of_noMem ctx final run readyT frame
        (by simp [Component.Covers]) (by simp) (by simp)
      exact ⟨4, t, ((incRun.trans cmpRun).trans branchRun).trans run, hooks.jump selW final.rsp (.inl jumpRip) run
        (fun h => absurd (jumpRip.symm.trans h) (by decide)), readyT,
        .inl ⟨last, ⟨finalT, jump.rip⟩⟩⟩
    · exact ⟨3, w, (incRun.trans cmpRun).trans branchRun, selW, branchReady,
        .inl ⟨last, ⟨final, by simpa [last] using target⟩⟩⟩
  · refine ⟨3, w, (incRun.trans cmpRun).trans branchRun, selW, branchReady, .inr
      ⟨currentW, ?_, ?_, ?_, by have := state.remaining; omega⟩⟩
    · simpa [last] using target
    · exact (branchFrame.read (n := 64) (r := 14) (by simp)).trans
        ((cmpFrame.read (n := 64) (r := 14) (by simp)).trans indexU)
    · exact ((incFrame.trans cmpFrame).trans branchFrame).read
        (n := 64) (r := 12) (by simp) |>.trans state.copyRegister

end Hkdf.Proofs.Standard.Update
