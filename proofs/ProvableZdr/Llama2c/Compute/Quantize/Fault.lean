import ProvableZdr.Llama2c.Compute.Quantize.StoreForms
import ProvableZdr.Llama2c.Compute.Quantize.Stack
import ProvableZdr.Llama2c.Compute.Quantize.Frozen
import ProvableZdr.Llama2c.Img.Evals16
import ProvableZdr.Llama2c.Img.Evals17
import ProvableZdr.Llama2c.Img.Evals18
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn
import ProvableZdr.Llama2c.BuildTokenizer.EncodeFaultCertificates
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Compute.Quantize

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.quantize

set_option maxRecDepth 16000

private theorem quantizeEntry : Img.image.entry "quantize" = some ⟨fn, Img.place_quantize⟩ :=
  Image.ofList_entry (code := Img.code) Img.namesNodup (e := ⟨fn, Img.place_quantize⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "quantize")) rfl

private theorem quantizeLookup : Img.image.func "quantize" = some (ir Img.place_quantize) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨fn, Img.place_quantize⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "quantize")) rfl

private theorem roundLookup :
    Img.image.func "roundf" = some (Img.Fn.roundf.ir (Musl.Libm.placement Img.place_quantize.sym "roundf")) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.roundf.fn, Img.place_roundf⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "roundf")) rfl

private noncomputable def quantizeMap (b i : Nat) :=
  (((Img.instrs.fn "quantize" ⟨fn, Img.place_quantize⟩ quantizeEntry).instrs b).drop i).2.map

private theorem knownAt {u : Thread KernelData} {b i r j} {x : Value}
    (name : u.fn = "quantize") (label : u.label = b) (index : u.index = i)
    (member : (r, j) ∈ quantizeMap b i) (scope : u.cursor.scope[j]? = some x) :
    Thread.RegIs Img.instrs.knows u r x := by
  obtain ⟨f, a, idx, c, s⟩ := u
  change f = "quantize" at name
  change a = b at label
  change idx = i at index
  subst f; subst a; subst idx
  refine ⟨j, ?_, scope⟩
  rw [Img.instrs.knows_of quantizeEntry]
  exact member

private theorem denied {m : KernelData} {p : BitVec 64} {n : Nat}
    (hole : (Memory.space m).mappingAt? 0 = none) (first : p.toNat < 4096) (positive : 0 < n) :
    ¬ Writable Img.image.code m p n := by
  intro yes
  obtain ⟨_, hit, _⟩ := yes.2.1 0 positive
  have same : (Memory.space m).mappingAt? (p.toNat + 0) = (Memory.space m).mappingAt? 0 := by
    change (Memory.space m).mapping? ((p.toNat + 0) / 4096) = (Memory.space m).mapping? 0
    rw [Nat.add_zero, Nat.div_eq_of_lt first]
  rw [same, hole] at hit
  contradiction

private theorem push8_get55 (v : Regs) (a0 a1 a2 a3 a4 a5 a6 a7 : Value) :
    ((((((((v.push a0).push a1).push a2).push a3).push a4).push a5).push a6).push a7)[55]? =
      some a0 := by
  simp only [Vector.getElem?_push, show Reg.count = 55 from rfl]
  rfl

private theorem push8_get9 (v : Regs) (a0 a1 a2 a3 a4 a5 a6 a7 : Value) :
    ((((((((v.push a0).push a1).push a2).push a3).push a4).push a5).push a6).push a7)[9]? =
      some v[9] := by
  simp only [Vector.getElem?_push, show Reg.count = 55 from rfl]
  change v[9]? = some v[9]
  exact Vector.getElem?_eq_getElem (by decide)

private theorem push5_get55 (v : Regs) (a0 a1 a2 a3 a4 : Value) :
    (((((v.push a0).push a1).push a2).push a3).push a4)[55]? = some a0 := by
  simp only [Vector.getElem?_push, show Reg.count = 55 from rfl]
  rfl

private theorem push5_get3 (v : Regs) (a0 a1 a2 a3 a4 : Value) :
    (((((v.push a0).push a1).push a2).push a3).push a4)[3]? = some v[3] := by
  simp only [Vector.getElem?_push, show Reg.count = 55 from rfl]
  change v[3]? = some v[3]
  exact Vector.getElem?_eq_getElem (by decide)

/-- Block 6 (`0x40193b..`) executes its four prefix instructions (`mov rax, [r14+8]`,
    `divss`, `xor r15d, r15d`, `movss [rsp+8], xmm1`) and stalls at index 4 (`0x401950`,
    `movss [rax + r9], xmm1`) when `qx->s = 0` and `r9 = 0`. -/
theorem scaleBlockFaultWithStore (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (b : Buffers)
    (sp : word v 4 = b.sp) (r9 : word v 9 = 0) (descReg : word v 14 = b.descriptor)
    (descRead : Readable m (b.descriptor + 8) 8)
    (scalesZero : memLoad m (b.descriptor + 8) 64 = 0)
    (mx : MxcsrMasked v)
    (divisor : Readable m (Img.place_quantize.pc code 41 + 8 +
      (Img.place_quantize.rel32 code 2).signExtend 64) 4)
    (slotW : Writable Img.image.code m (b.sp + 8) 4) :
    ∃ (u : Thread KernelData) (x : BitVec 32),
      StepsN Img.image 4 ⟨"quantize", 6, 0, ⟨v, b6 Img.place_quantize, m⟩, s⟩ u ∧
      u.cursor.store = memStore m (b.sp + 8) x ∧ u.stack = s ∧
      ∀ (frames : List (Frame KernelData)) (k : KernelData), (Memory.space k).mappingAt? 0 = none →
        Llama2c.BuildTokenizer.Encode.FaultAt 0x401950 0 ((u.withStack frames).withStore k) ∧
        Llama2c.BuildTokenizer.Represented.WordAt ((u.withStack frames).withStore k) 9 0 := by
  have steps : (ir Img.place_quantize).counts 6 = [2, 3, 2, 1, 1, 1] := rfl
  have descRead' : Readable m (Value.get 64 v[14] + 8) 8 := by
    change Readable m (word v 14 + 8) 8; rw [descReg]; exact descRead
  have scalesZero' : memLoad m (Value.get 64 v[14] + 8) 64 = 0 := by
    change memLoad m (word v 14 + 8) 64 = 0; rw [descReg]; exact scalesZero
  have slotW' : Writable Img.image.code m (Value.get 64 v[4] + 8) 4 := by
    change Writable Img.image.code m (word v 4 + 8) 4; rw [sp]; exact slotW
  have mx' : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  refine ⟨?_, ?_, StepsN.succ (b := ?u1) ?s0 (StepsN.succ (b := ?u2) ?s1
      (StepsN.succ (b := ?u3) ?s2 (StepsN.succ ?s3 (.zero _)))), ?mem, ?stack, ?_⟩
  case s0 =>
    rw [Thread.step_inside (F := ir Img.place_quantize) quantizeLookup (by change 1 < 6; decide)]
    dsimp only [Cursor.advance]
    simp only [steps, List.getElem_cons_zero, b6, Block.advance, dialect_eval, OpOn.eval_out_kernel]
    erw [exec_load_kernel (by intro t; rfl)]
    rw [ite_eq_left (by
      simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin, dite_eq_left, Reg.count,
        Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSignExtend, BitVec.reduceSetWidth, ↓reduceIte]
      exact descRead')]
  case s1 =>
    rw [Thread.step_inside (F := ir Img.place_quantize) quantizeLookup (by change 2 < 6; decide)]
    simp only [steps, List.getElem_cons_succ, List.getElem_cons_zero, Cursor.advance, Block.advance,
      dialect_eval, OpOn.eval_out_kernel, exec_fpMasked_kernel]
    rw [ite_eq_left (by
      simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin, dite_eq_left, Reg.count,
        Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSignExtend, BitVec.reduceSetWidth, ↓reduceIte]
      exact mx')]
    erw [exec_load_kernel (by intro t; simp [divssXmmM32Effect_components, Component.isMem])]
    rw [ite_eq_left (by
      simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin, dite_eq_left, Reg.count,
        Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSignExtend, BitVec.reduceSetWidth, ↓reduceIte]
      exact divisor)]
  case s2 =>
    rw [Thread.step_inside (F := ir Img.place_quantize) quantizeLookup (by change 3 < 6; decide)]
    simp only [steps, List.getElem_cons_succ, List.getElem_cons_zero, Cursor.advance, Block.advance,
      dialect_eval, OpOn.eval_out_kernel]
    erw [exec_rip_kernel (by intro t; simp [xorR32R32Effect_components, Component.isMem])]
    try rfl
  case s3 =>
    rw [Thread.step_inside (F := ir Img.place_quantize) quantizeLookup (by change 4 < 6; decide)]
    simp only [steps, List.getElem_cons_succ, List.getElem_cons_zero, Cursor.advance, Block.advance,
      dialect_eval]
    erw [exec_store_kernel (by intro t; simp only [movssM32XmmEffect_components]; rfl)]
    rw [ite_eq_left (by
      simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin, dite_eq_left, Reg.count,
        Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSignExtend, BitVec.reduceSetWidth, ↓reduceIte]
      exact slotW')]
  case mem =>
    simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin,
      dite_eq_left, Reg.count, Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSignExtend,
      BitVec.reduceSetWidth, ↓reduceIte]
    change memStore m (word v 4 + 8) _ = memStore m (b.sp + 8) _
    rw [sp]
  case stack => rfl
  intro frames k hole
  refine ⟨⟨?pc, ?base, ?stuck, hole⟩, ?idx⟩
  case pc =>
    change (Img.image.entry "quantize").map _ = _
    rw [quantizeEntry]
    change some (Img.place_quantize.pc code 44) = _
    rfl
  case base =>
    apply Llama2c.BuildTokenizer.Represented.wordAt (x := ⟨64, 0⟩)
    apply knownAt (b := 6) (i := 4) (r := 0) (j := 55) rfl rfl rfl (by decide +kernel)
    refine (push8_get55 v _ _ _ _ _ _ _ _).trans ?_
    congr 1
    simp (disch := decide) only [Fin.getElem_fin, Reg.count, Nat.reduceAdd, BitVec.reduceEq,
      cfg_eval, BitVec.reduceSignExtend, BitVec.reduceSetWidth, ↓reduceIte]
    change Value.mk 64 (memLoad m (Value.get 64 v[14] + 8) 64) = ⟨64, 0⟩
    rw [scalesZero']
  case idx =>
    rw [← r9]
    apply Llama2c.BuildTokenizer.Represented.wordAt (x := v[9])
    apply knownAt (b := 6) (i := 4) (r := 9) (j := 9) rfl rfl rfl (by decide +kernel)
    exact push8_get9 v _ _ _ _ _ _ _ _
  case stuck =>
    have no : ¬ Writable Img.image.code k 0 4 := denied hole (by decide) (by decide)
    rw [Thread.step_inside (F := ir Img.place_quantize) quantizeLookup (by change 5 < 6; decide)]
    simp only [steps, List.getElem_cons_succ, List.getElem_cons_zero, Thread.withStack, Thread.withStore,
      Cursor.advance, Block.advance, dialect_eval]
    erw [exec_store_kernel (by intro t; simp only [movssM32XmmEffect_components]; rfl)]
    rw [ite_eq_right (by
      simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin, dite_eq_left, dite_eq_right,
        reduceCtorEq, Reg.count, Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSignExtend,
        BitVec.reduceSetWidth, ↓reduceIte]
      change ¬ Writable Img.image.code k (memLoad m (Value.get 64 v[14] + 8) 64 + Value.get 64 v[9]) 4
      rw [scalesZero', show Value.get 64 v[9] = 0 from r9]
      exact no)]

/-- Block 8 (`0x401980..`) executes its two prefix instructions (`mov rax, [r14]`,
    `cvttss2si edx, xmm0`) and stalls at index 2 (`0x401987`, `mov [rax + rbx], dl`)
    when `qx->q = 0` and `rbx = 0`. -/
theorem byteBlockFaultWithStore (v : Regs) (m : KernelData) (s : List (Frame KernelData)) (b : Buffers)
    (r3 : word v 3 = 0) (descReg : word v 14 = b.descriptor)
    (descRead : Readable m b.descriptor 8)
    (qZero : memLoad m b.descriptor 64 = 0)
    (mx : MxcsrMasked v) :
    ∃ u : Thread KernelData,
      StepsN Img.image 2 ⟨"quantize", 8, 0, ⟨v, b8 Img.place_quantize, m⟩, s⟩ u ∧
      u.cursor.store = m ∧ u.stack = s ∧
      ∀ (frames : List (Frame KernelData)) (k : KernelData), (Memory.space k).mappingAt? 0 = none →
        Llama2c.BuildTokenizer.Encode.FaultAt 0x401987 0 ((u.withStack frames).withStore k) ∧
        Llama2c.BuildTokenizer.Represented.WordAt ((u.withStack frames).withStore k) 3 0 := by
  have steps : (ir Img.place_quantize).counts 8 = [2, 3, 1, 2, 4, 1] := rfl
  have descRead' : Readable m (Value.get 64 v[14]) 8 := by
    change Readable m (word v 14) 8; rw [descReg]; exact descRead
  have qZero' : memLoad m (Value.get 64 v[14]) 64 = 0 := by
    change memLoad m (word v 14) 64 = 0; rw [descReg]; exact qZero
  have mx' : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  refine ⟨?_, StepsN.succ (b := ?u1) ?s0 (StepsN.succ ?s1 (.zero _)), ?mem, ?stack, ?_⟩
  case s0 =>
    rw [Thread.step_inside (F := ir Img.place_quantize) quantizeLookup (by change 1 < 6; decide)]
    dsimp only [Cursor.advance]
    simp only [steps, List.getElem_cons_zero, b8, Block.advance, dialect_eval, OpOn.eval_out_kernel]
    erw [exec_load_kernel (by intro t; rfl)]
    rw [ite_eq_left (by
      simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin, dite_eq_left, Reg.count,
        Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSetWidth, ↓reduceIte]
      exact descRead')]
  case s1 =>
    rw [Thread.step_inside (F := ir Img.place_quantize) quantizeLookup (by change 2 < 6; decide)]
    simp only [steps, List.getElem_cons_succ, List.getElem_cons_zero, Cursor.advance, Block.advance,
      dialect_eval, OpOn.eval_out_kernel, exec_fpMasked_kernel]
    rw [ite_eq_left (by
      simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin, dite_eq_left, Reg.count,
        Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSetWidth, ↓reduceIte]
      exact mx')]
    erw [exec_rip_kernel (by intro t; simp [cvttss2siR32XmmEffect_components, Component.isMem])]
    try rfl
  case mem => rfl
  case stack => rfl
  intro frames k hole
  refine ⟨⟨?pc, ?base, ?stuck, hole⟩, ?idx⟩
  case pc =>
    change (Img.image.entry "quantize").map _ = _
    rw [quantizeEntry]
    change some (Img.place_quantize.pc code 55) = _
    rfl
  case base =>
    apply Llama2c.BuildTokenizer.Represented.wordAt (x := ⟨64, 0⟩)
    apply knownAt (b := 8) (i := 2) (r := 0) (j := 55) rfl rfl rfl (by decide +kernel)
    refine (push5_get55 v _ _ _ _ _).trans ?_
    congr 1
    simp (disch := decide) only [Fin.getElem_fin, Reg.count, Nat.reduceAdd, BitVec.reduceEq,
      cfg_eval, BitVec.reduceSetWidth, ↓reduceIte]
    change Value.mk 64 (memLoad m (Value.get 64 v[14]) 64) = ⟨64, 0⟩
    rw [qZero']
  case idx =>
    rw [← r3]
    apply Llama2c.BuildTokenizer.Represented.wordAt (x := v[3])
    apply knownAt (b := 8) (i := 2) (r := 3) (j := 3) rfl rfl rfl (by decide +kernel)
    exact push5_get3 v _ _ _ _ _
  case stuck =>
    have no : ¬ Writable Img.image.code k 0 1 := denied hole (by decide) (by decide)
    rw [Thread.step_inside (F := ir Img.place_quantize) quantizeLookup (by change 3 < 6; decide)]
    simp only [steps, List.getElem_cons_succ, List.getElem_cons_zero, Thread.withStack, Thread.withStore,
      Cursor.advance, Block.advance, dialect_eval]
    erw [movM8R8Effect_exec_kernel]
    rw [ite_eq_right (by
      simp (disch := decide) only [Vector.getElem_push, Fin.getElem_fin, dite_eq_left, dite_eq_right,
        reduceCtorEq, Reg.count, Nat.reduceAdd, BitVec.reduceEq, cfg_eval, BitVec.reduceSetWidth, ↓reduceIte]
      change ¬ Writable Img.image.code k (memLoad m (Value.get 64 v[14]) 64 + Value.get 64 v[3]) 1
      rw [qZero', show Value.get 64 v[3] = 0 from r3]
      exact no)]

/-- Reduced `MemoryPre` for the null-buffer fault branch of `quantize`: drops `q` writability
    entirely and requires `scales` writability / `roundf` reads only when `b.scales ≠ 0`. -/
structure FaultMemoryPre (cm : CodeMap) (π : Placement) (m : KernelData) (b : Buffers) : Prop where
  dimension : b.count = 4096 ∨ b.count = 11008
  stackLo : 12 ≤ b.sp.toNat
  stackRead : Readable m (b.sp - 12) 28
  stackWrite : Writable cm m (b.sp - 12) 28
  input : Readable m b.input (4 * b.count)
  scales : b.scales ≠ 0 → Writable cm m b.scales 4
  descriptor : Readable m b.descriptor 16
  qPtr : memLoad m b.descriptor 64 = b.q
  scalesPtr : memLoad m (b.descriptor + 8) 64 = b.scales
  gsRead : Readable m (groupSize π) 4
  gs : memLoad m (groupSize π) 32 = 64
  descScales : b.scales ≠ 0 → NumDisjoint (b.descriptor, 16) (b.scales, 4)
  scaleStack : b.scales ≠ 0 → NumDisjoint (b.sp - 12, 28) (b.scales, 4)
  injective : AllInjective m
  rounding : b.scales ≠ 0 → Musl.Libm.Roundf.Reads (Musl.Libm.placement π.sym "roundf") m
  continuation : (π.pc code 53).toNat < Memory.userLimit

/-- Reduced `Pre` for `quantize` when `c.q = 0 ∨ c.scales = 0`. -/
structure FaultPre (cm : CodeMap) (π : Placement) (c : Activation) : Prop where
  memory : FaultMemoryPre cm π c.call.mem c.buffers
  constants : Constants π c.call.mem
  lengthArg : BitVec.setWidth 32 (word c.call.args 2) = BitVec.ofNat 32 c.n
  masks : MxcsrMasked c.call.args
  bottom : 84 ≤ c.call.rsp.toNat
  stackR : Readable c.call.mem (c.slot 84) 92
  stackW : Writable cm c.call.mem (c.slot 84) 84
  descStack : NumDisjoint (c.buffers.descriptor, 16) (c.slot 84, 84)
  gsStack : NumDisjoint (groupSize π, 4) (c.slot 84, 84)
  scalesStack : c.scales ≠ 0 → NumDisjoint (c.slot 84, 92) (c.scales, 4)
  null : c.q = 0 ∨ c.scales = 0

namespace FaultPre
variable {cm : CodeMap} {π : Placement} {c : Activation} (p : FaultPre cm π c)
include p

theorem slotNat {d : Nat} (bound : d ≤ 84) : (c.slot d).toNat = c.call.rsp.toNat - d :=
  rsp_sub_toNat (Nat.le_trans bound p.bottom)

theorem slotW {d k : Nat} (limit : d ≤ 84) (bound : k ≤ d) : Writable cm c.call.mem (c.slot d) k := by
  have low := p.bottom
  apply p.stackW.sub <;> rw [p.slotNat limit, p.slotNat (Nat.le_refl _)] <;> omega

end FaultPre

private def faultPut {cm π c} (p : FaultPre cm π c) (s : StackState c) (d : Nat) {w : Nat}
    (x : BitVec w) (hd : d ≤ 84) (hn : w / 8 ≤ d) : StackState c where
  mem := memStore s.mem (c.slot d) x
  frame := by
    have low := p.bottom
    have a := p.slotNat hd
    have z := p.slotNat (Nat.le_refl 84)
    apply s.frame.extend (KeptBytes.store s.mem (c.slot d) x) (a := c.slot 84) (n := 84)
      (List.mem_singleton_self _) _ _ p.stackW.1 <;> omega

private def fS15 {cm π c} (p : FaultPre cm π c) := faultPut p (StackState.initial c) 8 (word c.call.args 15) (by decide) (by decide)
private def fS14 {cm π c} (p : FaultPre cm π c) := faultPut p (fS15 p) 16 (word c.call.args 14) (by decide) (by decide)
private def fS13 {cm π c} (p : FaultPre cm π c) := faultPut p (fS14 p) 24 (word c.call.args 13) (by decide) (by decide)
private def fS12 {cm π c} (p : FaultPre cm π c) := faultPut p (fS13 p) 32 (word c.call.args 12) (by decide) (by decide)
private def fSbp {cm π c} (p : FaultPre cm π c) := faultPut p (fS12 p) 40 (word c.call.args 5) (by decide) (by decide)
private def fPushed {cm π c} (p : FaultPre cm π c) := faultPut p (fSbp p) 48 (word c.call.args 3) (by decide) (by decide)
private def fCount {cm π c} (p : FaultPre cm π c) := faultPut p (fPushed p) 60 (BitVec.ofNat 32 (c.n / 64)) (by decide) (by decide)
private def fPrepared {cm π c} (p : FaultPre cm π c) := faultPut p (fCount p) 72 (BitVec.ofNat 64 (c.n / 64 - 1)) (by decide) (by decide)

private theorem fStackGs {cm π c} (p : FaultPre cm π c) (s : StackState c) :
    memLoad s.mem (groupSize π) 32 = 64 := by
  apply Eq.trans _ p.memory.gs
  apply s.frame.load_disj p.memory.injective p.memory.gsRead.1
  intro w hw
  rcases List.mem_singleton.mp hw with rfl
  exact ⟨p.stackW.1, p.gsStack⟩

private theorem enterGroup0 {c : Activation} (p : FaultPre Img.image.code Img.place_quantize c) :
    ∃ w, StepsLe Img.image 481 (atBlock 0 (b0 Img.place_quantize) c.call.args c.call.mem)
        (Max.scale Img.place_quantize w (fPrepared p).mem) ∧
      GroupRegs c.buffers 0 w ∧ word w 1 = 64 ∧ word w 9 = 0 ∧
      savedControls w = savedControls c.call.args := by
  let π := Img.place_quantize
  have dim : c.n = 4096 ∨ c.n = 11008 := p.memory.dimension
  -- b0
  have w8 := p.slotW (d := 8) (k := 8) (by decide) (by decide)
  have w16 := (fS15 p).frame.writable (p.slotW (d := 16) (k := 8) (by decide) (by decide))
  have w24 := (fS14 p).frame.writable (p.slotW (d := 24) (k := 8) (by decide) (by decide))
  have w32 := (fS13 p).frame.writable (p.slotW (d := 32) (k := 8) (by decide) (by decide))
  have w40 := (fS12 p).frame.writable (p.slotW (d := 40) (k := 8) (by decide) (by decide))
  have w48 := (fSbp p).frame.writable (p.slotW (d := 48) (k := 8) (by decide) (by decide))
  dsimp only [fS15, fS14, fS13, fS12, fSbp, StackState.initial, faultPut, Activation.slot, Call.rsp, word]
    at w8 w16 w24 w32 w40 w48
  simp only [show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl,
    show BitVec.ofNat 64 16 = (16 : BitVec 64) from rfl,
    show BitVec.ofNat 64 24 = (24 : BitVec 64) from rfl,
    show BitVec.ofNat 64 32 = (32 : BitVec 64) from rfl,
    show BitVec.ofNat 64 40 = (40 : BitVec 64) from rfl,
    show BitVec.ofNat 64 48 = (48 : BitVec 64) from rfl] at w8 w16 w24 w32 w40 w48
  have arg := p.lengthArg
  change BitVec.setWidth 32 (Value.get 64 c.call.args[2]) = _ at arg
  have upper : cwdSpec (BitVec.ofNat 32 c.n) = 0 := by rcases dim with h | h <;> rw [h] <;> decide
  have run0 : ∃ w, (atBlock 0 (b0 π) c.call.args c.call.mem).blockStep Img.image =
      .next (atBlock 1 (b1 π) w (fPushed p).mem) ∧
      word w 4 = c.slot 48 ∧ BitVec.setWidth 32 (word w 0) = BitVec.ofNat 32 c.n ∧
      BitVec.setWidth 32 (word w 2) = 0 ∧ word w 13 = c.buffers.input ∧
      word w 7 = c.buffers.descriptor ∧ savedControls w = savedControls c.call.args := by
    unfold atBlock
    rw [Thread.blockStep_enter quantizeLookup, b0_eval]
    simp only [w8, w16, w24, w32, w40, w48, ↓reduceIte, Thread.transfer_jump_local,
      Thread.enter_of_func quantizeLookup, arg, upper]
    refine ⟨?_, ?a0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case a0 => rfl
    · rfl
    · change BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 c.n)) = _
      rcases dim with h | h <;> rw [h] <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
  obtain ⟨w0, step0, sp0, cnt0, hi0, dat0, desc0, ctrl0⟩ := run0
  have s0 : StepsLe Img.image 9 (atBlock 0 (b0 π) c.call.args c.call.mem) (atBlock 1 (b1 π) w0 (fPushed p).mem) :=
    StepsLe.blockAt quantizeLookup step0 (by decide : max 1 (counts 0).length ≤ 9)
  -- b1
  have entryGS : π.pc code 10 + 6 + (π.rel32 code 0).signExtend 64 = groupSize π :=
    Frozen.gsAddress.1.trans Frozen.gsAddress.2.symm
  have readGS := (fPushed p).frame.readable p.memory.gsRead
  have valGS := fStackGs p (fPushed p)
  rw [← entryGS] at readGS valGS
  change BitVec.setWidth 32 (Value.get 64 w0[0]) = _ at cnt0
  change BitVec.setWidth 32 (Value.get 64 w0[2]) = _ at hi0
  let dividend := (0 : BitVec 32) ++ BitVec.ofNat 32 c.n
  let quo := BitVec.ofNat 32 (c.n / 64)
  have okDiv : IdivDefined dividend (64 : BitVec 32) := by
    dsimp [dividend]; rcases dim with h | h <;> rw [h] <;> decide
  have divEq : (idivResult dividend (64 : BitVec 32)).1 = quo := by
    dsimp [dividend, quo]; rcases dim with h | h <;> rw [h] <;> decide
  have zFlag : ((testFlags (quo &&& quo)).ZF.getD false ||
      ((testFlags (quo &&& quo)).SF.getD false != (testFlags (quo &&& quo)).OF.getD false)) = false := by
    dsimp [quo]; rcases dim with h | h <;> rw [h] <;> decide
  have boundEq : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 quo - 1)) =
      BitVec.ofNat 64 (c.n / 64 - 1) := by
    dsimp [quo]; rcases dim with h | h <;> rw [h] <;> decide
  have addr60 : Value.get 64 w0[4] - 12 = c.slot 60 := by
    change word w0 4 - 12 = _; rw [sp0]; unfold Activation.slot; bv_omega
  have addr72 : Value.get 64 w0[4] - 24 = c.slot 72 := by
    change word w0 4 - 24 = _; rw [sp0]; unfold Activation.slot; bv_omega
  have w60 := (fPushed p).frame.writable (p.slotW (d := 60) (k := 4) (by decide) (by decide))
  have w72 := (fCount p).frame.writable (p.slotW (d := 72) (k := 8) (by decide) (by decide))
  dsimp only [fCount, faultPut] at w72
  dsimp only [dividend] at okDiv divEq
  dsimp only [quo] at zFlag boundEq divEq
  have run1 : ∃ w, (atBlock 1 (b1 π) w0 (fPushed p).mem).blockStep Img.image =
      .next (atBlock 2 (b2 π) w (fPrepared p).mem) ∧
      word w 4 = c.buffers.sp ∧ word w 1 = 64 ∧ word w 13 = c.buffers.input ∧
      word w 7 = c.buffers.descriptor ∧ savedControls w = savedControls c.call.args := by
    unfold atBlock
    rw [Thread.blockStep_enter quantizeLookup, b1_eval]
    simp only [readGS, valGS, cnt0, hi0, okDiv, divEq, zFlag, boundEq, addr60, addr72, w60, w72,
      Bool.false_eq_true, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func quantizeLookup]
    refine ⟨?_, ?a1, ?_, ?_, ?_, ?_, ?_⟩
    case a1 => rfl
    · rfl
    · rfl
    · exact dat0
    · exact desc0
    · exact ctrl0
  obtain ⟨w1, step1, sp1, sz1, dat1, desc1, ctrl1⟩ := run1
  have s1 : StepsLe Img.image 8 (atBlock 1 (b1 π) w0 (fPushed p).mem) (atBlock 2 (b2 π) w1 (fPrepared p).mem) :=
    StepsLe.blockAt quantizeLookup step1 (by decide : max 1 (counts 1).length ≤ 8)
  -- b2 & b3
  change Value.get 64 w1[1] = 64 at sz1
  have run2 : ∃ u, (atBlock 2 (b2 π) w1 (fPrepared p).mem).blockStep Img.image =
      .next (atBlock 3 (b3 π) u (fPrepared p).mem) ∧ GroupRegs c.buffers 0 u ∧
      word u 1 = 64 ∧ word u 9 = 0 ∧ savedControls u = savedControls c.call.args := by
    unfold atBlock
    rw [Thread.blockStep_enter quantizeLookup, b2_eval]
    simp only [sz1]
    refine ⟨?_, ?a2, ?_, ?_, ?_, ?_⟩
    case a2 =>
      have branch : ((testFlags ((64 : BitVec 32) &&& 64)).ZF.getD false ||
        ((testFlags ((64 : BitVec 32) &&& 64)).SF.getD false !=
          (testFlags ((64 : BitVec 32) &&& 64)).OF.getD false)) = false := by decide
      simp only [show BitVec.setWidth 32 (64 : BitVec 64) = 64 from rfl, branch, Bool.false_eq_true,
        ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func quantizeLookup]
      rfl
    · exact ⟨sp1, rfl, rfl, dat1, desc1⟩
    · exact sz1
    · rfl
    · exact ctrl1
  obtain ⟨w2, step2, reg2, sz2, off2, ctrl2⟩ := run2
  have run3 : ∃ w, (atBlock 3 (b3 π) w2 (fPrepared p).mem).blockStep Img.image =
      .next (atBlock 4 (b4 π) w (fPrepared p).mem) ∧ GroupRegs c.buffers 0 w ∧
      word w 1 = 64 ∧ word w 9 = 0 ∧ savedControls w = savedControls c.call.args := by
    unfold atBlock
    rw [Thread.blockStep_enter quantizeLookup, b3_eval, Thread.transfer_jump_local,
      Thread.enter_of_func quantizeLookup]
    refine ⟨?_, ?a3, ?_, ?_, ?_, ?_⟩
    case a3 => rfl
    · exact ⟨reg2.sp, reg2.group, reg2.group64, reg2.input, reg2.desc⟩
    · exact sz2
    · exact off2
    · exact ctrl2
  obtain ⟨w3, step3, reg3, sz3, off3, ctrl3⟩ := run3
  have s23 : StepsLe Img.image 7 (atBlock 2 (b2 π) w1 (fPrepared p).mem) (atBlock 4 (b4 π) w3 (fPrepared p).mem) :=
    (StepsLe.blockAt quantizeLookup step2 (by decide : max 1 (counts 2).length ≤ 6)).trans
      (StepsLe.blockAt quantizeLookup step3 (by decide : max 1 (counts 3).length ≤ 1))
  -- b4 (g = 0)
  have r12z : Value.get 64 w3[12] = 0 := reg3.group64
  have r1sz : Value.get 64 w3[1] = 64 := sz3
  have run4 : ∃ w, (atBlock 4 (b4 π) w3 (fPrepared p).mem).blockStep Img.image =
      .next (Max.scan π w (fPrepared p).mem) ∧
      word w 0 = c.buffers.input ∧ word w 2 = c.buffers.input + 256 ∧
      (Keep w3 w ∧ w[1] = w3[1] ∧ w[9] = w3[9]) := by
    unfold atBlock
    rw [Thread.blockStep_enter quantizeLookup, b4_eval, Thread.transfer_jump_local,
      Thread.enter_of_func quantizeLookup]
    refine ⟨?_, ?a4, ?_, ?_, ?_⟩
    case a4 => rfl
    · change word w3 13 + (BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 w3[1]) *
        BitVec.setWidth 32 (Value.get 64 w3[12])) <<< 2) = c.buffers.input
      rw [reg3.input, r12z, r1sz]
      have h0 : (BitVec.signExtend 64 (BitVec.setWidth 32 (64 : BitVec 64) *
          BitVec.setWidth 32 (0 : BitVec 64)) <<< 2) = (0 : BitVec 64) := by decide
      rw [h0]; bv_omega
    · change word w3 13 + ((BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 w3[1]) *
        BitVec.setWidth 32 (Value.get 64 w3[12])) +
        BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 w3[1]))) <<< 2) = c.buffers.input + 256
      rw [reg3.input, r12z, r1sz]
      have h256 : ((BitVec.signExtend 64 (BitVec.setWidth 32 (64 : BitVec 64) *
          BitVec.setWidth 32 (0 : BitVec 64)) +
          BitVec.signExtend 64 (BitVec.setWidth 32 (64 : BitVec 64))) <<< 2) = (256 : BitVec 64) := by
        decide
      rw [h256]
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨w4, step4, left4, right4, keep4⟩ := run4
  have s4 : StepsLe Img.image 9 (atBlock 4 (b4 π) w3 (fPrepared p).mem) (Max.scan π w4 (fPrepared p).mem) :=
    StepsLe.blockAt quantizeLookup step4 (by decide : max 1 (counts 4).length ≤ 9)
  -- b5 (Max.group for g = 0)
  have hcnt : c.buffers.count = c.n := rfl
  have in256 : Readable (fPrepared p).mem c.buffers.input 256 :=
    (fPrepared p).frame.readable (p.memory.input.sub (by omega) (by rw [hcnt]; rcases dim with h | h <;> omega))
  obtain ⟨w5, _, keep5, scan5⟩ := Max.group quantizeLookup w4 c.buffers.input left4 right4 in256
    ((fPrepared p).frame.readable p.constants.mask) p.constants.aligned
    (MxcsrMasked.of_saved (keep4.1.2.2.2.2.2.2.2.trans ctrl3) p.masks)
  have kept := keep4.1.trans keep5.saved
  exact ⟨w5, (((s0.trans s1).trans s23).trans s4).trans scan5,
    reg3.kept kept,
    (congrArg (Value.get 64) (keep5.groupSize.trans keep4.2.1)).trans sz3,
    (congrArg (Value.get 64) (keep5.scaleOffset.trans keep4.2.2)).trans off3,
    kept.2.2.2.2.2.2.2.trans ctrl3⟩

private theorem descScalesAfterStack {c : Activation} (p : FaultPre Img.image.code Img.place_quantize c) :
    memLoad (fPrepared p).mem (c.buffers.descriptor + 8) 64 = c.scales := by
  apply Eq.trans _ p.memory.scalesPtr
  have fit : Forward.Fits 8 8 16 := ⟨by decide, by decide⟩
  have rd := fit.read p.memory.descriptor
  have hi := toNat_add_ofNat p.memory.descriptor.1 (by decide : 8 < 16)
  change (c.buffers.descriptor + 8).toNat = _ at hi
  apply (fPrepared p).frame.load_disj p.memory.injective rd.1
  intro w hw
  rcases List.mem_singleton.mp hw with rfl
  refine ⟨p.stackW.1, ?_⟩
  change (c.buffers.descriptor + 8).toNat + 8 ≤ (c.slot 84).toNat ∨
    (c.slot 84).toNat + 84 ≤ (c.buffers.descriptor + 8).toNat
  rcases p.descStack with a | a <;> dsimp only at a <;> omega

private theorem descQAfterStackAndScale {c : Activation} (p : FaultPre Img.image.code Img.place_quantize c)
    (hne : c.scales ≠ 0) {k : KernelData}
    (frame : KeptBytes c.call.mem k [(c.slot 84, 84), (c.scales, 4)]) :
    memLoad k c.buffers.descriptor 64 = c.q := by
  apply Eq.trans _ p.memory.qPtr
  have rd : Readable c.call.mem c.buffers.descriptor 8 := p.memory.descriptor.sub (by omega) (by omega)
  apply frame.load_disj p.memory.injective rd.1
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · refine ⟨p.stackW.1, ?_⟩
    change c.buffers.descriptor.toNat + 8 ≤ (c.slot 84).toNat ∨
      (c.slot 84).toNat + 84 ≤ c.buffers.descriptor.toNat
    rcases p.descStack with a | a <;> dsimp only at a <;> omega
  · refine ⟨(p.memory.scales hne).1, ?_⟩
    have hsc : c.buffers.scales = c.scales := rfl
    change c.buffers.descriptor.toNat + 8 ≤ c.scales.toNat ∨
      c.scales.toNat + 4 ≤ c.buffers.descriptor.toNat
    rcases p.memory.descScales hne with a | a <;> dsimp only at a <;> rw [hsc] at a <;> omega

private theorem extendStackSlot {c : Activation} (p : FaultPre Img.image.code Img.place_quantize c)
    {W : List Range} (hMem : (c.slot 84, 84) ∈ W) {m' newMem : KernelData}
    (frame : KeptBytes c.call.mem m' W) {d len : Nat} (hd : d ≤ 84) (hlen : len ≤ d)
    (step : KeptBytes m' newMem [(c.slot d, len)]) :
    KeptBytes c.call.mem newMem W := by
  have low := p.bottom
  have a := p.slotNat hd
  have z := p.slotNat (Nat.le_refl 84)
  exact frame.extend step hMem (by omega) (by omega) p.stackW.1

/-- When `qx->s = 0`, `quantize` faults at b6 index 4 (`0x401950`, `movss [rax + r9], xmm1`)
    within 485 steps, modifying only its 84-byte stack frame. -/
theorem scaleFaultWithStore {c : Activation} (p : FaultPre Img.image.code Img.place_quantize c)
    (hZero : c.scales = 0) :
    ∃ (n : Nat) (u : Thread KernelData), n ≤ 485 ∧
      StepsN Img.image n (atBlock 0 (b0 Img.place_quantize) c.call.args c.call.mem) u ∧
      KeptBytes c.call.mem u.cursor.store [(c.slot 84, 84)] ∧ u.stack = [] ∧
      ∀ (frames : List (Frame KernelData)) (k : KernelData), (Memory.space k).mappingAt? 0 = none →
        Llama2c.BuildTokenizer.Encode.FaultAt 0x401950 0 ((u.withStack frames).withStore k) ∧
        Llama2c.BuildTokenizer.Represented.WordAt ((u.withStack frames).withStore k) 9 0 := by
  obtain ⟨w, ⟨m, hm, path⟩, reg, _, r9, ctrl⟩ := enterGroup0 p
  have slotEq : c.buffers.sp + 8 = c.slot 64 := by
    change c.call.rsp - 72 + 8 = c.call.rsp - 64; bv_omega
  have slotW : Writable Img.image.code (fPrepared p).mem (c.buffers.sp + 8) 4 := by
    rw [slotEq]; exact (fPrepared p).frame.writable (p.slotW (d := 64) (k := 4) (by decide) (by decide))
  have descRead : Readable (fPrepared p).mem (c.buffers.descriptor + 8) 8 :=
    (fPrepared p).frame.readable ((⟨by decide, by decide⟩ : Forward.Fits 8 8 16).read p.memory.descriptor)
  have scalesZero : memLoad (fPrepared p).mem (c.buffers.descriptor + 8) 64 = 0 :=
    (descScalesAfterStack p).trans hZero
  obtain ⟨u, x, faultSteps, storeEq, stackEq, atSite⟩ := scaleBlockFaultWithStore w (fPrepared p).mem []
    c.buffers reg.sp r9 reg.desc descRead scalesZero (MxcsrMasked.of_saved ctrl p.masks)
    ((fPrepared p).frame.readable p.constants.divisor) slotW
  have kept : KeptBytes c.call.mem u.cursor.store [(c.slot 84, 84)] := by
    rw [storeEq, slotEq]
    exact extendStackSlot p (List.mem_singleton_self _) (fPrepared p).frame
      (d := 64) (len := 4) (by decide) (by decide) (KeptBytes.store ..)
  exact ⟨m + 4, u, by omega, path.trans faultSteps, kept, stackEq, atSite⟩

/-- When `qx->s ≠ 0` and `qx->q = 0`, `quantize` stores `qx->s[0]`, runs `roundf` on element 0,
    and faults at b8 index 2 (`0x401987`, `mov [rax + rbx], dl`) within 528 steps, modifying only
    its 84-byte stack frame and the 4 bytes of `qx->s[0]`. -/
theorem byteFaultWithStore {c : Activation} (p : FaultPre Img.image.code Img.place_quantize c)
    (hScales : c.scales ≠ 0) (hQ : c.q = 0) :
    ∃ (n : Nat) (u : Thread KernelData), n ≤ 528 ∧
      StepsN Img.image n (atBlock 0 (b0 Img.place_quantize) c.call.args c.call.mem) u ∧
      KeptBytes c.call.mem u.cursor.store [(c.slot 84, 84), (c.scales, 4)] ∧ u.stack = [] ∧
      ∀ (frames : List (Frame KernelData)) (k : KernelData), (Memory.space k).mappingAt? 0 = none →
        Llama2c.BuildTokenizer.Encode.FaultAt 0x401987 0 ((u.withStack frames).withStore k) ∧
        Llama2c.BuildTokenizer.Represented.WordAt ((u.withStack frames).withStore k) 3 0 := by
  let π := Img.place_quantize
  let W : List Range := [(c.slot 84, 84), (c.scales, 4)]
  have hStackW : (c.slot 84, 84) ∈ W := List.mem_cons_self
  obtain ⟨w, ⟨m0, hm0, path0⟩, reg, sz, r9, ctrl⟩ := enterGroup0 p
  have baseFrame : KeptBytes c.call.mem (fPrepared p).mem W :=
    (KeptBytes.refl c.call.mem W).extend (fPrepared p).frame hStackW (Nat.le_refl _) (Nat.le_refl _) p.stackW.1
  -- Complete b6 (writes [rsp+8] and scales[0])
  have slot64 : c.buffers.sp + 8 = c.slot 64 := by change c.call.rsp - 72 + 8 = c.call.rsp - 64; bv_omega
  have descRead8 : Readable (fPrepared p).mem (Value.get 64 w[14] + 8) 8 := by
    change Readable _ (word w 14 + 8) 8; rw [reg.desc]
    exact (fPrepared p).frame.readable ((⟨by decide, by decide⟩ : Forward.Fits 8 8 16).read p.memory.descriptor)
  have stackW64 : Writable Img.image.code (fPrepared p).mem (Value.get 64 w[4] + 8) 4 := by
    change Writable _ _ (word w 4 + 8) 4; rw [reg.sp, slot64]
    exact (fPrepared p).frame.writable (p.slotW (d := 64) (k := 4) (by decide) (by decide))
  have mxW : (Value.get 32 w[39]).extractLsb' 7 6 = 63 := MxcsrMasked.of_saved ctrl p.masks
  have divR : Readable (fPrepared p).mem (π.pc code 41 + 8 + (π.rel32 code 2).signExtend 64) 4 :=
    (fPrepared p).frame.readable p.constants.divisor
  let x := movsStoreSpec 32 (divsSpec 32 (Value.get 32 w[39]) (Value.get 128 w[24])
    (memLoad (fPrepared p).mem (π.pc code 41 + 8 + (π.rel32 code 2).signExtend 64) 32))
  let m1 := memStore (fPrepared p).mem (Value.get 64 w[4] + 8) x
  have dstEq : memLoad (fPrepared p).mem (Value.get 64 w[14] + 8) 64 + Value.get 64 w[9] = c.scales := by
    change memLoad _ (word w 14 + 8) 64 + word w 9 = c.scales
    rw [reg.desc, r9, descScalesAfterStack p]; bv_omega
  have frame1 : KeptBytes c.call.mem m1 W := by
    dsimp only [m1]
    have hsp : Value.get 64 w[4] + 8 = c.slot 64 := by change word w 4 + 8 = _; rw [reg.sp, slot64]
    rw [hsp]
    exact extendStackSlot p hStackW baseFrame (d := 64) (len := 4) (by decide) (by decide) (KeptBytes.store ..)
  have scaleW : Writable Img.image.code m1 (memLoad (fPrepared p).mem (Value.get 64 w[14] + 8) 64 + Value.get 64 w[9]) 4 := by
    rw [dstEq]; exact frame1.writable (p.memory.scales hScales)
  let m2 := memStore m1 (memLoad (fPrepared p).mem (Value.get 64 w[14] + 8) 64 + Value.get 64 w[9]) x
  have frame2 : KeptBytes c.call.mem m2 W := by
    dsimp only [m2]; rw [dstEq]
    exact frame1.extend (KeptBytes.store ..) (by simp [W]) (Nat.le_refl _) (Nat.le_refl _)
      (p.memory.scales hScales).1
  dsimp only [m1, x] at scaleW
  have run6 : ∃ w6, (Max.scale π w (fPrepared p).mem).blockStep Img.image =
      .next (atBlock 7 (b7 π) w6 m2) ∧ GroupRegs c.buffers 0 w6 ∧
      word w6 1 = 64 ∧ word w6 15 = 0 ∧ savedControls w6 = savedControls c.call.args := by
    unfold Max.scale
    rw [Thread.blockStep_enter quantizeLookup, b6_eval]
    simp only [descRead8, mxW, divR, stackW64, scaleW, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func quantizeLookup]
    refine ⟨?_, ?a6, ?_, ?_, ?_, ?_⟩
    case a6 => rfl
    · exact ⟨reg.sp, reg.group, reg.group64, reg.input, reg.desc⟩
    · exact sz
    · rfl
    · apply Eq.trans _ ctrl
      exact savedControls_mxOr rfl rfl
  obtain ⟨w6, step6, reg6, sz6, ctr6, ctrl6⟩ := run6
  obtain ⟨m6, hm6, path6⟩ := StepsLe.blockAt quantizeLookup step6 (by decide : max 1 (counts 6).length ≤ 6)
  -- b7 + roundf (g = 0, i = 0)
  have idx0 : dataIndex w6 = 0 := dataIndex_eq reg6 sz6 ctr6 (by decide) (by decide)
  have inp0 : Readable m2 (Value.get 64 w6[13] + (dataIndex w6 <<< 2)) 4 := by
    change Readable m2 (word w6 13 + (dataIndex w6 <<< 2)) 4
    rw [reg6.input, idx0]
    have z0 : c.buffers.input + ((0 : BitVec 64) <<< 2) = c.buffers.input := by bv_omega
    rw [z0]
    exact frame2.readable (p.memory.input.sub (by omega) (by rcases p.memory.dimension with d | d <;> omega))
  have scaleR64 : Readable m2 (Value.get 64 w6[4] + 8) 4 := by
    change Readable m2 (word w6 4 + 8) 4
    rw [reg6.sp, slot64]
    exact frame2.readable (by
      have low := p.bottom
      apply p.stackR.sub <;> rw [p.slotNat (d := 64) (by decide), p.slotNat (Nat.le_refl 84)] <;> omega)
  have slot80 : c.buffers.sp - 8 = c.slot 80 := by change c.call.rsp - 72 - 8 = c.call.rsp - 80; bv_omega
  have slot84 : c.buffers.sp - 12 = c.slot 84 := by change c.call.rsp - 72 - 12 = c.call.rsp - 84; bv_omega
  have retW80 : Writable Img.image.code m2 (Value.get 64 w6[4] - 8) 8 := by
    change Writable _ _ (word w6 4 - 8) 8; rw [reg6.sp, slot80]
    exact frame2.writable (p.slotW (d := 80) (k := 8) (by decide) (by decide))
  have mx6 : (Value.get 32 w6[39]).extractLsb' 7 6 = 63 := MxcsrMasked.of_saved ctrl6 p.masks
  let pc53 := π.pc code 53
  let m3 := memStore m2 (c.buffers.sp - 8) pc53
  have call7 : ∃ args, (atBlock 7 (b7 π) w6 m2).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "roundf" args m3 [.call "quantize" 8 (some ⟨64, pc53⟩)]) ∧
      word args 4 = c.buffers.sp - 8 ∧ word args 3 = 0 ∧ word args 5 = word w6 5 ∧
      word args 12 = word w6 12 ∧ word args 13 = word w6 13 ∧ word args 14 = word w6 14 ∧
      savedControls args = savedControls w6 := by
    unfold dataIndex word at inp0
    unfold atBlock
    rw [Thread.blockStep_enter quantizeLookup, b7_eval]
    extract_lets
    simp only [inp0, scaleR64, retW80, mx6, ↓reduceIte, Thread.transfer_call_fn]
    refine ⟨?_, ?move, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case move => dsimp only [m3, pc53]; rw [← reg6.sp]; rfl
    · exact congrArg (· - 8) reg6.sp
    · exact idx0
    · rfl
    · rfl
    · rfl
    · rfl
    · scalar_controls w6
  obtain ⟨args7, site7, sp7, bx7, bp7, r12_7, r13_7, r14_7, ctrl7⟩ := call7
  let child : Call := ⟨args7, m3⟩
  have retR80 : Readable m2 (c.buffers.sp - 8) 8 := by
    rw [slot80]
    exact frame2.readable (by
      have low := p.bottom
      apply p.stackR.sub <;> rw [p.slotNat (d := 80) (by decide), p.slotNat (Nat.le_refl 84)] <;> omega)
  have retW80' : Writable Img.image.code m2 (c.buffers.sp - 8) 8 := by
    rw [← reg6.sp]; exact retW80
  have localPush : KeptBytes m2 m3 [(c.buffers.sp - 8, 8)] := KeptBytes.store m2 (c.buffers.sp - 8) pc53
  have frame3 : KeptBytes c.call.mem m3 W :=
    extendStackSlot p hStackW frame2 (d := 80) (len := 8) (by decide) (by decide) (slot80 ▸ localPush)
  have argSp : child.rsp = c.buffers.sp - 8 := sp7
  have scratchAddr : Musl.Libm.Scratch.address child 4 = c.buffers.sp - 12 := by
    unfold Musl.Libm.Scratch.address; rw [argSp]; bv_omega
  have retVal : child.ret = pc53 := by
    unfold Call.ret; rw [argSp]
    exact memLoad_memStore_kernel Img.image.code m2 (c.buffers.sp - 8) (by decide) (by decide) pc53 retW80'
  have scratchW84 : Writable Img.image.code m3 (c.buffers.sp - 12) 4 := by
    rw [slot84]; exact frame3.writable (p.slotW (d := 84) (k := 4) (by decide) (by decide))
  have apart80_84 : Apart m3 (c.buffers.sp - 8) 8 (c.buffers.sp - 12) 4 := by
    apply (p.memory.injective.of_space frame3.space).apart (localPush.readable retR80).1 scratchW84.1
    apply Or.inr
    have lo := p.memory.stackLo
    rw [show (c.buffers.sp - 12).toNat = c.buffers.sp.toNat - 12 from rsp_sub_toNat (k := 12) lo,
        show (c.buffers.sp - 8).toNat = c.buffers.sp.toNat - 8 from rsp_sub_toNat (k := 8) (by omega)]
    omega
  have ro := p.memory.rounding hScales
  have ro3 : Musl.Libm.Roundf.Reads (Musl.Libm.placement π.sym "roundf") m3 :=
    ⟨frame3.readable ro.at0, frame3.readable ro.at1, frame3.readable ro.at2, frame3.readable ro.at3,
      ro.align3, frame3.readable ro.at4, frame3.readable ro.at5, frame3.readable ro.at6, ro.align6⟩
  have preRound : (Musl.Libm.Scratch.spec Img.image.code
      (Musl.Libm.Roundf.Reads (Musl.Libm.placement π.sym "roundf")) 4).pre child args7 m3 := by
    refine ⟨⟨rfl, rfl⟩, ⟨⟨argSp ▸ localPush.readable retR80, retVal ▸ p.memory.continuation⟩,
      MxcsrMasked.of_saved (ctrl7.trans ctrl6) p.masks, ro3, scratchAddr ▸ scratchW84, ?_⟩⟩
    rw [argSp, scratchAddr]; exact apart80_84
  obtain ⟨o, ⟨abi, roundFrame, _⟩, resume⟩ := StepsLe.call (Musl.Libm.Roundf.within roundLookup) quantizeLookup site7 preRound
  have accept : Frame.accepts (some ⟨64, pc53⟩) o.tag = true := by rw [abi.1, retVal]; simp
  have enter8 : Thread.enter Img.image "quantize" 8 o.values o.store [] =
      some (atBlock 8 (b8 π) o.values o.store) := by
    rw [Thread.enter_of_func quantizeLookup]; rfl
  obtain ⟨m7, hm7, path7⟩ := resume _ accept enter8
  have frame4 : KeptBytes c.call.mem o.store W :=
    extendStackSlot p hStackW frame3 (d := 84) (len := 4) (by decide) (by decide)
      (by rw [← slot84, ← scratchAddr]; exact roundFrame)
  obtain ⟨a3, _, _, _, a14, _, aCtrl⟩ := abi.2.2
  have r3_8 : word o.values 3 = 0 := a3.trans bx7
  have desc8 : word o.values 14 = c.buffers.descriptor := a14.trans (r14_7.trans reg6.desc)
  have descRead0 : Readable o.store c.buffers.descriptor 8 :=
    frame4.readable (p.memory.descriptor.sub (by omega) (by omega))
  have qZero8 : memLoad o.store c.buffers.descriptor 64 = 0 :=
    (descQAfterStackAndScale p hScales frame4).trans hQ
  have mx8 : MxcsrMasked o.values := MxcsrMasked.of_saved (aCtrl.trans (ctrl7.trans ctrl6)) p.masks
  obtain ⟨u, faultSteps, storeEq, stackEq, atSite⟩ :=
    byteBlockFaultWithStore o.values o.store [] c.buffers r3_8 desc8 descRead0 qZero8 mx8
  have hLen7 : ((ir Img.place_quantize).counts (atBlock 7 (b7 π) w6 m2).label).length = 7 := rfl
  have hIdx7 : (atBlock 7 (b7 π) w6 m2).index = 0 := rfl
  exact ⟨((m0 + m6) + m7) + 2, u, by omega,
    ((path0.trans path6).trans path7).trans faultSteps,
    storeEq.symm ▸ frame4, stackEq, atSite⟩

/-- Unified `quantize` null-buffer fault theorem: under `FaultPre` (where `c.q = 0 ∨ c.scales = 0`),
    execution from block 0 reaches either the b6 scale store (`0x401950`, when `c.scales = 0`)
    or the b8 byte store (`0x401987`, when `c.scales ≠ 0 ∧ c.q = 0`) within 528 steps,
    preserving the kernel space and process state via `KeptBytes`. -/
theorem faultWithStore {c : Activation} (p : FaultPre Img.image.code Img.place_quantize c) :
    ∃ (site : NullStore) (n : Nat) (u : Thread KernelData), n ≤ 528 ∧
      StepsN Img.image n (atBlock 0 (b0 Img.place_quantize) c.call.args c.call.mem) u ∧
      KeptBytes c.call.mem u.cursor.store
        (if c.scales = 0 then [(c.slot 84, 84)] else [(c.slot 84, 84), (c.scales, 4)]) ∧
      u.stack = [] ∧
      ∀ (frames : List (Frame KernelData)) (k : KernelData), (Memory.space k).mappingAt? 0 = none →
        Llama2c.BuildTokenizer.Encode.FaultAt site.pc 0 ((u.withStack frames).withStore k) ∧
        Llama2c.BuildTokenizer.Represented.WordAt ((u.withStack frames).withStore k) site.indexReg 0 := by
  by_cases hs : c.scales = 0
  · obtain ⟨n, u, hn, path, kept, stack, atSite⟩ := scaleFaultWithStore p hs
    exact ⟨.scale, n, u, by omega, path, by simp only [hs, ↓reduceIte]; exact kept, stack, atSite⟩
  · have hq : c.q = 0 := p.null.resolve_right hs
    obtain ⟨n, u, hn, path, kept, stack, atSite⟩ := byteFaultWithStore p hs hq
    exact ⟨.byte, n, u, hn, path, by simp only [hs, ↓reduceIte]; exact kept, stack, atSite⟩

/-- Timer-aware `CallsSegment` packaging of a `quantize` null-buffer fault, mirroring
    `Llama2c.BuildTokenizer.Encode.sortedFaultGameWithTimers` / `bosFaultGameWithTimers` /
    `scratchFaultGameWithTimers`. -/
theorem faultGameWithTimers {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {acc : List α} {c : Activation} (st : List (Frame KernelData))
    (p : FaultPre Img.image.code Img.place_quantize c)
    (hole : (Memory.space c.call.mem).mappingAt? 0 = none)
    (low : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space c.call.mem))
    (process : Llama2c.BuildTokenizer.FaultProcess c.call.mem tid)
    (task : CallsTaskEntry c.call.mem tid)
    (finish : ∀ (site : NullStore) (u : Thread KernelData),
      Llama2c.BuildTokenizer.Encode.FaultAt site.pc 0 u →
      Llama2c.BuildTokenizer.Represented.WordAt u site.indexReg 0 →
      Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u) →
      Q acc u) :
    CallsSegment L tid obs Q 528 acc ((atBlock 0 (b0 Img.place_quantize) c.call.args c.call.mem).withStack st) := by
  obtain ⟨site, n, u, hn, path, kept, stackEq, atSite⟩ := faultWithStore p
  have pathSt := path.append st
  have loc0 : ExpiryLocalImage Img.image → ExpiryLocal Img.image.code (b0 Img.place_quantize) :=
    fun loc => loc "quantize" _ 0 _ quantizeLookup rfl
  refine (CallsInvariant.steps (b := 0) loc0 pathSt ?_).mono (by omega)
  apply Musl.Stdio.CallReturn.afterExpiries
  intro k elapsed
  have spaceU : Memory.space u.cursor.store = Memory.space c.call.mem := kept.space
  have spaceK : Memory.space k = Memory.space c.call.mem :=
    (congrArg (·.getD {}) elapsed.memory.1).trans spaceU
  have ⟨atFault, idx⟩ := atSite (u.stack ++ st) k (spaceK ▸ hole)
  obtain ⟨_, memEq⟩ := kept.eq
  have taskU : CallsTaskEntry u.cursor.store tid :=
    task.of_tasks (by rw [memEq]) (by rw [memEq])
  have taskK : CallsTaskEntry k tid :=
    taskU.of_tasks elapsed.memory.2.2.1 elapsed.memory.2.2.2
  have procK : Llama2c.BuildTokenizer.FaultProcess k tid :=
    Llama2c.BuildTokenizer.Encode.faultProcessAfterTimers (process.kept kept) elapsed
  have cert : Nonempty (StoreFaultThread Img.instrs.knows Img.image tid ((u.withStack (u.stack ++ st)).withStore k)) :=
    site.thread atFault idx taskK.current procK (spaceK ▸ low)
  exact finish site _ atFault idx cert

end ProvableZdr.Llama2c.Compute.Quantize
