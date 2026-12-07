import ProvableZdr.Llama2c.Musl.Fmt.StrtoxZero
import ProvableZdr.Llama2c.Img.Evals336

/-! `strtod(s, NULL)` and `atof(s)` for `s = "0"`: the call into strtox, the
`fstpl` at 0x40c134 that pops the x87 zero into the binary64 return slot,
`movsd` into XMM0, and atof's tail jump. -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Strtod
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open ProvableZdr.Llama2c.Musl.Fmt.Decfloat (Fpu LoadedZero LoadedZero.congr)
open ProvableZdr.Llama2c.Musl.Fmt.Floatscan (bitsSlot eminSlot)
open Prelude.Execution.CallingConvention (mxcsrControlBits)

/-- Extended zero pops to binary64 zero with no flag and no rounding, at every
control word (as `Stdio.Zero.storeValue`). -/
theorem store_zero (cw : BitVec 16) : X87ToFloatOk 64 cw 0 ∧ x87ToFloat 64 cw 0 = (0, false, 0) :=
  ⟨⟨(0, false, 0), rfl⟩, rfl⟩

set_option maxRecDepth 8192 in
theorem lookup : image.func "strtod" = some (Fn.strtod.ir place_strtod) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.strtod.fn, place_strtod⟩)
    (i := entries.findIdx (fun e => e.fn.name == "strtod")) rfl

set_option maxRecDepth 8192 in
theorem lookupAtof : image.func "atof" = some (Fn.atof.ir place_atof) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.atof.fn, place_atof⟩)
    (i := entries.findIdx (fun e => e.fn.name == "atof")) rfl

noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData := ⟨"strtod", b, 0, ⟨v, body place_strtod, m⟩, []⟩

theorem pc3 : place_strtod.pc Fn.strtod.code 3 = 0x40c134 := by decide +kernel

set_option maxRecDepth 16384 in
/-- `sub $0x18, %rsp; mov $1, %edx; call strtox`. -/
theorem stage0 (v : Regs) (m : KernelData) (w : Writable code m (word v 4 - 32) 8) :
    ∃ u, (block 0 Fn.strtod.b0 v m).blockStep image =
        .ofOption (Thread.enterFn image "strtox" u (memStore m (word v 4 - 32) (0x40c134 : BitVec 64))
          [.call "strtod" 1 (some ⟨64, 0x40c134⟩)]) ∧
      word u 4 = word v 4 - 32 ∧ word u 2 = 1 ∧ u[6] = v[6] ∧ u[7] = v[7] ∧ u[3] = v[3] ∧ u[5] = v[5] ∧
      u[12] = v[12] ∧ u[13] = v[13] ∧ u[14] = v[14] ∧ u[15] = v[15] ∧ Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.strtod.b0_eval]
    dsimp only
    simp only [image_code]
    unfold word at w
    erw [ite_eq_left w]
    simp only [Thread.transfer_call_fn]
    rw [pc3]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The release x87 result after strtox: `fstpl 0x8(%rsp)` pops the extended zero
into the spill slot, `movsd` loads it into XMM0, and strtod returns. -/
theorem stage1 (v : Regs) (m : KernelData)
    (fcw : FcwMasked (v[51].get 16)) (es : fswES (v[48].get 16) = 0)
    (tag : ftwTag (v[50].get 16) (fswTop (v[48].get 16)) ≠ 3)
    (zero : fprArg v (fswTop (v[48].get 16)) = 0)
    (w : Writable code m (word v 4 + 8) 8) (r8 : Readable m (word v 4 + 8) 8)
    (r24 : Readable m (word v 4 + 24) 8)
    (low : (memLoad (memStore m (word v 4 + 8) (0 : BitVec 64)) (word v 4 + 24) 64).toNat < Memory.userLimit) :
    ∃ o, (block 1 Fn.strtod.b1 v m).blockStep image = .done o ∧
      o.tag = some ⟨64, memLoad (memStore m (word v 4 + 8) (0 : BitVec 64)) (word v 4 + 24) 64⟩ ∧
      o.store = memStore m (word v 4 + 8) (0 : BitVec 64) ∧ word o.values 4 = word v 4 + 32 ∧
      o.values[23].get 64 = 0 ∧
      o.values[48].get 16 = fswRest (fswSetTop (fswRest (v[48].get 16)) (fswTop (v[48].get 16) + 1)) ∧
      o.values[50].get 16 = ftwSet (v[50].get 16) (fswTop (v[48].get 16)) 3 ∧
      o.values[3] = v[3] ∧ o.values[5] = v[5] ∧ o.values[12] = v[12] ∧ o.values[13] = v[13] ∧
      o.values[14] = v[14] ∧ o.values[15] = v[15] ∧
      o.values[39] = v[39] ∧ o.values[51] = v[51] ∧ o.values[53] = v[53] ∧
      (∀ q : BitVec 3, fprArg o.values q = fprArg v q) := by
  obtain ⟨okv, val⟩ := store_zero (v[51].get 16)
  have ok := (entries_ok_true (place_strtod.pc Fn.strtod.code 3) v m).mpr ⟨fcw, es, tag, zero ▸ okv⟩
  have fv := entries_fstp64Value (place_strtod.pc Fn.strtod.code 3) v m
  rw [zero, val] at fv
  have addr := entries_addr_d8 (place_strtod.pc Fn.strtod.code 3) v m 8 (place_strtod.pc Fn.strtod.code 3 + 4)
  have e8 : (8 : BitVec 8).signExtend 64 = 8 := by decide
  rw [e8] at addr
  simp only [x87Entries] at ok fv addr
  have back : memLoad (memStore m (word v 4 + 8) (0 : BitVec 64)) (word v 4 + 8) 64 = 0 :=
    memLoad_memStore_kernel code m _ (by decide) (by decide) _ w
  have r8' : Readable (memStore m (word v 4 + 8) (0 : BitVec 64)) (word v 4 + 8) 8 := by
    rw [readable_memStore_iff]; exact r8
  have r24' : Readable (memStore m (word v 4 + 8) (0 : BitVec 64)) (word v 4 + 24) 8 := by
    rw [readable_memStore_iff]; exact r24
  unfold word at w back r8' r24' low
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.strtod.b1_eval]
    dsimp only
    simp only [image_code]
    rw [fv]
    simp only [ok, addr, w, and_self, ↓reduceIte]
    rw [back]
    simp only [r8', ↓reduceIte]
    simp only [r24', low, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun q => ?_⟩
  · dsimp only [X86Proofs.CFG.reduceGetElem]; simp only [Value.get, BitVec.setWidth_eq, fswOrFlags_zero, fswTop_fswRest]
  · dsimp only [X86Proofs.CFG.reduceGetElem]; simp only [Value.get, BitVec.setWidth_eq, fswTop_fswRest]
  · have cases : ∀ r : BitVec 3, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by decide
    rcases cases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ### The x87 unit after the load and the pop -/

theorem fsw_roundtrip (F0 : BitVec 16) :
    fswRest (fswSetTop (fswRest (fswRest (fswSetTop (fswRest F0) (fswTop F0 - 1))))
      (fswTop (fswRest (fswSetTop (fswRest F0) (fswTop F0 - 1))) + 1)) = fswRest F0 := by
  simp only [fswRest_fswSetTop, fswRest_fswRest, fswTop_fswRest, fswTop_fswSetTop, bv3_sub1_add1,
    fswSetTop_fswSetTop]
  have := fswSetTop_self (fswRest F0)
  rwa [fswTop_fswRest] at this

theorem ftw_roundtrip (T F0 : BitVec 16) (h : ftwTag T (fswTop F0 + 7) = 3) :
    ftwSet (ftwSet T (fswTop F0 - 1) 1) (fswTop (fswRest (fswSetTop (fswRest F0) (fswTop F0 - 1)))) 3 = T := by
  rw [fswTop_fswRest, fswTop_fswSetTop, ftwSet_ftwSet, ← bv3_add7, ← h, ftwSet_ftwTag]

/-! ### The release contract -/

/-- `atof(s)` or `strtod(s, NULL)` for `s = "0"`. The frame is the 0x21d8 bytes
below RSP that strtod, strtox, `__floatscan` and decfloat use, and the return
slot. The MXCSR and x87 preconditions are those of the instructions on the
path: masked SSE and x87 exceptions, Linux's default MXCSR control bits, no
pending x87 exception, and an empty register below TOP. -/
structure Input (c : Call) : Prop where
  ret : c.Returnable
  frame : Region c.mem (c.rsp - 8664) 8672
  src : Readable c.mem (word c.args 7) 2
  zero : memLoad c.mem (word c.args 7) 8 = 48
  nul : memLoad c.mem (word c.args 7 + 1) 8 = 0
  srcFrame : Apart c.mem (word c.args 7) 2 (c.rsp - 8664) 8672
  bits : Readable c.mem bitsSlot 4
  emin : Readable c.mem eminSlot 4
  mx : MxDefault (c.args[39].get 32)
  fcw : FcwMasked (c.args[51].get 16)
  es : fswES (c.args[48].get 16) = 0
  empty : ftwTag (c.args[50].get 16) (fswTop (c.args[48].get 16) + 7) = 3

/-- `+0.0` in XMM0; the x87 unit back at its entry TOP and tags (condition
codes cleared, the stale register below TOP holding the popped zero); MXCSR,
FCW and the ABI registers kept; writes only below RSP. -/
def Post (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ o.values[23].get 64 = 0 ∧
  o.values[48].get 16 = fswRest (c.args[48].get 16) ∧ o.values[50].get 16 = c.args[50].get 16 ∧
  o.values[51] = c.args[51] ∧ o.values[39].get 32 = c.args[39].get 32 ∧
  (∀ r : BitVec 3, fprArg o.values r = if r = fswTop (c.args[48].get 16) - 1 then 0 else fprArg c.args r) ∧
  KeptBytes c.mem o.store [(c.rsp - 8664, 8664)]

def strtodSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Input c ∧ word v 6 = 0
  post := Post

def atofSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Input c
  post := Post

def strtodFrameSpec : FnSpec KernelData := AtofFrame.withFrame strtodSpec fun c o =>
  KeptBytes c.mem o.store (AtofFrame.ranges (c.rsp-8664) 8664)

def atofFrameSpec : FnSpec KernelData := AtofFrame.withFrame atofSpec fun c o =>
  KeptBytes c.mem o.store (AtofFrame.ranges (c.rsp-8664) 8664)

theorem arithA (r : BitVec 64) : r - 32 = r - 8664 + BitVec.ofNat 64 8632 := by bv_omega
theorem arithB (r : BitVec 64) : r - 8664 + BitVec.ofNat 64 8632 - 8632 = r - 8664 := by bv_omega
theorem arithC (r : BitVec 64) : r - 8664 + BitVec.ofNat 64 8632 + 8 + 8 = r - 8664 + BitVec.ofNat 64 8648 := by bv_omega
theorem arithD (r : BitVec 64) : r - 8664 + BitVec.ofNat 64 8632 + 8 + 24 = r - 8664 + BitVec.ofNat 64 8664 := by bv_omega
theorem arithE (r : BitVec 64) : r - 8664 + BitVec.ofNat 64 8664 = r := by bv_omega
theorem arithF (r : BitVec 64) : r - 8664 + BitVec.ofNat 64 8632 + 8 + 32 = r + 8 := by bv_omega

set_option maxRecDepth 16384 in
/-- strtod for `"0"` with a null end pointer: `+0.0` in XMM0. -/
theorem strtod_withinFrame : SatisfiesWithin image "strtod" strtodFrameSpec (fun _ => 280) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, h, endp⟩
  change Call at c
  have frame := h.frame
  have frameLow := frame.low
  have entry : Thread.enterFn image "strtod" c.args c.mem [] = some (block 0 Fn.strtod.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have hrsp : word c.args 4 = c.rsp := rfl
  obtain ⟨u0, s0, b4, b2, e6, e7, e3, e5, e12, e13, e14, e15, f0⟩ := stage0 c.args c.mem
    (by rw [hrsp, arithA]; exact frame.writeAt 8632 8 (by decide) (by decide))
  rw [hrsp, arithA] at s0 b4
  have sp1 : Memory.space (memStore c.mem (c.rsp - 8664 + BitVec.ofNat 64 8632) (0x40c134 : BitVec 64)) = Memory.space c.mem := space_memStore _ _ _
  have frame1 := frame.ofSpace sp1
  have srcLow := h.src.1
  have kept1 : KeptBytes c.mem (memStore c.mem (c.rsp - 8664 + BitVec.ofNat 64 8632) (0x40c134 : BitVec 64)) [(c.rsp - 8664, 8664)] := by
    have addr := toNat_add_ofNat frameLow (show 8632 < 8672 by omega)
    exact (KeptBytes.refl _ _).extend (KeptBytes.store _ _ _) (List.mem_singleton_self _) (by omega) (by omega) (by omega)
  have srcB : Apart c.mem (word c.args 7) 2 (c.rsp - 8664) 8664 := h.srcFrame.sub frameLow (by simp) (by simp)
  have byte1 (k : Nat) (hk : k < 2) :
      memLoad (memStore c.mem (c.rsp - 8664 + BitVec.ofNat 64 8632) (0x40c134 : BitVec 64)) (word c.args 7 + BitVec.ofNat 64 k) 8 = memLoad c.mem (word c.args 7 + BitVec.ofNat 64 k) 8 := by
    have a := toNat_add_ofNat srcLow hk
    apply kept1.load (h.src.sub (by omega) (by omega)).1
    intro r hr; rw [List.mem_singleton] at hr; subst hr
    exact (srcB.symm.sub srcLow (by omega) (by omega)).symm
  have xPre : Strtox.spec.pre ⟨u0, (memStore c.mem (c.rsp - 8664 + BitVec.ofNat 64 8632) (0x40c134 : BitVec 64))⟩ u0 (memStore c.mem (c.rsp - 8664 + BitVec.ofNat 64 8632) (0x40c134 : BitVec 64)) := by
    have r1 : Call.rsp ⟨u0, (memStore c.mem (c.rsp - 8664 + BitVec.ofNat 64 8632) (0x40c134 : BitVec 64))⟩ - 8632 = c.rsp - 8664 := by change word u0 4 - 8632 = _; rw [b4]; exact arithB _
    have s7 : word u0 7 = word c.args 7 := congrArg (Value.get 64) e7
    refine ⟨⟨rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals try dsimp only
    · refine ⟨?_, ?_⟩
      · change Readable _ (word u0 4) 8; rw [b4]; exact frame1.readAt 8632 8 (by decide) (by decide)
      · change (memLoad _ (word u0 4) 64).toNat < _; rw [b4, frame.hit (a := 8632) _ rfl (by decide)]; decide
    · rw [r1]; have := frame1.sub 0 8640 (by decide) (by decide); rwa [BitVec.add_zero] at this
    · rw [s7]; exact kept1.readable h.src
    · rw [s7]; have := byte1 0 (by decide); rw [BitVec.add_zero] at this; rw [this]; exact h.zero
    · rw [s7]; exact (byte1 1 (by decide)).trans h.nul
    · rw [s7, r1]; exact Apart.of_space' sp1 (h.srcFrame.sub frameLow (by simp) (by simp))
    · exact (congrArg (Value.get 64) e6).trans endp
    · change (word u0 2).setWidth 32 = 1; rw [b2]; rfl
    · exact kept1.readable h.bits
    · exact kept1.readable h.emin
    · rw [congrArg (Value.get 32) f0.mx]; exact h.mx
    · rw [congrArg (Value.get 16) f0.cw]; exact h.fcw
    · rw [congrArg (Value.get 16) f0.sw]; exact h.es
    · rw [congrArg (Value.get 16) f0.tw, congrArg (Value.get 16) f0.sw]; exact h.empty
  obtain ⟨o1, ⟨⟨⟨o1tag, o1rsp, o1keep⟩, o1lz, o1kept⟩, tight⟩, resume⟩ := StepsLe.call Strtox.withinFrame lookup s0 xPre
  have enter1 : Thread.enter image "strtod" 1 o1.values o1.store [] = some (block 1 Fn.strtod.b1 o1.values o1.store) := by
    simp [Thread.enter_of_func lookup, Fn.strtod.ir]
  have acc : Frame.accepts (some ⟨64, 0x40c134⟩) o1.tag = true := by
    have hret : Call.ret ⟨u0, (memStore c.mem (c.rsp - 8664 + BitVec.ofNat 64 8632) (0x40c134 : BitVec 64))⟩ = 0x40c134 := by
      change memLoad (memStore c.mem (c.rsp - 8664 + BitVec.ofNat 64 8632) (0x40c134 : BitVec 64)) (word u0 4) 64 = _; rw [b4]; exact frame.hit (a := 8632) _ rfl (by decide)
    rw [o1tag, hret]; rfl
  have run := resume _ acc enter1
  have lz : LoadedZero u0 o1.values := o1lz
  change word o1.values 4 = word u0 4 + 8 at o1rsp
  rw [b4] at o1rsp
  have r1' : Call.rsp ⟨u0, (memStore c.mem (c.rsp - 8664 + BitVec.ofNat 64 8632) (0x40c134 : BitVec 64))⟩ - 8632 = c.rsp - 8664 := by change word u0 4 - 8632 = _; rw [b4]; exact arithB _
  have ok1 : KeptBytes (memStore c.mem (c.rsp - 8664 + BitVec.ofNat 64 8632) (0x40c134 : BitVec 64)) o1.store [(c.rsp - 8664, 8632)] := by
    have := o1kept; dsimp only at this; rw [r1'] at this; exact this
  have sp2 : Memory.space o1.store = Memory.space c.mem := ok1.space.trans sp1
  have frame2 := frame.ofSpace sp2
  -- the x87 state after strtox
  have F0 : u0[48].get 16 = c.args[48].get 16 := congrArg (Value.get 16) f0.sw
  have T0 : u0[50].get 16 = c.args[50].get 16 := congrArg (Value.get 16) f0.tw
  have fsw1 := lz.fsw
  have ftw1 := lz.ftw
  rw [F0] at fsw1
  rw [F0, T0] at ftw1
  have top1 : fswTop (o1.values[48].get 16) = fswTop (c.args[48].get 16) - 1 := by
    rw [fsw1, fswTop_fswRest, fswTop_fswSetTop]
  have retv : memLoad (memStore o1.store (c.rsp - 8664 + BitVec.ofNat 64 8648) (0 : BitVec 64))
      (c.rsp - 8664 + BitVec.ofNat 64 8664) 64 = c.ret := by
    refine (frame.skip (a := 8664) (b := 8648) (w := 64) (r := 64) _ sp2 (by decide)).trans ?_
    refine (ok1.load (frame1.readAt 8664 8 (by decide) (by decide)).1 (fun r hr => ?_)).trans ?_
    · rw [List.mem_singleton] at hr; subst hr
      have := frame1.apartAt 8664 8 0 8632 (by decide) (by decide) (by decide) (by decide) (by decide)
      rwa [BitVec.add_zero] at this
    · refine (frame.skip (a := 8664) (b := 8632) (w := 64) (r := 64) _ rfl (by decide)).trans ?_
      rw [arithE]; rfl
  obtain ⟨o2, s1, o2tag, o2store, o2rsp, o2x, o2sw, o2tw, g3, g5, g12, g13, g14, g15, g39, g51, g53, gfpr⟩ :=
    stage1 o1.values o1.store
      (by rw [congrArg (Value.get 16) lz.fcw, congrArg (Value.get 16) f0.cw]; exact h.fcw)
      (by rw [fsw1, fswES_fswRest, fswES_fswSetTop, fswES_fswRest]; exact h.es)
      (by rw [top1, ftw1, ftwTag_ftwSet_self]; decide)
      (by rw [top1, lz.fpr, F0, if_pos rfl])
      (by rw [o1rsp, arithC]; exact frame2.writeAt 8648 8 (by decide) (by decide))
      (by rw [o1rsp, arithC]; exact frame2.readAt 8648 8 (by decide) (by decide))
      (by rw [o1rsp, arithD]; exact frame2.readAt 8664 8 (by decide) (by decide))
      (by rw [o1rsp, arithC, arithD, retv]; exact h.ret.2)
  rw [o1rsp, arithC, arithD, retv] at o2tag
  refine ⟨_, o2, entry, ?_, ?_⟩
  · have e := run.exec (ExecWithin.doneAt lookup s1 (by decide : (Fn.strtod.counts 1).length ≤ 5))
    refine e.mono ?_
    change _ ≤ 280
    dsimp only
    decide
  · refine ⟨?_, ?narrow⟩
    case narrow =>
      change KeptBytes c.mem o2.store (AtofFrame.ranges (c.rsp-8664) 8664)
      rw [o2store,o1rsp,arithC]
      dsimp only at tight
      rw [r1'] at tight
      refine AtofFrame.storeStack _ ?_ frameLow (by decide) (by decide) (by decide)
      apply AtofFrame.compose _ tight frameLow (by decide) (by decide) _
      · exact AtofFrame.storeStack _ (KeptBytes.refl _ _) frameLow (by decide) (by decide) (by decide)
      · intro r hr; cases hr
    change Post c o2
    have fprU (r : BitVec 3) : fprArg u0 r = fprArg c.args r := by
      have cases : ∀ r : BitVec 3, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by decide
      rcases cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact congrArg (Value.get 80) f0.f0
      · exact congrArg (Value.get 80) f0.f1
      · exact congrArg (Value.get 80) f0.f2
      · exact congrArg (Value.get 80) f0.f3
      · exact congrArg (Value.get 80) f0.f4
      · exact congrArg (Value.get 80) f0.f5
      · exact congrArg (Value.get 80) f0.f6
      · exact congrArg (Value.get 80) f0.f7
    have mxEq : o2.values[39].get 32 = c.args[39].get 32 :=
      (congrArg (Value.get 32) g39).trans (lz.mx.trans (congrArg (Value.get 32) f0.mx))
    have fsEq : o2.values[53] = c.args[53] := g53.trans (lz.fs.trans f0.fs)
    refine ⟨⟨o2tag, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, o2x, ?_, ?_, g51.trans (lz.fcw.trans f0.cw), mxEq, ?_, ?_⟩
    · rw [o2rsp, o1rsp]; exact arithF _
    · exact (congrArg (Value.get 64) g3).trans (o1keep.1.trans (congrArg (Value.get 64) e3))
    · exact (congrArg (Value.get 64) g5).trans (o1keep.2.1.trans (congrArg (Value.get 64) e5))
    · exact (congrArg (Value.get 64) g12).trans (o1keep.2.2.1.trans (congrArg (Value.get 64) e12))
    · exact (congrArg (Value.get 64) g13).trans (o1keep.2.2.2.1.trans (congrArg (Value.get 64) e13))
    · exact (congrArg (Value.get 64) g14).trans (o1keep.2.2.2.2.1.trans (congrArg (Value.get 64) e14))
    · exact (congrArg (Value.get 64) g15).trans (o1keep.2.2.2.2.2.1.trans (congrArg (Value.get 64) e15))
    · exact savedControls_of_eq (congrArg (Value.get 64) fsEq) (congrArg mxcsrControlBits mxEq)
    · rw [o2sw, fsw1]; exact fsw_roundtrip _
    · rw [o2tw, ftw1, fsw1]; exact ftw_roundtrip _ _ h.empty
    · intro r; rw [gfpr, lz.fpr, F0, fprU]
    · rw [o2store, o1rsp, arithC]
      have k2 : KeptBytes c.mem o1.store [(c.rsp - 8664, 8664)] :=
        kept1.absorb ok1 (fun w hw => by
          rw [List.mem_singleton] at hw; subst hw
          refine ⟨_, List.mem_singleton_self _, ?_, ?_, ?_⟩ <;> dsimp only <;> omega)
      have addr := toNat_add_ofNat frameLow (show 8648 < 8672 by omega)
      exact k2.extend (KeptBytes.store _ _ _) (List.mem_singleton_self _) (by omega) (by omega) (by omega)

/-- A tail dispatch keeps the return word (copied from `Fn.Tail`). -/
theorem tail_returnable {c : Call} {v : Regs} (keep : Keep c.args v)
    (ret : c.Returnable) : (Call.mk v c.mem).Returnable := by
  have rsp : (Call.mk v c.mem).rsp = c.rsp := congrArg (Value.get 64) keep.2.1
  simpa only [Call.Returnable, Call.ret, rsp] using ret

/-- (copied from `Fn.Tail`) -/
theorem tail_returns {c : Call} {v : Regs} (keep : Keep c.args v)
    {o : CFG.Output Value KernelData Reg.count} (post : (Call.mk v c.mem).Returns o) :
    c.Returns o := by
  have rsp : (Call.mk v c.mem).rsp = c.rsp := congrArg (Value.get 64) keep.2.1
  obtain ⟨k3, _, k5, k12, k13, k14, k15, ctrl⟩ := keep
  have saved : CalleeSavedKept c.args v :=
    ⟨congrArg (Value.get 64) k3, congrArg (Value.get 64) k5, congrArg (Value.get 64) k12,
     congrArg (Value.get 64) k13, congrArg (Value.get 64) k14, congrArg (Value.get 64) k15, ctrl⟩
  exact ⟨by simpa only [Call.ret, rsp] using post.1,
    post.2.1.trans (congrArg (· + 8) rsp), saved.trans post.2.2⟩

set_option maxRecDepth 16384 in
/-- **`atof("0")`**: `xor %esi,%esi; jmp strtod`, then the strtod contract.
XMM0 holds binary64 `+0.0` at the return to the caller. -/
theorem atof_withinFrame : SatisfiesWithin image "atof" atofFrameSpec (fun _ => 282) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, h⟩
  change Call at c
  have entry : Thread.enterFn image "atof" c.args c.mem [] =
      some ⟨"atof", 0, 0, ⟨c.args, Fn.atof.b0 place_atof, c.mem⟩, []⟩ := by
    rw [Thread.enterFn_of_func lookupAtof]; rfl
  have jump : ∃ v, (⟨"atof", 0, 0, ⟨c.args, Fn.atof.b0 place_atof, c.mem⟩, []⟩ : Thread KernelData).blockStep image =
      .ofOption (Thread.enterFn image "strtod" v c.mem []) ∧ word v 6 = 0 ∧ Keep c.args v ∧ v[7] = c.args[7] ∧
      Fpu v c.args := by
    refine ⟨?_, ?step, ?_⟩
    case step =>
      rw [Thread.blockStep_enter lookupAtof, Fn.atof.b0_eval, Thread.transfer_jump_fn]
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨v, jump, v6, keep, v7, fv⟩ := jump
  have rsp : Call.rsp ⟨v, c.mem⟩ = c.rsp := congrArg (Value.get 64) keep.2.1
  have w7 : word v 7 = word c.args 7 := congrArg (Value.get 64) v7
  have h' : Input ⟨v, c.mem⟩ := by
    refine ⟨tail_returnable keep h.ret, ?_, ?_, ?_, ?_, ?_, h.bits, h.emin, ?_, ?_, ?_, ?_⟩
    all_goals try dsimp only
    · rw [rsp]; exact h.frame
    · rw [w7]; exact h.src
    · rw [w7]; exact h.zero
    · rw [w7]; exact h.nul
    · rw [w7, rsp]; exact h.srcFrame
    · rw [congrArg (Value.get 32) fv.mx]; exact h.mx
    · rw [congrArg (Value.get 16) fv.cw]; exact h.fcw
    · rw [congrArg (Value.get 16) fv.sw]; exact h.es
    · rw [congrArg (Value.get 16) fv.tw, congrArg (Value.get 16) fv.sw]; exact h.empty
  obtain ⟨t, o, ent, run, ⟨⟨ret, x0, sw, tw, cw, mx, fpr, kept⟩, tight⟩⟩ := strtod_withinFrame ⟨v, c.mem⟩ v c.mem ⟨⟨rfl, rfl⟩, h', v6⟩
  rw [ent] at jump
  have fprV (r : BitVec 3) : fprArg v r = fprArg c.args r := by
    have cases : ∀ r : BitVec 3, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by decide
    rcases cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact congrArg (Value.get 80) fv.f0
    · exact congrArg (Value.get 80) fv.f1
    · exact congrArg (Value.get 80) fv.f2
    · exact congrArg (Value.get 80) fv.f3
    · exact congrArg (Value.get 80) fv.f4
    · exact congrArg (Value.get 80) fv.f5
    · exact congrArg (Value.get 80) fv.f6
    · exact congrArg (Value.get 80) fv.f7
  have sw0 : v[48].get 16 = c.args[48].get 16 := congrArg (Value.get 16) fv.sw
  refine ⟨_, o, entry, (ExecWithin.step lookupAtof (N := 2) (by decide) (by decide) jump run).mono (by
    change _ ≤ 282; dsimp only; decide), ?_⟩
  refine ⟨?_, ?narrow⟩
  case narrow =>
    dsimp only at tight
    rw [rsp] at tight
    exact tight
  refine ⟨tail_returns keep ret, x0, ?_, ?_, cw.trans fv.cw, mx.trans (congrArg (Value.get 32) fv.mx), ?_, ?_⟩
  · rw [sw]; exact congrArg fswRest sw0
  · rw [tw]; exact congrArg (Value.get 16) fv.tw
  · intro r; rw [fpr, sw0, fprV]
  · have := kept; dsimp only at this; rw [rsp] at this; exact this

/-- At main's call with RSP = B − 8, the native stores stay in the bottom
100 bytes and the top 664 bytes of the conversion frame. In particular both
future prompt terminators retain their incoming values. -/
theorem atofMainFrame {c : Call} {o : CFG.Output Value KernelData Reg.count} {B : BitVec 64}
    (sp : c.rsp=B-8) (input : Input c) (post : atofFrameSpec.post c o) :
    KeptBytes c.mem o.store [(B-8672,100),(B-672,664)] ∧
      memLoad o.store (B-1729) 8 = memLoad c.mem (B-1729) 8 ∧
      memLoad o.store (B-1217) 8 = memLoad c.mem (B-1217) 8 := by
  have tight := post.2
  change KeptBytes c.mem o.store (AtofFrame.ranges (c.rsp-8664) 8664) at tight
  have readGap (off : Nat) (lower : 100≤off) (upper : off+1≤8000) :
      memLoad o.store (c.rsp-8664+BitVec.ofNat 64 off) 8 =
        memLoad c.mem (c.rsp-8664+BitVec.ofNat 64 off) 8 := by
    apply tight.load (input.frame.readAt off 1 (by omega) (by decide)).1
    intro r hr
    simp only [AtofFrame.ranges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · have sep := input.frame.apartAt off 1 0 100 (by omega) (by decide) (by decide)
        (by decide) (Or.inr (by omega))
      rwa [BitVec.add_zero] at sep
    · exact input.frame.apartAt off 1 8000 664 (by omega) (by decide) (by decide) (by decide)
        (Or.inl upper)
  refine ⟨?_,?_,?_⟩
  · change KeptBytes c.mem o.store [(c.rsp-8664,100),(c.rsp-8664+8000,664)] at tight
    rwa [sp,show B-8-8664=B-8672 by bv_omega,show B-8672+8000=B-672 by bv_omega] at tight
  · have h := readGap 6943 (by decide) (by decide)
    rwa [sp,show B-8-8664+BitVec.ofNat 64 6943=B-1729 by bv_omega] at h
  · have h := readGap 7455 (by decide) (by decide)
    rwa [sp,show B-8-8664+BitVec.ofNat 64 7455=B-1217 by bv_omega] at h

theorem strtod_within : SatisfiesWithin image "strtod" strtodSpec (fun _ => 280) :=
  AtofFrame.forget strtod_withinFrame

theorem atof_within : SatisfiesWithin image "atof" atofSpec (fun _ => 282) :=
  AtofFrame.forget atof_withinFrame

end ProvableZdr.Llama2c.Musl.Fmt.Strtod
