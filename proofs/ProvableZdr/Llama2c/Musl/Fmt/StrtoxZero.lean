import ProvableZdr.Llama2c.Musl.Fmt.StrtoxSteps

namespace ProvableZdr.Llama2c.Musl.Fmt.Strtox
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open ProvableZdr.Llama2c.Musl.Fmt.Decfloat (Fpu LoadedZero LoadedZero.congr)
open ProvableZdr.Llama2c.Musl.Fmt.Floatscan (bitsSlot eminSlot)
open Prelude.Execution.CallingConvention (mxcsrControlBits)

/-- `strtox(s, NULL, 1)` for `s = "0"`, as `strtod` calls it. The frame covers
strtox's 0x120 bytes, the return slot of `__floatscan` and decfloat's frame. -/
structure Input (c : Call) : Prop where
  ret : c.Returnable
  frame : Region c.mem (c.rsp - 8632) 8640
  src : Readable c.mem (word c.args 7) 2
  zero : memLoad c.mem (word c.args 7) 8 = 48
  nul : memLoad c.mem (word c.args 7 + 1) 8 = 0
  srcFrame : Apart c.mem (word c.args 7) 2 (c.rsp - 8632) 8640
  endp : word c.args 6 = 0
  prec : (word c.args 2).setWidth 32 = 1
  bits : Readable c.mem bitsSlot 4
  emin : Readable c.mem eminSlot 4
  mx : MxDefault (c.args[39].get 32)
  fcw : FcwMasked (c.args[51].get 16)
  es : fswES (c.args[48].get 16) = 0
  empty : ftwTag (c.args[50].get 16) (fswTop (c.args[48].get 16) + 7) = 3

def Post (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ LoadedZero c.args o.values ∧ KeptBytes c.mem o.store [(c.rsp - 8632, 8632)]

def spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Input c
  post := Post

def frameSpec : FnSpec KernelData := AtofFrame.withFrame spec fun c o =>
  KeptBytes c.mem o.store (AtofFrame.ranges (c.rsp-8632) 8632)

theorem entryStore_space (v : Regs) (m : KernelData) : Memory.space (entryStore v m) = Memory.space m := by
  simp only [entryStore, space_memStore]

section Entry
variable {v : Regs} {m : KernelData} (frame : Region m (word v 4 - 8632) 8640)
include frame

theorem entryStore_kept : KeptBytes m (entryStore v m) [(word v 4 - 8632, 8632)] := by
  have low := frame.low
  have w (o : Nat) (ho : o + 8 ≤ 8632) (q : KernelData) (hq : KeptBytes m q [(word v 4 - 8632, 8632)])
      (val : BitVec 64) :
      KeptBytes m (memStore q (word v 4 - 8632 + BitVec.ofNat 64 o) val) [(word v 4 - 8632, 8632)] := by
    have addr := toNat_add_ofNat low (show o < 8640 by omega)
    exact hq.extend (KeptBytes.store _ _ _) (List.mem_singleton_self _) (by omega) (by omega) (by omega)
  simp only [entryStore]
  exact w 8344 (by decide) _ (w 8368 (by decide) _ (w 8440 (by decide) _ (w 8360 (by decide) _
    (w 8600 (by decide) _ (w 8608 (by decide) _ (w 8616 (by decide) _ (w 8624 (by decide) _
    (KeptBytes.refl _ _) _) _) _) _) _) _) _) _

theorem entryStore_loads :
    memLoad (entryStore v m) (word v 4 - 8632 + BitVec.ofNat 64 8600) 64 = word v 3 ∧
    memLoad (entryStore v m) (word v 4 - 8632 + BitVec.ofNat 64 8608) 64 = word v 5 ∧
    memLoad (entryStore v m) (word v 4 - 8632 + BitVec.ofNat 64 8616) 64 = word v 12 ∧
    memLoad (entryStore v m) (word v 4 - 8632 + BitVec.ofNat 64 8624) 64 = word v 13 ∧
    memLoad (entryStore v m) (word v 4 - 8632 + BitVec.ofNat 64 8360) 64 = word v 7 ∧
    memLoad (entryStore v m) (word v 4 - 8632 + BitVec.ofNat 64 8368) 64 = 18446744073709551615 ∧
    memLoad (entryStore v m) (word v 4 - 8632 + BitVec.ofNat 64 8440) 64 = word v 7 ∧
    memLoad (entryStore v m) (word v 4 - 8632 + BitVec.ofNat 64 8344) 64 = 0x40c0d0 ∧
    memLoad (entryStore v m) (word v 4 - 8632 + BitVec.ofNat 64 8632) 64 =
      memLoad m (word v 4 - 8632 + BitVec.ofNat 64 8632) 64 := by
  simp only [entryStore]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | simp only [space_memStore]) only [frame.skip, frame.hit]

end Entry

theorem offAdd (B : BitVec 64) (a k : Nat) :
    B + BitVec.ofNat 64 a + BitVec.ofNat 64 k = B + BitVec.ofNat 64 (a + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem shlimStore_at (m : KernelData) (B : BitVec 64) :
    shlimStore m (B + BitVec.ofNat 64 8352) =
      memStore (memStore (memStore m (B + BitVec.ofNat 64 8544) (0 : BitVec 64)) (B + BitVec.ofNat 64 8552)
        (memLoad m (B + BitVec.ofNat 64 8440) 64 - memLoad m (B + BitVec.ofNat 64 8360) 64))
        (B + BitVec.ofNat 64 8536) (memLoad m (B + BitVec.ofNat 64 8368) 64) := by
  simp only [shlimStore]
  rw [show (B + BitVec.ofNat 64 8352 + 192 : BitVec 64) = B + BitVec.ofNat 64 8544 from offAdd B 8352 192,
    show (B + BitVec.ofNat 64 8352 + 200 : BitVec 64) = B + BitVec.ofNat 64 8552 from offAdd B 8352 200,
    show (B + BitVec.ofNat 64 8352 + 184 : BitVec 64) = B + BitVec.ofNat 64 8536 from offAdd B 8352 184,
    show (B + BitVec.ofNat 64 8352 + 88 : BitVec 64) = B + BitVec.ofNat 64 8440 from offAdd B 8352 88,
    show (B + BitVec.ofNat 64 8352 + 8 : BitVec 64) = B + BitVec.ofNat 64 8360 from offAdd B 8352 8,
    show (B + BitVec.ofNat 64 8352 + 16 : BitVec 64) = B + BitVec.ofNat 64 8368 from offAdd B 8352 16]

theorem arith1 (r : BitVec 64) : r - 8632 + BitVec.ofNat 64 8352 + 288 = r + 8 := by bv_omega

set_option maxRecDepth 16384 in
/-- strtox for `"0"` and a null end pointer: the pseudo-FILE, `__shlim(f, 0)`,
`__floatscan(f, 1, 1)`, and `+0.0` on the x87 stack at the return. -/
theorem withinFrame : SatisfiesWithin image "strtox" frameSpec (fun _ => 260) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, h⟩
  change Call at c
  have frame := h.frame
  have frameLow := frame.low
  have low := (frame.base_toNat (by decide)).1
  have hrsp : word c.args 4 = c.rsp := rfl
  have entry : Thread.enterFn image "strtox" c.args c.mem [] = some (block 0 Fn.strtox.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  -- prologue and the __shlim call
  obtain ⟨u0, s0, a4, a7, a6, a3, a5, a12, e13, e14, e15, f0⟩ := stage0 c.args c.mem frame
  rw [hrsp] at a4 a7
  have sp8 := entryStore_space c.args c.mem
  have kept8 := entryStore_kept frame
  rw [hrsp] at kept8
  obtain ⟨l3, l5, l12, l13, lpos, lend, lbuf, lret, lslot⟩ := entryStore_loads frame
  rw [hrsp] at l3 l5 l12 l13 lpos lend lbuf lret lslot
  have frame8 := frame.ofSpace sp8
  have file8 := frame8.sub 8352 232 (by decide) (by decide)
  have shPre : shlimSpec.pre ⟨u0, (entryStore c.args c.mem)⟩ u0 (entryStore c.args c.mem) := by
    refine ⟨⟨rfl, rfl⟩, ⟨?_, ?_⟩, ?_, ?_, a6⟩
    · change Readable _ (word u0 4) 8; rw [a4]; exact frame8.readAt 8344 8 (by decide) (by decide)
    · change (memLoad _ (word u0 4) 64).toNat < _; rw [a4, lret]; decide
    · change Region _ (word u0 7) 232; rw [a7]; exact file8
    · change Apart _ (word u0 4) 8 (word u0 7) 232; rw [a4, a7]
      exact frame8.apartAt 8344 8 8352 232 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨o1, ⟨⟨o1tag, o1rsp, o1keep⟩, o1fpu, o1store⟩, resume1⟩ := StepsLe.call shlim_within lookup s0 shPre
  have enter1 : Thread.enter image "strtox" 1 o1.values o1.store [] = some (block 1 Fn.strtox.b1 o1.values o1.store) := by
    simp [Thread.enter_of_func lookup, Fn.strtox.ir]
  have acc1 : Frame.accepts (some ⟨64, 0x40c0d0⟩) o1.tag = true := by
    have hret : Call.ret ⟨u0, entryStore c.args c.mem⟩ = 0x40c0d0 := by
      change memLoad (entryStore c.args c.mem) (word u0 4) 64 = _; rw [a4, lret]
    rw [o1tag, hret]; rfl
  have run1 := resume1 _ acc1 enter1
  change word o1.values 4 = word u0 4 + 8 at o1rsp
  rw [a4] at o1rsp
  have st1 : o1.store = (shlimStore (entryStore c.args c.mem) ((c.rsp - 8632) + BitVec.ofNat 64 8352)) := by rw [o1store]; change shlimStore _ (word u0 7) = _; rw [a7]
  rw [shlimStore_at] at st1
  -- the __floatscan call
  have o1sub : word o1.values 4 - 8 = (c.rsp - 8632 + BitVec.ofNat 64 8344) := by rw [o1rsp]; bv_omega
  have sp9 : Memory.space (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) = Memory.space c.mem := by simp only [space_memStore, sp8]
  have frame9 := frame.ofSpace sp9
  obtain ⟨u1, s1, b4, b7, b6, b2, e1_3, e1_5, e1_12, e1_13, e1_14, e1_15, f1⟩ := stage1 o1.values o1.store
    (by rw [o1sub, st1]; exact frame9.writeAt 8344 8 (by decide) (by decide))
  rw [o1sub, st1] at s1
  rw [o1sub] at b4
  have b7' : word u1 7 = (c.rsp - 8632 + BitVec.ofNat 64 8352) := by rw [b7, o1rsp]; bv_omega
  have sp10 : Memory.space (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64)) = Memory.space c.mem := by simp only [space_memStore, sp8]
  have frame10 := frame.ofSpace sp10
  -- separation of the string
  have srcLow := h.src.1
  have srcB : Apart c.mem (word c.args 7) 2 (c.rsp - 8632) 8632 := h.srcFrame.sub frameLow (by simp) (by simp)
  have kept10 : KeptBytes c.mem (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64)) [((c.rsp - 8632), 8632)] := by
    have w (o : Nat) (ho : o + 8 ≤ 8632) (q : KernelData) (hq : KeptBytes c.mem q [((c.rsp - 8632), 8632)]) (val : BitVec 64) :
        KeptBytes c.mem (memStore q (c.rsp - 8632 + BitVec.ofNat 64 o) val) [((c.rsp - 8632), 8632)] := by
      have addr := toNat_add_ofNat frameLow (show o < 8640 by omega)
      exact hq.extend (KeptBytes.store _ _ _) (List.mem_singleton_self _) (by omega) (by omega) (by omega)
    exact w 8344 (by decide) _ (w 8536 (by decide) _ (w 8552 (by decide) _ (w 8544 (by decide) _ kept8 _) _) _) _
  have srcRead10 : Readable (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64)) (word c.args 7) 2 := kept10.readable h.src
  have byteAt (k : Nat) (hk : k < 2) :
      memLoad (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64)) (word c.args 7 + BitVec.ofNat 64 k) 8 = memLoad c.mem (word c.args 7 + BitVec.ofNat 64 k) 8 := by
    have a := toNat_add_ofNat srcLow hk
    apply kept10.load (h.src.sub (by omega) (by omega)).1
    intro r hr; rw [List.mem_singleton] at hr; subst hr
    exact (srcB.symm.sub srcLow (by omega) (by omega)).symm
  have rpos10 : memLoad (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64 = word c.args 7 := by
    refine (frame.skip (a := 8360) (b := 8344) (w := 64) (r := 64) _ sp9 (by decide)).trans ?_
    refine (frame.skip (a := 8360) (b := 8536) (w := 64) (r := 64) _ (by simp only [space_memStore, sp8]) (by decide)).trans ?_
    refine (frame.skip (a := 8360) (b := 8552) (w := 64) (r := 64) _ (by simp only [space_memStore, sp8]) (by decide)).trans ?_
    refine (frame.skip (a := 8360) (b := 8544) (w := 64) (r := 64) _ sp8 (by decide)).trans ?_
    exact lpos
  have shend10 : memLoad (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) 64 = -1 := by
    refine (frame.skip (a := 8536) (b := 8344) (w := 64) (r := 64) _ sp9 (by decide)).trans ?_
    refine (frame.hit (a := 8536) _ (by simp only [space_memStore, sp8]) (by decide)).trans ?_
    exact lend
  have shlim10 : memLoad (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8544) 64 = 0 := by
    refine (frame.skip (a := 8544) (b := 8344) (w := 64) (r := 64) _ sp9 (by decide)).trans ?_
    refine (frame.skip (a := 8544) (b := 8536) (w := 64) (r := 64) _ (by simp only [space_memStore, sp8]) (by decide)).trans ?_
    refine (frame.skip (a := 8544) (b := 8552) (w := 64) (r := 64) _ (by simp only [space_memStore, sp8]) (by decide)).trans ?_
    exact frame.hit (a := 8544) _ sp8 (by decide)
  have ret10 : memLoad (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) 64 = 0x40c0e0 := frame.hit (a := 8344) _ sp9 (by decide)
  have fp1 : Fpu u1 c.args := f1.trans (o1fpu.trans f0)
  have prec1 : (word u1 6).setWidth 32 = 1 := by
    rw [b6]; have : word o1.values 12 = word u0 12 := o1keep.2.2.1; rw [this, a12, ← h.prec]; bv_omega
  have rp : memLoad (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64)) (word u1 7 + 8) 64 = word c.args 7 := by
    rw [b7', show ((c.rsp - 8632 + BitVec.ofNat 64 8352) + 8 : BitVec 64) = (c.rsp - 8632 + BitVec.ofNat 64 8360) from offAdd _ 8352 8]; exact rpos10
  have fsPre : Floatscan.spec.pre ⟨u1, (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64))⟩ u1 (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64)) := by
    have r1 : Call.rsp ⟨u1, (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64))⟩ - 8344 = (c.rsp - 8632) := by change word u1 4 - 8344 = _; rw [b4]; bv_omega
    refine ⟨⟨rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · refine ⟨?_, ?_⟩
      · change Readable _ (word u1 4) 8; rw [b4]; exact frame10.readAt 8344 8 (by decide) (by decide)
      · change (memLoad _ (word u1 4) 64).toNat < _; rw [b4, ret10]; decide
    · rw [r1]; have := frame10.sub 0 8352 (by decide) (by decide); rwa [BitVec.add_zero] at this
    · change Region _ (word u1 7) 232; rw [b7']; exact frame10.sub 8352 232 (by decide) (by decide)
    · rw [r1]; change Apart _ (word u1 7) 232 _ 8352; rw [b7']
      have := frame10.apartAt 8352 232 0 8352 (by decide) (by decide) (by decide) (by decide) (by decide)
      rwa [BitVec.add_zero] at this
    all_goals try dsimp only
    · rw [rp]; exact srcRead10
    · rw [rp]; have := byteAt 0 (by decide); rw [BitVec.add_zero] at this; rw [this]; exact h.zero
    · rw [rp]; exact (byteAt 1 (by decide)).trans h.nul
    · rw [rp, b7', show ((c.rsp - 8632 + BitVec.ofNat 64 8352) + 8 : BitVec 64) = (c.rsp - 8632 + BitVec.ofNat 64 8360) from offAdd _ 8352 8]
      exact Apart.of_space' sp10 (h.srcFrame.sub frameLow (by rw [toNat_add_ofNat frameLow (by decide)]; omega)
        (by rw [toNat_add_ofNat frameLow (by decide)]; omega))
    · rw [rp, r1]
      exact Apart.of_space' sp10 (h.srcFrame.sub frameLow (by simp) (by simp))
    · rw [b7', show ((c.rsp - 8632 + BitVec.ofNat 64 8352) + 184 : BitVec 64) = (c.rsp - 8632 + BitVec.ofNat 64 8536) from offAdd _ 8352 184]; exact shend10
    · rw [b7', show ((c.rsp - 8632 + BitVec.ofNat 64 8352) + 192 : BitVec 64) = (c.rsp - 8632 + BitVec.ofNat 64 8544) from offAdd _ 8352 192]; exact shlim10
    · exact prec1
    · exact kept10.readable h.bits
    · exact kept10.readable h.emin
    · rw [congrArg (Value.get 32) fp1.mx]; exact h.mx
    · rw [congrArg (Value.get 16) fp1.cw]; exact h.fcw
    · rw [congrArg (Value.get 16) fp1.sw]; exact h.es
    · rw [congrArg (Value.get 16) fp1.tw, congrArg (Value.get 16) fp1.sw]; exact h.empty
  obtain ⟨o2, ⟨⟨⟨o2tag, o2rsp, o2keep⟩, o2lz, okb, -⟩, tight⟩, resume2⟩ := StepsLe.call Floatscan.withinFrame lookup s1 fsPre
  have enter2 : Thread.enter image "strtox" 2 o2.values o2.store [] = some (block 2 Fn.strtox.b2 o2.values o2.store) := by
    simp [Thread.enter_of_func lookup, Fn.strtox.ir]
  have acc2 : Frame.accepts (some ⟨64, 0x40c0e0⟩) o2.tag = true := by
    have hret : Call.ret ⟨u1, (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64))⟩ = 0x40c0e0 := by
      change memLoad (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64)) (word u1 4) 64 = _; rw [b4, ret10]
    rw [o2tag, hret]; rfl
  have run2 := resume2 _ acc2 enter2
  rw [st1] at run1
  have o2lz' : LoadedZero u1 o2.values := o2lz
  -- endptr == NULL
  have rbp2 : word o2.values 5 = 0 := by
    rw [o2keep.2.1]; change word u1 5 = 0; unfold word; rw [e1_5]; change word o1.values 5 = 0
    rw [o1keep.2.1, a5]; exact h.endp
  obtain ⟨u2, s2, e2_3, e2_4, e2_5, e2_12, e2_13, e2_14, e2_15, f2⟩ := stage2 o2.values o2.store rbp2
  have w24 : word u2 4 = (c.rsp - 8632 + BitVec.ofNat 64 8352) := by
    unfold word; rw [e2_4]; change word o2.values 4 = _; rw [o2rsp]; change word u1 4 + 8 = _; rw [b4]; bv_omega
  -- loads after __floatscan
  have r1 : Call.rsp ⟨u1, (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8544) (0 : BitVec 64)) (c.rsp - 8632 + BitVec.ofNat 64 8552) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8440) 64 - memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8360) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8536) (memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 8368) 64)) (c.rsp - 8632 + BitVec.ofNat 64 8344) (0x40c0e0 : BitVec 64))⟩ - 8344 = (c.rsp - 8632) := by change word u1 4 - 8344 = _; rw [b4]; bv_omega
  rw [r1, b7', show ((c.rsp - 8632 + BitVec.ofNat 64 8352) + 8 : BitVec 64) = (c.rsp - 8632 + BitVec.ofNat 64 8360) from offAdd _ 8352 8] at okb
  have high (k : Nat) (hk : 8600 ≤ k ∧ k + 8 ≤ 8640) :
      memLoad o2.store (c.rsp - 8632 + BitVec.ofNat 64 k) 64 = memLoad (entryStore c.args c.mem) (c.rsp - 8632 + BitVec.ofNat 64 k) 64 := by
    refine (okb.load (frame10.readAt k 8 (by omega) (by decide)).1 (fun r hr => ?_)).trans ?_
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl
      · exact frame10.apartAt k 8 8360 8 (by omega) (by decide) (by decide) (by decide) (by omega)
      · have := frame10.apartAt k 8 0 8344 (by omega) (by decide) (by decide) (by decide) (by omega)
        rwa [BitVec.add_zero] at this
    · refine (frame.skip (a := k) (b := 8344) (w := 64) (r := 64) _ sp9 (by omega)).trans ?_
      refine (frame.skip (a := k) (b := 8536) (w := 64) (r := 64) _ (by simp only [space_memStore, sp8]) (by omega)).trans ?_
      refine (frame.skip (a := k) (b := 8552) (w := 64) (r := 64) _ (by simp only [space_memStore, sp8]) (by omega)).trans ?_
      exact frame.skip (a := k) (b := 8544) (w := 64) (r := 64) _ sp8 (by omega)
  have sp2 : Memory.space o2.store = Memory.space c.mem := okb.space.trans sp10
  have frameO := frame.ofSpace sp2
  have top : c.rsp - 8632 + BitVec.ofNat 64 8632 = c.rsp := by bv_omega
  have at24 (k : Nat) : word u2 4 + BitVec.ofNat 64 k = (c.rsp - 8632 + BitVec.ofNat 64 (8352 + k)) := by rw [w24, offAdd]
  obtain ⟨o3, s4, o3tag, o3store, o3rsp, o3_3, o3_5, o3_12, o3_13, o3_14, o3_15, f3⟩ := stage4 u2 o2.store
    (by intro k hk; rw [at24]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> exact frameO.readAt _ 8 (by decide) (by decide))
    (by rw [show (word u2 4 + 280 : BitVec 64) = (c.rsp - 8632 + BitVec.ofNat 64 8632) from at24 280, high 8632 (by decide), lslot, top]; exact h.ret.2)
  rw [show (word u2 4 + 280 : BitVec 64) = (c.rsp - 8632 + BitVec.ofNat 64 8632) from at24 280, high 8632 (by decide), lslot, top] at o3tag
  rw [show (word u2 4 + 248 : BitVec 64) = (c.rsp - 8632 + BitVec.ofNat 64 8600) from at24 248, high 8600 (by decide), l3] at o3_3
  rw [show (word u2 4 + 256 : BitVec 64) = (c.rsp - 8632 + BitVec.ofNat 64 8608) from at24 256, high 8608 (by decide), l5] at o3_5
  rw [show (word u2 4 + 264 : BitVec 64) = (c.rsp - 8632 + BitVec.ofNat 64 8616) from at24 264, high 8616 (by decide), l12] at o3_12
  rw [show (word u2 4 + 272 : BitVec 64) = (c.rsp - 8632 + BitVec.ofNat 64 8624) from at24 272, high 8624 (by decide), l13] at o3_13
  -- the run
  refine ⟨_, o3, entry, ?_, ?_⟩
  · have e := (run1.trans run2).exec (ExecWithin.step lookup (N := 2) (by decide) (by decide) s2
      (ExecWithin.doneAt lookup s4 (by decide : (Fn.strtox.counts 4).length ≤ 6)))
    refine e.mono ?_
    change _ ≤ 260
    dsimp only
    decide
  · refine ⟨?_, ?narrow⟩
    case narrow =>
      change KeptBytes c.mem o3.store (AtofFrame.ranges (c.rsp-8632) 8632)
      rw [o3store]
      dsimp only at tight
      rw [r1,b7',show ((c.rsp-8632+BitVec.ofNat 64 8352)+8 : BitVec 64) =
        c.rsp-8632+BitVec.ofNat 64 8360 from offAdd _ 8352 8] at tight
      apply AtofFrame.compose _ tight frame.low (by decide) (by decide) _
      · unfold entryStore
        repeat' refine AtofFrame.storeStack _ ?_ frame.low (by decide) (by decide) (by decide)
        exact KeptBytes.refl _ _
      · intro r hr; obtain rfl := List.mem_singleton.mp hr
        exact AtofFrame.coversStack (off:=8360) frame.low (by decide) (by decide) (by decide)
    change Post c o3
    have lz : LoadedZero c.args o3.values := o2lz'.congr (f3.trans f2) fp1
    refine ⟨⟨?_, ?_, ⟨o3_3, o3_5, o3_12, o3_13, ?_, ?_, ?_⟩⟩, lz, ?_⟩
    · rw [o3tag]; rfl
    · exact o3rsp.trans (by rw [w24]; exact arith1 c.rsp)
    · exact (congrArg (Value.get 64) o3_14).trans ((congrArg (Value.get 64) e2_14).trans
        (o2keep.2.2.2.2.1.trans ((congrArg (Value.get 64) e1_14).trans
        (o1keep.2.2.2.2.1.trans (congrArg (Value.get 64) e14)))))
    · exact (congrArg (Value.get 64) o3_15).trans ((congrArg (Value.get 64) e2_15).trans
        (o2keep.2.2.2.2.2.1.trans ((congrArg (Value.get 64) e1_15).trans
        (o1keep.2.2.2.2.2.1.trans (congrArg (Value.get 64) e15)))))
    · exact savedControls_of_eq (congrArg (Value.get 64) lz.fs) (congrArg mxcsrControlBits lz.mx)
    · rw [o3store]
      exact kept10.absorb okb (fun w hw => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
        have a1 := toNat_add_ofNat frameLow (show 8360 < 8640 by omega)
        rcases hw with rfl | rfl
        · refine ⟨_, List.mem_singleton_self _, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
        · refine ⟨_, List.mem_singleton_self _, ?_, ?_, ?_⟩ <;> dsimp only <;> omega)

theorem within : SatisfiesWithin image "strtox" spec (fun _ => 260) :=
  AtofFrame.forget withinFrame

end ProvableZdr.Llama2c.Musl.Fmt.Strtox
