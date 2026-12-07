import ProvableZdr.Llama2c.Musl.Fmt.DecfloatSteps
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AtofFrame

namespace ProvableZdr.Llama2c.Musl.Fmt.Decfloat
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem entryStore_space (v : Regs) (m : KernelData) : Memory.space (entryStore v m) = Memory.space m := by
  simp only [entryStore, space_memStore]

section Entry
variable {v : Regs} {m : KernelData} (frame : Region m (word v 4 - 8344) 8352)
include frame

theorem entryStore_kept : KeptBytes m (entryStore v m) [(word v 4 - 8344, 8344)] := by
  have low := frame.low
  have w (o : Nat) (x : Nat) (h : o + x ≤ 8344) (k : KernelData) (hk : KeptBytes m k [(word v 4 - 8344, 8344)])
      {n} (val : BitVec n) (hn : n / 8 = x) :
      KeptBytes m (memStore k (word v 4 - 8344 + BitVec.ofNat 64 o) val) [(word v 4 - 8344, 8344)] := by
    have addr := toNat_add_ofNat low (show o < 8352 by omega)
    exact hk.extend (KeptBytes.store _ _ _) (List.mem_singleton_self _) (by omega) (by omega) (by omega)
  simp only [entryStore]
  refine w 48 4 (by decide) _ (w 84 4 (by decide) _ (w 32 4 (by decide) _ (w 88 4 (by decide) _
    (w 8296 8 (by decide) _ (w 8304 8 (by decide) _ (w 8312 8 (by decide) _ (w 8320 8 (by decide) _
    (w 8328 8 (by decide) _ (w 8336 8 (by decide) _ (KeptBytes.refl _ _) _ rfl) _ rfl) _ rfl) _ rfl) _ rfl)
    _ rfl) _ rfl) _ rfl) _ rfl) _ rfl

theorem entryStore_sign : memLoad (entryStore v m) (word v 4 - 8344 + BitVec.ofNat 64 84) 32 = (word v 8).setWidth 32 := by
  simp only [entryStore]
  simp (disch := first | decide | simp only [space_memStore]) only [frame.skip, frame.hit]

theorem entryStore_push :
    memLoad (entryStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8296) 64 = word v 3 ∧
    memLoad (entryStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8304) 64 = word v 5 ∧
    memLoad (entryStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8312) 64 = word v 12 ∧
    memLoad (entryStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8320) 64 = word v 13 ∧
    memLoad (entryStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8328) 64 = word v 14 ∧
    memLoad (entryStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8336) 64 = word v 15 ∧
    memLoad (entryStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8344) 64 =
      memLoad m (word v 4 - 8344 + BitVec.ofNat 64 8344) 64 := by
  simp only [entryStore]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | simp only [space_memStore]) only [frame.skip, frame.hit]

end Entry

/-! ### The contract -/

/-- decfloat's entry for `"0"` after `__floatscan` consumed the zero and
pushed back the terminator: the next byte is NUL, `shend = -1` and `shlim = 0`
as `strtox` set them, and the positive sign. The frame is decfloat's own
0x2098 bytes and the return slot. -/
structure Input (c : Call) : Prop where
  ret : c.Returnable
  frame : Region c.mem (c.rsp - 8344) 8352
  file : Region c.mem (word c.args 7) 232
  sep : Apart c.mem (word c.args 7) 232 (c.rsp - 8344) 8352
  posRead : Readable c.mem (memLoad c.mem (word c.args 7 + 8) 64) 1
  nul : memLoad c.mem (memLoad c.mem (word c.args 7 + 8) 64) 8 = 0
  posFile : Apart c.mem (memLoad c.mem (word c.args 7 + 8) 64) 1 (word c.args 7 + 8) 8
  posFrame : Apart c.mem (memLoad c.mem (word c.args 7 + 8) 64) 1 (c.rsp - 8344) 8352
  shend : memLoad c.mem (word c.args 7 + 184) 64 = -1
  shlim : memLoad c.mem (word c.args 7 + 192) 64 = 0
  digit : (word c.args 6).setWidth 32 = 48
  sign : (word c.args 8).setWidth 32 = 1
  mx : MxDefault (c.args[39].get 32)
  fcw : FcwMasked (c.args[51].get 16)
  es : fswES (c.args[48].get 16) = 0
  empty : ftwTag (c.args[50].get 16) (fswTop (c.args[48].get 16) + 7) = 3

/-- Positive zero on the x87 stack, `rpos` back at the terminator, and writes
only to `rpos` and decfloat's frame. -/
def Post (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ LoadedZero c.args o.values ∧
  KeptBytes c.mem o.store [(word c.args 7 + 8, 8), (c.rsp - 8344, 8344)] ∧
  memLoad o.store (word c.args 7 + 8) 64 = memLoad c.mem (word c.args 7 + 8) 64

def spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Input c
  post := Post

theorem LoadedZero.congr {v0 v u u' : Regs} (h : LoadedZero v u) (hu : Fpu u' u) (hv : Fpu v v0) :
    LoadedZero v0 u' := by
  have fpr (a b : Regs) (e : Fpu a b) (r : BitVec 3) : fprArg a r = fprArg b r := by
    have cases : ∀ r : BitVec 3, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by decide
    rcases cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact congrArg (Value.get 80) e.f0
    · exact congrArg (Value.get 80) e.f1
    · exact congrArg (Value.get 80) e.f2
    · exact congrArg (Value.get 80) e.f3
    · exact congrArg (Value.get 80) e.f4
    · exact congrArg (Value.get 80) e.f5
    · exact congrArg (Value.get 80) e.f6
    · exact congrArg (Value.get 80) e.f7
  have sw : v[48].get 16 = v0[48].get 16 := congrArg (Value.get 16) hv.sw
  refine ⟨fun r => ?_, ?_, ?_, hu.cw.trans (h.fcw.trans hv.cw), ?_, hu.fs.trans (h.fs.trans hv.fs)⟩
  · rw [fpr _ _ hu, h.fpr, sw, fpr _ _ hv]
  · rw [congrArg (Value.get 16) hu.sw, h.fsw, sw]
  · rw [congrArg (Value.get 16) hu.tw, h.ftw, sw, congrArg (Value.get 16) hv.tw]
  · rw [congrArg (Value.get 32) hu.mx, h.mx, congrArg (Value.get 32) hv.mx]

theorem neg_one_ne {m : KernelData} {p : BitVec 64} (h : Readable m p 1) : p ≠ -1 := by
  intro e
  have := h.1
  rw [e] at this
  have ul : Memory.userLimit = 2 ^ 47 := rfl
  rw [ul] at this
  simp at this

def frameSpec : FnSpec KernelData := AtofFrame.withFrame spec fun c o =>
  KeptBytes c.mem o.store (AtofFrame.ranges (c.rsp-8344) 8344 [(word c.args 7+8,8)])

set_option maxRecDepth 16384 in
/-- decfloat for the release input `"0"`: entry to `ret` with `+0.0` on the
x87 stack. -/
theorem withinFrame : SatisfiesWithin image "decfloat" frameSpec (fun _ => 120) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, h⟩
  change Call at c
  have frame := h.frame
  have file := h.file
  have low := (frame.base_toNat (by decide)).1
  have entry : Thread.enterFn image "decfloat" c.args c.mem [] = some (block 0 Fn.decfloat.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  -- names
  have hrsp : word c.args 4 = c.rsp := rfl
  -- prologue
  obtain ⟨u0, s0, k0, a0, z0⟩ := stage0 c.args c.mem frame
  have kept1 := entryStore_kept frame
  have sp1 := entryStore_space c.args c.mem
  rw [hrsp] at k0 kept1
  -- digit '0'
  have d0 : (word u0 0).setWidth 32 = 48 := by rw [a0, ← h.digit]; bv_omega
  obtain ⟨u1, s1, e1_0, e1_4, e1_12, e1_13, f1⟩ := stage3_digit u0 _ d0
  have k1 : Carry (c.rsp - 8344) (word c.args 7) c.args u1 := k0.next e1_4 e1_12 f1
  -- frame/FILE separation
  have fileB (off len : Nat) (h1 : off + len ≤ 232) (h2 : 0 < len) :
      Apart c.mem (word c.args 7 + BitVec.ofNat 64 off) len (c.rsp - 8344) 8344 := by
    have := Region.apartBoth file frame h.sep off len 0 8344 h1 (by decide) h2 (by decide)
    rwa [BitVec.add_zero] at this
  have fileF (off len b lb : Nat) (h1 : off + len ≤ 232) (h2 : 0 < len) (h3 : b + lb ≤ 8352) (h4 : 0 < lb) :
      Apart c.mem (word c.args 7 + BitVec.ofNat 64 off) len (c.rsp - 8344 + BitVec.ofNat 64 b) lb :=
    Region.apartBoth file frame h.sep off len b lb h1 h3 h2 h4
  have fileLow := file.low
  have frameLow := frame.low
  -- FILE loads through the prologue
  have keptLoad (off w : Nat) (h1 : off + w / 8 ≤ 232) (h2 : 0 < w / 8) :
      memLoad (entryStore c.args c.mem) (word c.args 7 + BitVec.ofNat 64 off) w =
        memLoad c.mem (word c.args 7 + BitVec.ofNat 64 off) w := by
    apply kept1.load (file.readAt off (w / 8) h1 h2).1
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact fileB off (w / 8) h1 h2
  have e1f : word u1 12 = word c.args 7 := (k1.file)
  have e1b : word u1 4 = c.rsp - 8344 := k1.rsp
  -- stage 4: shgetc reads rpos
  have rposA : memLoad (entryStore c.args c.mem) (word c.args 7 + 8) 64 = (memLoad c.mem (word c.args 7 + 8) 64) := keptLoad 8 64 (by decide) (by decide)
  have shendA : memLoad (entryStore c.args c.mem) (word c.args 7 + 184) 64 = -1 := (keptLoad 184 64 (by decide) (by decide)).trans h.shend
  have file1 := file.ofSpace sp1
  have frame1 := frame.ofSpace sp1
  obtain ⟨u2, s4, e2_0, e2_4, e2_12, e2_13, f2⟩ := stage4 u1 (entryStore c.args c.mem)
    (by rw [e1f]; exact file1.readAt 8 8 (by decide) (by decide))
    (by rw [e1f]; exact file1.readAt 184 8 (by decide) (by decide))
    (by rw [e1f, rposA, shendA]; exact neg_one_ne h.posRead)
  have k2 := k1.next e2_4 e2_12 f2
  rw [e1f, rposA] at e2_0
  -- stage 5: *rpos++
  have posRead1 : Readable (entryStore c.args c.mem) (memLoad c.mem (word c.args 7 + 8) 64) 1 := kept1.readable h.posRead
  obtain ⟨u3, s5, e3_0, e3_4, e3_12, e3_13, f3⟩ := stage5 u2 (entryStore c.args c.mem)
    (by rw [k2.file]; exact file1.writeAt 8 8 (by decide) (by decide))
    (by rw [e2_0]; exact posRead1)
  rw [k2.file, e2_0] at s5 e3_0
  have sp2 : Memory.space (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) = Memory.space c.mem := by rw [space_memStore, sp1]
  have nul2 : memLoad (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (memLoad c.mem (word c.args 7 + 8) 64) 8 = 0 := by
    rw [load_store_apart' _ posRead1 (Apart.of_space' sp1 h.posFile)]
    rw [kept1.load h.posRead.1 (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact h.posFrame.sub frameLow (by simp) (by simp))]
    exact h.nul
  rw [nul2] at e3_0
  have k3 := k2.next e3_4 e3_12 f3
  -- stage 2, then the terminator
  obtain ⟨u4, s2, e4_0, e4_4, e4_12, e4_13, f4⟩ := stage2 u3 (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1))
  have k4 := k3.next e4_4 e4_12 f4
  have rax4 : (word u4 0).setWidth 32 = 0 := by
    unfold word; rw [e4_0]; change (word u3 0).setWidth 32 = 0; rw [e3_0]; rfl
  obtain ⟨u5, s3b, e5_0, e5_4, e5_12, e5_13, f5⟩ := stage3_end u4 (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) rax4
  have k5 := k4.next e5_4 e5_12 f5
  have rax5 : (word u5 0).setWidth 32 = 0 := by unfold word; rw [e5_0]; exact rax4
  obtain ⟨u6, s6, e6_0, e6_4, e6_12, e6_13, f6⟩ := stage6 u5 (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) rax5
  have k6 := k5.next e6_4 e6_12 f6
  have rax6 : (word u6 0).setWidth 32 = 0 := by unfold word; rw [e6_0]; exact rax5
  -- stage 7: x[0] = 0
  have frame2 := frame.ofSpace sp2
  have file2 := file.ofSpace sp2
  obtain ⟨u7, s7, e7_0, e7_4, e7_12, e7_13, f7⟩ := stage7 u6 (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1))
    (by rw [k6.rsp]; exact frame2.writeAt 96 4 (by decide) (by decide))
  rw [k6.rsp] at s7
  have sp3 : Memory.space (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) = Memory.space c.mem := by rw [space_memStore, sp2]
  have k7 := k6.next e7_4 e7_12 f7
  have rax7 : (word u7 0).setWidth 32 = 0 := by unfold word; rw [e7_0]; exact rax6
  obtain ⟨u8, s29, e8_0, e8_4, e8_12, e8_13, f8⟩ := stage29 u7 (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) rax7
  have k8 := k7.next e8_4 e8_12 f8
  have rax8 : (word u8 0).setWidth 32 = 0 := by unfold word; rw [e8_0]; exact rax7
  obtain ⟨u9, s30, e9_0, e9_4, e9_12, e9_13, f9⟩ := stage30 u8 (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) rax8
  have k9 := k8.next e9_4 e9_12 f9
  have rax9 : (word u9 0).setWidth 32 = 0 := by unfold word; rw [e9_0]; exact rax8
  have r13_9 : (word u9 13).setWidth 32 = 1 := by
    unfold word; rw [e9_13, e8_13, e7_13, e6_13, e5_13]; change (word u4 13).setWidth 32 = 1
    rw [show word u4 13 = 1 from e4_13]; rfl
  obtain ⟨u10, s35, e10_0, e10_4, e10_12, f10⟩ := stage35 u9 (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) r13_9
  have k10 := k9.next e10_4 e10_12 f10
  have rax10 : (word u10 0).setWidth 32 = 0 := by unfold word; rw [e10_0]; exact rax9
  obtain ⟨u11, s36, e11_0, e11_4, e11_12, f11⟩ := stage36 u10 (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) rax10
  have k11 := k10.next e11_4 e11_12 f11
  have rax11 : (word u11 0).setWidth 32 = 0 := by unfold word; rw [e11_0]; exact rax10
  obtain ⟨u12, s37, e12_4, e12_12, f12⟩ := stage37 u11 (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) rax11
  have k12 := k11.next e12_4 e12_12 f12
  -- stage 38: shlim
  have file3 := file.ofSpace sp3
  have frame3 := frame.ofSpace sp3
  have shlim3 : memLoad (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 192) 64 = 0 := by
    erw [file.skipOut (a := 192) _ sp2 (by decide) (by decide)
      (by have := fileF 192 8 96 4 (by decide) (by decide) (by decide) (by decide); exact this)]
    erw [file.skip (a := 192) (b := 8) _ sp1 (by decide)]
    exact (keptLoad 192 64 (by decide) (by decide)).trans h.shlim
  obtain ⟨u13, s38, e13_4, e13_12, f13⟩ := stage38 u12 (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32))
    (by rw [k12.file]; exact file3.readAt 192 8 (by decide) (by decide)) (by rw [k12.file]; exact shlim3)
  have k13 := k12.next e13_4 e13_12 f13
  -- stage 39: rpos--
  obtain ⟨u14, s39, e14_4, e14_12, f14⟩ := stage39 u13 (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32))
    (by rw [k13.file]; exact file3.writeAt 8 8 (by decide) (by decide))
  rw [k13.file] at s39
  have rpos3 : memLoad (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 8) 64 = (memLoad c.mem (word c.args 7 + 8) 64) + 1 := by
    erw [file.skipOut (a := 8) _ sp2 (by decide) (by decide)
      (by have := fileF 8 8 96 4 (by decide) (by decide) (by decide) (by decide); exact this)]
    exact file.hit (a := 8) _ sp1 (by decide)
  rw [rpos3, BitVec.add_sub_cancel] at s39
  have sp4 : Memory.space (memStore (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 8) (memLoad c.mem (word c.args 7 + 8) 64)) = Memory.space c.mem := by rw [space_memStore, sp3]
  have k14 := k13.next e14_4 e14_12 f14
  -- stage 40: x[0] == 0
  have frame4 := frame.ofSpace sp4
  have x4 : memLoad (memStore (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 8) (memLoad c.mem (word c.args 7 + 8) 64)) (c.rsp - 8344 + 96) 32 = 0 := by
    erw [frame.skipOut (a := 96) _ sp3 (by decide) (by decide)
      (by have := fileF 8 8 96 4 (by decide) (by decide) (by decide) (by decide); exact this.symm)]
    exact frame.hit (a := 96) _ sp2 (by decide)
  obtain ⟨u15, s40, e15_4, e15_12, f15⟩ := stage40 u14 (memStore (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 8) (memLoad c.mem (word c.args 7 + 8) 64))
    (by rw [k14.rsp]; exact frame4.readAt 96 4 (by decide) (by decide)) (by rw [k14.rsp]; exact x4)
  have k15 := k14.next e15_4 e15_12 f15
  -- stage 74: (double)sign * 0.0 and fldl
  have sign4 : memLoad (memStore (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 8) (memLoad c.mem (word c.args 7 + 8) 64)) (c.rsp - 8344 + 84) 32 = 1 := by
    erw [frame.skipOut (a := 84) _ sp3 (by decide) (by decide)
      (by have := fileF 8 8 84 4 (by decide) (by decide) (by decide) (by decide); exact this.symm)]
    erw [frame.skip (a := 84) (b := 96) _ sp2 (by decide)]
    erw [frame.skipOut (a := 84) _ sp1 (by decide) (by decide)
      (by have := fileF 8 8 84 4 (by decide) (by decide) (by decide) (by decide); exact this.symm)]
    exact (entryStore_sign frame).trans h.sign
  have fp := k15.fpu
  obtain ⟨u16, s74, e16_4, e16_12, z16⟩ := stage74 u15 (memStore (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 8) (memLoad c.mem (word c.args 7 + 8) 64))
    (by rw [congrArg (Value.get 32) fp.mx]; exact h.mx)
    (by rw [k15.rsp]; exact frame4.readAt 84 4 (by decide) (by decide)) (by rw [k15.rsp]; exact sign4)
    (by rw [k15.rsp]; have := frame4.writeAt 0 8 (by decide) (by decide); rwa [BitVec.add_zero] at this)
    (by rw [k15.rsp]; have := frame4.readAt 0 8 (by decide) (by decide); rwa [BitVec.add_zero] at this)
    (by rw [congrArg (Value.get 16) fp.cw]; exact h.fcw) (by rw [congrArg (Value.get 16) fp.sw]; exact h.es)
    (by rw [congrArg (Value.get 16) fp.tw, congrArg (Value.get 16) fp.sw]; exact h.empty)
  rw [k15.rsp] at s74
  have sp5 : Memory.space (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 8) (memLoad c.mem (word c.args 7 + 8) 64)) (c.rsp - 8344) (0 : BitVec 64)) = Memory.space c.mem := by rw [space_memStore, sp4]
  have r16 : word u16 4 = c.rsp - 8344 := by unfold word; rw [e16_4]; exact k15.rsp
  -- stage 75: epilogue
  have frame5 := frame.ofSpace sp5
  have pop5 (o : Nat) (ho : 8296 ≤ o ∧ o ≤ 8344) :
      memLoad (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 8) (memLoad c.mem (word c.args 7 + 8) 64)) (c.rsp - 8344) (0 : BitVec 64)) (c.rsp - 8344 + BitVec.ofNat 64 o) 64 = memLoad (entryStore c.args c.mem) (c.rsp - 8344 + BitVec.ofNat 64 o) 64 := by
    refine (frame.skip0 (a := o) (w := 64) (r := 64) _ sp4 (by omega)).trans ?_
    refine (frame.skipOut (a := o) (r := 64) (w := 64) _ sp3 (by omega) (by decide)
      (by have := fileF 8 8 o 8 (by decide) (by decide) (by omega) (by decide); exact this.symm)).trans ?_
    refine (frame.skip (a := o) (b := 96) (w := 32) (r := 64) _ sp2 (by omega)).trans ?_
    exact frame.skipOut (a := o) (r := 64) (w := 64) _ sp1 (by omega) (by decide)
      (by have := fileF 8 8 o 8 (by decide) (by decide) (by omega) (by decide); exact this.symm)
  obtain ⟨p3, p5, p12, p13, p14, p15, pret⟩ := entryStore_push frame
  rw [hrsp] at p3 p5 p12 p13 p14 p15 pret
  have retEq : c.rsp - 8344 + BitVec.ofNat 64 8344 = c.rsp := by bv_omega
  have ret5 : memLoad (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 8) (memLoad c.mem (word c.args 7 + 8) 64)) (c.rsp - 8344) (0 : BitVec 64)) (c.rsp - 8344 + BitVec.ofNat 64 8344) 64 = c.ret := by
    rw [pop5 8344 (by decide), pret, retEq]; rfl
  obtain ⟨o, s75, otag, ostore, o4, o3, o5, o12, o13, o14, o15, fo⟩ := stage75 u16 (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 8) (memLoad c.mem (word c.args 7 + 8) 64)) (c.rsp - 8344) (0 : BitVec 64))
    (by intro k hk; rw [r16]; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact frame5.readAt _ 8 (by decide) (by decide))
    (by rw [r16]; change (memLoad (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 8) (memLoad c.mem (word c.args 7 + 8) 64)) (c.rsp - 8344) (0 : BitVec 64)) (c.rsp - 8344 + BitVec.ofNat 64 8344) 64).toNat < _; rw [ret5]; exact h.ret.2)
  rw [r16] at otag o4 o3 o5 o12 o13 o14 o15
  rw [show (c.rsp - 8344 + 8296 : BitVec 64) = c.rsp - 8344 + BitVec.ofNat 64 8296 from rfl] at o3
  rw [show (c.rsp - 8344 + 8304 : BitVec 64) = c.rsp - 8344 + BitVec.ofNat 64 8304 from rfl] at o5
  rw [show (c.rsp - 8344 + 8312 : BitVec 64) = c.rsp - 8344 + BitVec.ofNat 64 8312 from rfl] at o12
  rw [show (c.rsp - 8344 + 8320 : BitVec 64) = c.rsp - 8344 + BitVec.ofNat 64 8320 from rfl] at o13
  rw [show (c.rsp - 8344 + 8328 : BitVec 64) = c.rsp - 8344 + BitVec.ofNat 64 8328 from rfl] at o14
  rw [show (c.rsp - 8344 + 8336 : BitVec 64) = c.rsp - 8344 + BitVec.ofNat 64 8336 from rfl] at o15
  rw [show (c.rsp - 8344 + 8344 : BitVec 64) = c.rsp - 8344 + BitVec.ofNat 64 8344 from rfl] at otag
  -- the run
  refine ⟨_, o, entry, ?_, ?_⟩
  · refine (ExecWithin.step lookup (N := 16) (by decide) (by decide) s0
      (ExecWithin.step lookup (N := 2) (by decide) (by decide) s1
      (ExecWithin.step lookup (N := 3) (by decide) (by decide) s4
      (ExecWithin.step lookup (N := 4) (by decide) (by decide) s5
      (ExecWithin.step lookup (N := 2) (by decide) (by decide) s2
      (ExecWithin.step lookup (N := 2) (by decide) (by decide) s3b
      (ExecWithin.step lookup (N := 4) (by decide) (by decide) s6
      (ExecWithin.step lookup (N := 6) (by decide) (by decide) s7
      (ExecWithin.step lookup (N := 3) (by decide) (by decide) s29
      (ExecWithin.step lookup (N := 2) (by decide) (by decide) s30
      (ExecWithin.step lookup (N := 4) (by decide) (by decide) s35
      (ExecWithin.step lookup (N := 4) (by decide) (by decide) s36
      (ExecWithin.step lookup (N := 2) (by decide) (by decide) s37
      (ExecWithin.step lookup (N := 2) (by decide) (by decide) s38
      (ExecWithin.step lookup (N := 2) (by decide) (by decide) s39
      (ExecWithin.step lookup (N := 3) (by decide) (by decide) s40
      (ExecWithin.step lookup (N := 7) (by decide) (by decide) s74
      (ExecWithin.doneAt lookup s75 (by decide : (Fn.decfloat.counts 75).length ≤ 9))))))))))))))))))).mono ?_
    change _ ≤ 120
    decide
  · refine ⟨?_, ?narrow⟩
    case narrow =>
      change KeptBytes c.mem o.store (AtofFrame.ranges (c.rsp-8344) 8344 [(word c.args 7+8,8)])
      rw [ostore]
      have filePos := toNat_add_ofNat file.low (show 8<232 by decide)
      have fileCover : AtofFrame.Covers (AtofFrame.ranges (c.rsp-8344) 8344 [(word c.args 7+8,8)])
          (word c.args 7+8,8) := AtofFrame.coversExtra (List.mem_singleton_self _)
            (by change (word c.args 7+BitVec.ofNat 64 8).toNat+8≤_; have := file.low; omega)
      refine AtofFrame.store _ ?_ ?cover
      case cover =>
        have atZero := AtofFrame.coversStack (extra:=[(word c.args 7+8,8)]) (off:=0) (n:=8)
          frame.low (by decide) (by decide) (by decide)
        rw [BitVec.add_zero] at atZero
        exact atZero
      refine AtofFrame.store _ ?_ fileCover
      refine AtofFrame.storeStack (off:=96) _ ?_ frame.low (by decide) (by decide) (by decide)
      refine AtofFrame.store _ ?_ fileCover
      unfold entryStore
      repeat' refine AtofFrame.storeStack _ ?_ frame.low (by decide) (by decide) (by decide)
      exact KeptBytes.refl _ _
    change Post c o
    unfold Post
    rw [ostore]
    have popAt (o' : Nat) (ho : 8296 ≤ o' ∧ o' ≤ 8344) (x : BitVec 64)
        (hx : memLoad (entryStore c.args c.mem) (c.rsp - 8344 + BitVec.ofNat 64 o') 64 = x) :
        memLoad (memStore (memStore (memStore (memStore (entryStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + 96) (0 : BitVec 32)) (word c.args 7 + 8) (memLoad c.mem (word c.args 7 + 8) 64)) (c.rsp - 8344) (0 : BitVec 64)) (c.rsp - 8344 + BitVec.ofNat 64 o') 64 = x := (pop5 o' ho).trans hx
    have q3 := popAt 8296 (by decide) _ p3
    have q5 := popAt 8304 (by decide) _ p5
    have q12 := popAt 8312 (by decide) _ p12
    have q13 := popAt 8320 (by decide) _ p13
    have q14 := popAt 8328 (by decide) _ p14
    have q15 := popAt 8336 (by decide) _ p15
    have mxEq := (congrArg (Value.get 32) fo.mx).trans (z16.mx.trans (congrArg (Value.get 32) fp.mx))
    have fsEq := fo.fs.trans (z16.fs.trans fp.fs)
    have c3 : word o.values 3 = word c.args 3 := o3.trans q3
    have c5 : word o.values 5 = word c.args 5 := o5.trans q5
    have c12 : word o.values 12 = word c.args 12 := o12.trans q12
    have c13 : word o.values 13 = word c.args 13 := o13.trans q13
    have c14 : word o.values 14 = word c.args 14 := o14.trans q14
    have c15 : word o.values 15 = word c.args 15 := o15.trans q15
    have lz : LoadedZero c.args o.values := z16.congr fo fp
    refine ⟨⟨?_, ?_, ⟨c3, c5, c12, c13, c14, c15, ?_⟩⟩, lz, ?_, ?_⟩
    · rw [otag]; exact congrArg (fun x => some (⟨64, x⟩ : Value)) ret5
    · rw [o4]; change c.rsp - 8344 + 8352 = c.rsp + 8; bv_omega
    · exact savedControls_of_eq (congrArg (Value.get 64) fsEq) (by rw [mxEq])
    · -- footprint
      have frameIn (k : KernelData) (hk : KeptBytes c.mem k [(word c.args 7 + 8, 8), (c.rsp - 8344, 8344)])
          (o' : Nat) {n : Nat} (val : BitVec n) (hn : o' + n / 8 ≤ 8344) :
          KeptBytes c.mem (memStore k (c.rsp - 8344 + BitVec.ofNat 64 o') val)
            [(word c.args 7 + 8, 8), (c.rsp - 8344, 8344)] := by
        have addr := toNat_add_ofNat frameLow (show o' < 8352 by omega)
        exact hk.extend (a := c.rsp - 8344) (n := 8344) (KeptBytes.store _ _ _) (by simp) (by omega)
          (by omega) (by omega)
      have fileIn (k : KernelData) (hk : KeptBytes c.mem k [(word c.args 7 + 8, 8), (c.rsp - 8344, 8344)])
          (val : BitVec 64) :
          KeptBytes c.mem (memStore k (word c.args 7 + 8) val) [(word c.args 7 + 8, 8), (c.rsp - 8344, 8344)] := by
        have addr := toNat_add_ofNat fileLow (show 8 < 232 by omega)
        have e8 : word c.args 7 + 8 = word c.args 7 + BitVec.ofNat 64 8 := rfl
        exact hk.extend (a := word c.args 7 + 8) (n := 8) (KeptBytes.store _ _ _) (by simp) (Nat.le_refl _)
          (by simp) (by rw [e8, addr]; omega)
      have k1' : KeptBytes c.mem (entryStore c.args c.mem) [(word c.args 7 + 8, 8), (c.rsp - 8344, 8344)] :=
        ⟨kept1.1, fun a ha hap => kept1.2 a ha (fun w hw => by
            rw [List.mem_singleton] at hw; subst hw; exact hap _ (by simp)), kept1.3,
          fun p o ho hno => kept1.4 p o ho (fun w hw => by
            rw [List.mem_singleton] at hw; subst hw; exact hno _ (by simp))⟩
      have k2' := fileIn _ k1' ((memLoad c.mem (word c.args 7 + 8) 64) + 1)
      have k3' := frameIn _ k2' 96 (0 : BitVec 32) (by decide)
      have k4' := fileIn _ k3' (memLoad c.mem (word c.args 7 + 8) 64)
      have k5' := frameIn _ k4' 0 (0 : BitVec 64) (by decide)
      rw [BitVec.add_zero] at k5'
      exact k5'
    · -- rpos restored
      refine (file.skipOut (a := 8) (r := 64) (w := 64) _ sp4 (by decide) (by decide)
        (by have := fileF 8 8 0 8 (by decide) (by decide) (by decide) (by decide)
            rwa [BitVec.add_zero] at this)).trans ?_
      exact file.hit (a := 8) _ sp3 (by decide)

theorem within : SatisfiesWithin image "decfloat" spec (fun _ => 120) :=
  AtofFrame.forget withinFrame

end ProvableZdr.Llama2c.Musl.Fmt.Decfloat
