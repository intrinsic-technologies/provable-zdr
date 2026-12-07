import ProvableZdr.Llama2c.Musl.Fmt.FloatscanSteps

namespace ProvableZdr.Llama2c.Musl.Fmt.Floatscan
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open ProvableZdr.Llama2c.Musl.Fmt.Decfloat (Fpu LoadedZero LoadedZero.congr neg_one_ne)

theorem pushStore_space (v : Regs) (m : KernelData) : Memory.space (pushStore v m) = Memory.space m := by
  simp only [pushStore, space_memStore]

section Push
variable {v : Regs} {m : KernelData} (frame : Region m (word v 4 - 8344) 8352)
include frame

theorem pushStore_kept : KeptBytes m (pushStore v m) [(word v 4 - 8344, 8344)] := by
  have low := frame.low
  have w (o : Nat) (ho : o + 8 ≤ 8344) (q : KernelData) (hq : KeptBytes m q [(word v 4 - 8344, 8344)])
      (val : BitVec 64) :
      KeptBytes m (memStore q (word v 4 - 8344 + BitVec.ofNat 64 o) val) [(word v 4 - 8344, 8344)] := by
    have addr := toNat_add_ofNat low (show o < 8352 by omega)
    exact hq.extend (KeptBytes.store _ _ _) (List.mem_singleton_self _) (by omega) (by omega) (by omega)
  simp only [pushStore]
  exact w 8296 (by decide) _ (w 8304 (by decide) _ (w 8312 (by decide) _ (w 8320 (by decide) _
    (w 8328 (by decide) _ (w 8336 (by decide) _ (KeptBytes.refl _ _) _) _) _) _) _) _

theorem pushStore_pop :
    memLoad (pushStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8296) 64 = word v 3 ∧
    memLoad (pushStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8304) 64 = word v 5 ∧
    memLoad (pushStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8312) 64 = word v 12 ∧
    memLoad (pushStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8320) 64 = word v 13 ∧
    memLoad (pushStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8328) 64 = word v 14 ∧
    memLoad (pushStore v m) (word v 4 - 8344 + BitVec.ofNat 64 8336) 64 = word v 15 := by
  simp only [pushStore]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | simp only [space_memStore]) only [frame.skip, frame.hit]

end Push

/-- `__floatscan(f, 1, 1)` on `strtox`'s pseudo-FILE for `"0"`: `rpos` at the
string, `shend = -1`, `shlim = 0`. The frame is decfloat's, which contains
`__floatscan`'s 0x98 bytes. -/
structure Input (c : Call) : Prop where
  ret : c.Returnable
  frame : Region c.mem (c.rsp - 8344) 8352
  file : Region c.mem (word c.args 7) 232
  sep : Apart c.mem (word c.args 7) 232 (c.rsp - 8344) 8352
  src : Readable c.mem (memLoad c.mem (word c.args 7 + 8) 64) 2
  zero : memLoad c.mem (memLoad c.mem (word c.args 7 + 8) 64) 8 = 48
  nul : memLoad c.mem (memLoad c.mem (word c.args 7 + 8) 64 + 1) 8 = 0
  srcFile : Apart c.mem (memLoad c.mem (word c.args 7 + 8) 64) 2 (word c.args 7 + 8) 8
  srcFrame : Apart c.mem (memLoad c.mem (word c.args 7 + 8) 64) 2 (c.rsp - 8344) 8352
  shend : memLoad c.mem (word c.args 7 + 184) 64 = -1
  shlim : memLoad c.mem (word c.args 7 + 192) 64 = 0
  prec : (word c.args 6).setWidth 32 = 1
  bits : Readable c.mem bitsSlot 4
  emin : Readable c.mem eminSlot 4
  mx : MxDefault (c.args[39].get 32)
  fcw : FcwMasked (c.args[51].get 16)
  es : fswES (c.args[48].get 16) = 0
  empty : ftwTag (c.args[50].get 16) (fswTop (c.args[48].get 16) + 7) = 3

def Post (c : Call) (o : CFG.Output Value KernelData Reg.count) : Prop :=
  c.Returns o ∧ LoadedZero c.args o.values ∧
  KeptBytes c.mem o.store [(word c.args 7 + 8, 8), (c.rsp - 8344, 8344)] ∧
  memLoad o.store (word c.args 7 + 8) 64 = memLoad c.mem (word c.args 7 + 8) 64 + 1

def spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Input c
  post := Post

def frameSpec : FnSpec KernelData := AtofFrame.withFrame spec fun c o =>
  KeptBytes c.mem o.store (AtofFrame.ranges (c.rsp-8344) 8344 [(word c.args 7+8,8)])

set_option maxRecDepth 16384 in
/-- `__floatscan(f, 1, 1)` for `"0"`: it consumes the zero, pushes back the
terminator and tail-calls decfloat, which returns `+0.0` on the x87 stack. -/
theorem withinFrame : SatisfiesWithin image "__floatscan" frameSpec (fun _ => 200) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, h⟩
  change Call at c
  have frame := h.frame
  have file := h.file
  have low := (frame.base_toNat (by decide)).1
  have frameLow := frame.low
  have fileLow := file.low
  have hrsp : word c.args 4 = c.rsp := rfl
  have entry : Thread.enterFn image "__floatscan" c.args c.mem [] =
      some (block 0 Fn.__floatscan.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have fileF (off len b lb : Nat) (h1 : off + len ≤ 232) (h2 : 0 < len) (h3 : b + lb ≤ 8352) (h4 : 0 < lb) :
      Apart c.mem (word c.args 7 + BitVec.ofNat 64 off) len (c.rsp - 8344 + BitVec.ofNat 64 b) lb :=
    Region.apartBoth file frame h.sep off len b lb h1 h3 h2 h4
  have fileB (off len : Nat) (h1 : off + len ≤ 232) (h2 : 0 < len) :
      Apart c.mem (word c.args 7 + BitVec.ofNat 64 off) len (c.rsp - 8344) 8344 := by
    have := fileF off len 0 8344 h1 h2 (by decide) (by decide)
    rwa [BitVec.add_zero] at this
  -- b0, b1
  obtain ⟨u0, s0, g0, f0⟩ := stage0 c.args c.mem h.prec
  have p0 : (word u0 6).setWidth 32 = 1 := by unfold word; rw [g0.r6]; exact h.prec
  have w0 : ∀ k ∈ ([8, 16, 24, 32, 40, 48] : List Nat), Writable code c.mem (word u0 4 - BitVec.ofNat 64 k) 8 := by
    intro k hk
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    have hk' : 8 ≤ k ∧ k ≤ 48 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    unfold word; rw [g0.r4]
    change Writable code c.mem (c.rsp - BitVec.ofNat 64 k) 8
    rw [Region.sub_as_offset (j := 8344) (by omega) (by decide) low]
    exact frame.writeAt _ 8 (by omega) (by omega)
  obtain ⟨u1, s1, e1_4, e1_3, e1_6, f1⟩ := stage1 u0 c.mem w0 p0 h.bits h.emin
    (by unfold word; rw [g0.r4]; exact low)
  have pushEq : pushStore u0 c.mem = (pushStore c.args c.mem) := by
    simp only [pushStore, word]; rw [g0.r4, g0.r15, g0.r14, g0.r13, g0.r12, g0.r5, g0.r3]
  rw [pushEq] at s1
  have kept1 := pushStore_kept frame
  rw [hrsp] at kept1
  have sp1 := pushStore_space c.args c.mem
  have r1 : word u1 4 = c.rsp - 152 := by rw [e1_4]; unfold word; rw [g0.r4]; rfl
  have b1 : word u1 3 = word c.args 7 := by rw [e1_3]; unfold word; rw [g0.r7]
  have fp1 : Fpu u1 c.args := f1.trans f0
  -- FILE loads through the pushes
  have keptLoad (off w : Nat) (h1 : off + w / 8 ≤ 232) (h2 : 0 < w / 8) :
      memLoad (pushStore c.args c.mem) (word c.args 7 + BitVec.ofNat 64 off) w = memLoad c.mem (word c.args 7 + BitVec.ofNat 64 off) w := by
    apply kept1.load (file.readAt off (w / 8) h1 h2).1
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact fileB off (w / 8) h1 h2
  have srcB : Apart c.mem (memLoad c.mem (word c.args 7 + 8) 64) 2 (c.rsp - 8344) 8344 := h.srcFrame.sub frameLow (by simp) (by simp)
  have src0 : Readable c.mem (memLoad c.mem (word c.args 7 + 8) 64) 1 := h.src.sub (Nat.le_refl _) (by omega)
  have srcLow := h.src.1
  have src1a : (memLoad c.mem (word c.args 7 + 8) 64 + 1).toNat = (memLoad c.mem (word c.args 7 + 8) 64).toNat + 1 := toNat_add_ofNat srcLow (by decide)
  have src1 : Readable c.mem (memLoad c.mem (word c.args 7 + 8) 64 + 1) 1 := h.src.sub (by omega) (by omega)
  have srcAt0 (x : BitVec 64) (len : Nat) (hap : Apart c.mem (memLoad c.mem (word c.args 7 + 8) 64) 2 x len) : Apart c.mem (memLoad c.mem (word c.args 7 + 8) 64) 1 x len :=
    (hap.symm.sub srcLow (Nat.le_refl _) (by omega)).symm
  have srcAt1 (x : BitVec 64) (len : Nat) (hap : Apart c.mem (memLoad c.mem (word c.args 7 + 8) 64) 2 x len) : Apart c.mem (memLoad c.mem (word c.args 7 + 8) 64 + 1) 1 x len :=
    (hap.symm.sub srcLow (by omega) (by omega)).symm
  have file1 := file.ofSpace sp1
  have frame1 := frame.ofSpace sp1
  -- b2: shgetc
  have rposA : memLoad (pushStore c.args c.mem) (word c.args 7 + 8) 64 = memLoad c.mem (word c.args 7 + 8) 64 := keptLoad 8 64 (by decide) (by decide)
  have shendA : memLoad (pushStore c.args c.mem) (word c.args 7 + 184) 64 = -1 := (keptLoad 184 64 (by decide) (by decide)).trans h.shend
  obtain ⟨u2, s2, e2_0, e2_6, e2_12, e2_3, e2_4, f2⟩ := stage2 u1 (pushStore c.args c.mem)
    (by rw [b1]; exact file1.readAt 8 8 (by decide) (by decide))
    (by rw [b1]; exact file1.readAt 184 8 (by decide) (by decide))
    (by rw [b1, rposA, shendA]; exact neg_one_ne src0)
  rw [b1, rposA] at e2_0
  have b2 : word u2 3 = word c.args 7 := by unfold word; rw [e2_3]; exact b1
  -- b3: '0'
  have byte2 : memLoad (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (memLoad c.mem (word c.args 7 + 8) 64) 8 = 48 := by
    rw [load_store_apart' _ (kept1.readable src0) (Apart.of_space' sp1 (srcAt0 _ _ h.srcFile))]
    rw [kept1.load src0.1 (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact srcAt0 _ _ srcB)]
    exact h.zero
  obtain ⟨u3, s3, d3, e3_12, e3_3, e3_4, f3⟩ := stage3 u2 (pushStore c.args c.mem)
    (by rw [b2]; exact file1.writeAt 8 8 (by decide) (by decide)) (by rw [e2_0]; exact kept1.readable src0)
    (by rw [b2, e2_0]; exact byte2)
  rw [b2, e2_0] at s3
  have b3 : word u3 3 = word c.args 7 := by unfold word; rw [e3_3]; exact b2
  have sp2 : Memory.space (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) = Memory.space c.mem := by rw [space_memStore, sp1]
  obtain ⟨u4, s4, e4_6, e4_12, e4_3, e4_4, f4⟩ := stage4 u3 (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) d3
  have d4 : (word u4 6).setWidth 32 = 48 := by unfold word; rw [e4_6]; exact d3
  obtain ⟨u5, s5, e5_6, one5, e5_3, e5_4, f5⟩ := stage5 u4 (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) d4
  have d5 : (word u5 6).setWidth 32 = 48 := by unfold word; rw [e5_6]; exact d4
  obtain ⟨u6, s8, e6_6, e6_12, a6, e6_3, e6_4, f6⟩ := stage8 u5 (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) d5
  have d6 : (word u6 6).setWidth 32 = 48 := by unfold word; rw [e6_6]; exact d5
  have rsp6 : word u6 4 = c.rsp - 152 := by
    unfold word; rw [e6_4, e5_4, e4_4, e3_4, e2_4]; exact r1
  -- b205: spill pok != 0
  have frame2 := frame.ofSpace sp2
  have slot91 : c.rsp - 152 + 91 = c.rsp - 8344 + BitVec.ofNat 64 8283 := by
    rw [show c.rsp - 152 = c.rsp - BitVec.ofNat 64 152 from rfl,
      Region.sub_as_offset (k := 152) (j := 8344) (by decide) (by decide) low, BitVec.add_assoc]
    rfl
  obtain ⟨u7, s205, e7_6, e7_12, e7_3, e7_4, f7⟩ := stage205 u6 (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1))
    (by rw [rsp6, slot91]; exact frame2.writeAt 8283 1 (by decide) (by decide)) a6
  rw [rsp6] at s205
  have sp3 : Memory.space (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) = Memory.space c.mem := by rw [space_memStore, sp2]
  have file3 := file.ofSpace sp3
  have d7 : (word u7 6).setWidth 32 = 48 := by unfold word; rw [e7_6]; exact d6
  have b7 : word u7 3 = word c.args 7 := by
    unfold word; rw [e7_3, e6_3, e5_3, e4_3]; exact b3
  have rsp7 : word u7 4 = c.rsp - 152 := by unfold word; rw [e7_4]; exact rsp6
  -- b198, b199: '0' then the next byte
  obtain ⟨u8, s198, e8_6, e8_12, e8_3, e8_4, f8⟩ := stage198 u7 (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) d7
  have b8 : word u8 3 = word c.args 7 := by unfold word; rw [e8_3]; exact b7
  have slotFile : Apart c.mem (word c.args 7 + BitVec.ofNat 64 8) 8 (c.rsp - 8344 + BitVec.ofNat 64 8283) 1 :=
    fileF 8 8 8283 1 (by decide) (by decide) (by decide) (by decide)
  have rpos3 : memLoad (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) 64 = memLoad c.mem (word c.args 7 + 8) 64 + 1 := by
    rw [slot91]
    refine (file.skipOut (a := 8) (r := 64) (w := 8) _ sp2 (by decide) (by decide) slotFile).trans ?_
    exact file.hit (a := 8) _ sp1 (by decide)
  have shend3 : memLoad (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 184) 64 = -1 := by
    rw [slot91]
    refine (file.skipOut (a := 184) (r := 64) (w := 8) _ sp2 (by decide) (by decide)
      (fileF 184 8 8283 1 (by decide) (by decide) (by decide) (by decide))).trans ?_
    refine (file.skip (a := 184) (b := 8) (w := 64) (r := 64) _ sp1 (by decide)).trans ?_
    exact shendA
  obtain ⟨u9, s199, e9_0, e9_6, e9_12, e9_3, e9_4, f9⟩ := stage199 u8 (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6))
    (by rw [b8]; exact file3.readAt 8 8 (by decide) (by decide))
    (by rw [b8]; exact file3.readAt 184 8 (by decide) (by decide))
    (by rw [b8, rpos3, shend3]; exact neg_one_ne src1)
  rw [b8, rpos3] at e9_0
  have b9 : word u9 3 = word c.args 7 := by unfold word; rw [e9_3]; exact b8
  -- b200: the terminator
  have slotSrc : Apart c.mem (memLoad c.mem (word c.args 7 + 8) 64 + 1) 1 (c.rsp - 8344 + BitVec.ofNat 64 8283) 1 :=
    (srcAt1 _ _ h.srcFrame).sub frameLow (by rw [toNat_add_ofNat frameLow (by decide)]; omega)
      (by rw [toNat_add_ofNat frameLow (by decide)]; omega)
  have nul4 : memLoad (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (memLoad c.mem (word c.args 7 + 8) 64 + 1) 8 = 0 := by
    rw [load_store_apart' _ (by exact (file.ofSpace sp3 |>.ofSpace rfl) |> fun _ => (Readable.memStore (Readable.memStore (kept1.readable src1) _ _) _ _))
      (Apart.of_space' sp3 (srcAt1 _ _ h.srcFile))]
    rw [slot91, load_store_apart' _ (Readable.memStore (kept1.readable src1) _ _) (Apart.of_space' sp2 slotSrc)]
    rw [load_store_apart' _ (kept1.readable src1) (Apart.of_space' sp1 (srcAt1 _ _ h.srcFile))]
    rw [kept1.load src1.1 (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact srcAt1 _ _ srcB)]
    exact h.nul
  obtain ⟨u10, s200, e10_0, e10_6, e10_12, e10_3, e10_4, f10⟩ := stage200 u9 (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6))
    (by rw [b9]; exact file3.writeAt 8 8 (by decide) (by decide))
    (by rw [e9_0]; exact Readable.memStore (Readable.memStore (kept1.readable src1) _ _) _ _)
  rw [b9, e9_0] at s200 e10_0
  rw [nul4] at e10_0
  have sp4 : Memory.space (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) = Memory.space c.mem := by rw [space_memStore, sp3]
  have file4 := file.ofSpace sp4
  have b10 : word u10 3 = word c.args 7 := by unfold word; rw [e10_3]; exact b9
  have a10 : (word u10 0).setWidth 32 = 0 := by rw [e10_0]; rfl
  obtain ⟨u11, s201, e11_6, e11_12, e11_3, e11_4, f11⟩ := stage201 u10 (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) a10
  have b11 : word u11 3 = word c.args 7 := by unfold word; rw [e11_3]; exact b10
  -- b202: shlim
  have shlim4 : memLoad (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 192) 64 = 0 := by
    refine (file.skip (a := 192) (b := 8) (w := 64) (r := 64) _ sp3 (by decide)).trans ?_
    rw [slot91]
    refine (file.skipOut (a := 192) (r := 64) (w := 8) _ sp2 (by decide) (by decide)
      (fileF 192 8 8283 1 (by decide) (by decide) (by decide) (by decide))).trans ?_
    refine (file.skip (a := 192) (b := 8) (w := 64) (r := 64) _ sp1 (by decide)).trans ?_
    exact (keptLoad 192 64 (by decide) (by decide)).trans h.shlim
  obtain ⟨u12, s202, e12_6, e12_12, e12_3, e12_4, f12⟩ := stage202 u11 (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1))
    (by rw [b11]; exact file4.readAt 192 8 (by decide) (by decide)) (by rw [b11]; exact shlim4)
  have b12 : word u12 3 = word c.args 7 := by unfold word; rw [e12_3]; exact b11
  -- b203: shunget
  obtain ⟨u13, s203, e13_6, e13_12, e13_3, e13_4, f13⟩ := stage203 u12 (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1))
    (by rw [b12]; exact file4.writeAt 8 8 (by decide) (by decide))
  have rpos4 : memLoad (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) 64 = memLoad c.mem (word c.args 7 + 8) 64 + 1 + 1 := file.hit (a := 8) _ sp3 (by decide)
  rw [b12, rpos4, BitVec.add_sub_cancel] at s203
  have sp5 : Memory.space (memStore (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) = Memory.space c.mem := by rw [space_memStore, sp4]
  have frame5 := frame.ofSpace sp5
  have file5 := file.ofSpace sp5
  have rsp13 : word u13 4 = c.rsp - 152 := by
    unfold word; rw [e13_4, e12_4, e11_4, e10_4, e9_4, e8_4]; exact rsp7
  have b13 : word u13 3 = word c.args 7 := by unfold word; rw [e13_3]; exact b12
  have slotAt (k : Nat) (hk : k ≤ 152) :
      c.rsp - 152 + BitVec.ofNat 64 k = c.rsp - 8344 + BitVec.ofNat 64 (8192 + k) := by
    rw [show c.rsp - 152 = c.rsp - BitVec.ofNat 64 152 from rfl,
      Region.sub_as_offset (k := 152) (j := 8344) (by decide) (by decide) low, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    rfl
  -- frame loads in M5 at offsets above the spilled byte
  have high5 (o : Nat) (ho : 8284 ≤ o ∧ o ≤ 8344) :
      memLoad (memStore (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 8344 + BitVec.ofNat 64 o) 64 = memLoad (pushStore c.args c.mem) (c.rsp - 8344 + BitVec.ofNat 64 o) 64 := by
    have ap (o' : Nat) (h' : o' + 8 ≤ 8352) := (fileF 8 8 o' 8 (by decide) (by decide) h' (by decide)).symm
    refine (frame.skipOut (a := o) (r := 64) (w := 64) _ sp4 (by omega) (by decide) (ap o (by omega))).trans ?_
    refine (frame.skipOut (a := o) (r := 64) (w := 64) _ sp3 (by omega) (by decide) (ap o (by omega))).trans ?_
    rw [slot91]
    refine (frame.skip (a := o) (b := 8283) (w := 8) (r := 64) _ sp2 (by omega)).trans ?_
    exact frame.skipOut (a := o) (r := 64) (w := 64) _ sp1 (by omega) (by decide) (ap o (by omega))
  obtain ⟨u14, s204, rsp14', file14', sign14, e14_6, pop3, pop5, pop12, pop13, pop14, pop15, f14⟩ :=
    stage204 u13 (memStore (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (by
      intro k hk; rw [rsp13]
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [slotAt _ (by decide)]; exact frame5.readAt _ 8 (by decide) (by decide)))
  rw [rsp13] at rsp14' pop3 pop5 pop12 pop13 pop14 pop15
  have rsp14 : word u14 4 = c.rsp := by rw [rsp14']; bv_omega
  have file14 : word u14 7 = word c.args 7 := by rw [file14', b13]
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := pushStore_pop frame
  rw [hrsp] at q3 q5 q12 q13 q14 q15
  have popEq (k o : Nat) (hk : k ≤ 152) (hko : 8192 + k = o) (ho : 8284 ≤ o ∧ o ≤ 8344) (x : BitVec 64)
      (hx : memLoad (pushStore c.args c.mem) (c.rsp - 8344 + BitVec.ofNat 64 o) 64 = x) :
      memLoad (memStore (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + BitVec.ofNat 64 k) 64 = x := by
    rw [slotAt k hk, hko, high5 o ho, hx]
  have pk3 : word u14 3 = word c.args 3 := pop3.trans (popEq 104 8296 (by decide) rfl (by decide) _ q3)
  have pk5 : word u14 5 = word c.args 5 := pop5.trans (popEq 112 8304 (by decide) rfl (by decide) _ q5)
  have pk12 : word u14 12 = word c.args 12 := pop12.trans (popEq 120 8312 (by decide) rfl (by decide) _ q12)
  have pk13 : word u14 13 = word c.args 13 := pop13.trans (popEq 128 8320 (by decide) rfl (by decide) _ q13)
  have pk14 : word u14 14 = word c.args 14 := pop14.trans (popEq 136 8328 (by decide) rfl (by decide) _ q14)
  have pk15 : word u14 15 = word c.args 15 := pop15.trans (popEq 144 8336 (by decide) rfl (by decide) _ q15)
  have fp14 : Fpu u14 c.args :=
    f14.trans (f13.trans (f12.trans (f11.trans (f10.trans (f9.trans (f8.trans (f7.trans (f6.trans
      (f5.trans (f4.trans (f3.trans (f2.trans fp1))))))))))))
  have retAt : c.rsp = c.rsp - 8344 + BitVec.ofNat 64 8344 := by bv_omega
  have ret5 : memLoad (memStore (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) c.rsp 64 = c.ret := by
    have e := high5 8344 (by decide)
    rw [← retAt] at e
    rw [e]
    have ap := frame.apartAt 8344 8 0 8344 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [BitVec.add_zero, ← retAt] at ap
    have rd := frame.readAt 8344 8 (by decide) (by decide)
    rw [← retAt] at rd
    rw [kept1.load rd.1 (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact ap)]
    rfl
  -- decfloat's entry
  have rposM5 : memLoad (memStore (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (word c.args 7 + 8) 64 = memLoad c.mem (word c.args 7 + 8) 64 + 1 := file.hit (a := 8) _ sp4 (by decide)
  have digit14 : (word u14 6).setWidth 32 = 48 := by
    unfold word; rw [e14_6, e13_6, e12_6, e11_6, e10_6, e9_6, e8_6]; exact d7
  have one12 : word u13 12 = 1 := by
    unfold word; rw [e13_12, e12_12, e11_12, e10_12, e9_12, e8_12, e7_12, e6_12]; exact one5
  have sign14 : (word u14 8).setWidth 32 = 1 := by rw [sign14, one12]; rfl
  have din : Decfloat.Input ⟨u14, (memStore (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1))⟩ := by
    have r' : Call.rsp ⟨u14, (memStore (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1))⟩ = c.rsp := rsp14
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, digit14, sign14, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [r', file14]
    · unfold Call.Returnable Call.ret
      rw [r']
      refine ⟨?_, ?_⟩
      · have rr := frame5.readAt 8344 8 (by decide) (by decide)
        rw [← retAt] at rr; exact rr
      · change (memLoad _ c.rsp 64).toNat < _
        rw [ret5]; exact h.ret.2
    · exact frame5
    · exact file5
    · exact Apart.of_space' sp5 h.sep
    · rw [rposM5]; exact Readable.memStore (Readable.memStore
        (Readable.memStore (Readable.memStore (kept1.readable src1) _ _) _ _) _ _) _ _
    · rw [rposM5]
      rw [load_store_apart' _ (Readable.memStore (Readable.memStore (Readable.memStore
        (kept1.readable src1) _ _) _ _) _ _) (Apart.of_space' sp4 (srcAt1 _ _ h.srcFile))]
      exact nul4
    · rw [rposM5]; exact Apart.of_space' sp5 (srcAt1 _ _ h.srcFile)
    · rw [rposM5]; exact Apart.of_space' sp5 (srcAt1 _ _ h.srcFrame)
    · refine (file.skip (a := 184) (b := 8) (w := 64) (r := 64) _ sp4 (by decide)).trans ?_
      refine (file.skip (a := 184) (b := 8) (w := 64) (r := 64) _ sp3 (by decide)).trans ?_
      exact shend3
    · refine (file.skip (a := 192) (b := 8) (w := 64) (r := 64) _ sp4 (by decide)).trans ?_
      exact shlim4
    · rw [congrArg (Value.get 32) fp14.mx]; exact h.mx
    · rw [congrArg (Value.get 16) fp14.cw]; exact h.fcw
    · rw [congrArg (Value.get 16) fp14.sw]; exact h.es
    · rw [congrArg (Value.get 16) fp14.tw, congrArg (Value.get 16) fp14.sw]; exact h.empty
  obtain ⟨t, o, ent, run, post, innerFrame⟩ := Decfloat.withinFrame ⟨u14, (memStore (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1))⟩ u14 (memStore (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) ⟨⟨rfl, rfl⟩, din⟩
  rw [ent] at s204
  simp only [Thread.Outcome.ofOption_some] at s204
  refine ⟨_, o, entry, ?_, ?_⟩
  · refine (ExecWithin.step lookup (N := 2) (by decide) (by decide) s0
      (ExecWithin.step lookup (N := 16) (by decide) (by decide) s1
      (ExecWithin.step lookup (N := 3) (by decide) (by decide) s2
      (ExecWithin.step lookup (N := 7) (by decide) (by decide) s3
      (ExecWithin.step lookup (N := 2) (by decide) (by decide) s4
      (ExecWithin.step lookup (N := 4) (by decide) (by decide) s5
      (ExecWithin.step lookup (N := 4) (by decide) (by decide) s8
      (ExecWithin.step lookup (N := 4) (by decide) (by decide) s205
      (ExecWithin.step lookup (N := 2) (by decide) (by decide) s198
      (ExecWithin.step lookup (N := 3) (by decide) (by decide) s199
      (ExecWithin.step lookup (N := 4) (by decide) (by decide) s200
      (ExecWithin.step lookup (N := 3) (by decide) (by decide) s201
      (ExecWithin.step lookup (N := 2) (by decide) (by decide) s202
      (ExecWithin.step lookup (N := 2) (by decide) (by decide) s203
      (ExecWithin.step lookup (N := 13) (by decide) (by decide) s204 run))))))))))))))).mono ?_
    change _ ≤ 200
    dsimp only
    omega
  · refine ⟨?_, ?narrow⟩
    case narrow =>
      change KeptBytes c.mem o.store (AtofFrame.ranges (c.rsp-8344) 8344 [(word c.args 7+8,8)])
      dsimp only at innerFrame
      have rsp' (m : KernelData) : Call.rsp ⟨u14,m⟩ = c.rsp := rsp14
      rw [rsp',file14,slot91] at innerFrame
      have fileCover : AtofFrame.Covers (AtofFrame.ranges (c.rsp-8344) 8344 [(word c.args 7+8,8)])
          (word c.args 7+8,8) := AtofFrame.coversExtra (List.mem_singleton_self _) (by
            have addr := toNat_add_ofNat fileLow (show 8<232 by decide)
            change (word c.args 7+BitVec.ofNat 64 8).toNat+8≤_; omega)
      apply AtofFrame.compose _ innerFrame frameLow (by decide) (Nat.le_refl _) _
      · refine AtofFrame.store _ ?_ fileCover
        refine AtofFrame.store _ ?_ fileCover
        refine AtofFrame.storeStack _ ?_ frameLow (by decide) (by decide) (by decide)
        refine AtofFrame.store _ ?_ fileCover
        unfold pushStore
        repeat' refine AtofFrame.storeStack _ ?_ frameLow (by decide) (by decide) (by decide)
        exact KeptBytes.refl _ _
      · intro r hr; obtain rfl := List.mem_singleton.mp hr; exact fileCover
    change Post c o
    obtain ⟨⟨otag, o4, okept⟩, lz, okb, orp⟩ := post
    have csk : CalleeSavedKept c.args u14 :=
      ⟨pk3, pk5, pk12, pk13, pk14, pk15, savedControls_of_eq (congrArg (Value.get 64) fp14.fs)
        (by rw [congrArg (Value.get 32) fp14.mx])⟩
    have fileIn (k : KernelData) (hk : KeptBytes c.mem k [(word c.args 7 + 8, 8), (c.rsp - 8344, 8344)])
        (val : BitVec 64) :
        KeptBytes c.mem (memStore k (word c.args 7 + 8) val) [(word c.args 7 + 8, 8), (c.rsp - 8344, 8344)] := by
      have addr := toNat_add_ofNat fileLow (show 8 < 232 by omega)
      have e8 : word c.args 7 + 8 = word c.args 7 + BitVec.ofNat 64 8 := rfl
      exact hk.extend (a := word c.args 7 + 8) (n := 8) (KeptBytes.store _ _ _) (by simp) (Nat.le_refl _)
        (by simp) (by rw [e8, addr]; omega)
    have k1' : KeptBytes c.mem (pushStore c.args c.mem) [(word c.args 7 + 8, 8), (c.rsp - 8344, 8344)] :=
      ⟨kept1.1, fun a ha hap => kept1.2 a ha (fun w hw => by
          rw [List.mem_singleton] at hw; subst hw; exact hap _ (by simp)), kept1.3,
        fun p o ho hno => kept1.4 p o ho (fun w hw => by
          rw [List.mem_singleton] at hw; subst hw; exact hno _ (by simp))⟩
    have k2' := fileIn _ k1' ((memLoad c.mem (word c.args 7 + 8) 64) + 1)
    have k3' : KeptBytes c.mem (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) [(word c.args 7 + 8, 8), (c.rsp - 8344, 8344)] := by
      have addr := toNat_add_ofNat frameLow (show 8283 < 8352 by omega)
      rw [slot91]
      exact k2'.extend (a := c.rsp - 8344) (n := 8344) (KeptBytes.store _ _ _) (by simp) (by omega)
        (by omega) (by omega)
    have k4' := fileIn _ k3' ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)
    have k5' := fileIn _ k4' ((memLoad c.mem (word c.args 7 + 8) 64) + 1)
    have rsp14m : Call.rsp ⟨u14, (memStore (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1))⟩ = c.rsp := rsp14
    rw [file14, rsp14m] at okb
    refine ⟨⟨?_, ?_, csk.trans okept⟩, lz.congr (Decfloat.Fpu.refl _) fp14, ?_, ?_⟩
    · rw [otag]; change some (⟨64, memLoad (memStore (memStore (memStore (memStore (pushStore c.args c.mem) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (c.rsp - 152 + 91) (pokByte u6)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1 + 1)) (word c.args 7 + 8) ((memLoad c.mem (word c.args 7 + 8) 64) + 1)) (word u14 4) 64⟩ : Value) = _; rw [rsp14, ret5]
    · rw [o4]; exact congrArg (· + 8) rsp14
    · exact k5'.absorb okb (fun w hw => ⟨w, hw, Nat.le_refl _, Nat.le_refl _, by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
        rcases hw with rfl | rfl
        · have := toNat_add_ofNat fileLow (show 8 < 232 by omega)
          change (word c.args 7 + BitVec.ofNat 64 8).toNat + 8 ≤ _; omega
        · change (c.rsp - 8344).toNat + 8344 ≤ _; omega⟩)
    · have e : ∀ m', word (Call.args ⟨u14, m'⟩) 7 = word c.args 7 := fun _ => file14
      rw [e] at orp
      rw [orp]; exact rposM5

theorem within : SatisfiesWithin image "__floatscan" spec (fun _ => 200) :=
  AtofFrame.forget withinFrame

end ProvableZdr.Llama2c.Musl.Fmt.Floatscan
