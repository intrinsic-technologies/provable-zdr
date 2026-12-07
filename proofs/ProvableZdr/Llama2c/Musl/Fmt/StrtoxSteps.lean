import ProvableZdr.Llama2c.Img.Evals339
import ProvableZdr.Llama2c.Img.Evals340
import ProvableZdr.Llama2c.Img.Evals336
import ProvableZdr.Llama2c.Img.Evals402
import ProvableZdr.Llama2c.Img.Link
import ProvableZdr.Llama2c.Musl.Fmt.FloatscanZero

/-! `__shlim(f, 0)` with the x87 and SSE state kept (B's `Stdio.Shlim.within`
states only the ABI registers), and the four strtox blocks on the
`strtod(s, 0)` path. -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Strtox
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open ProvableZdr.Llama2c.Musl.Fmt.Decfloat (Fpu LoadedZero LoadedZero.congr)

/-! ### `__shlim` with a zero limit -/

set_option maxRecDepth 8192 in
theorem lookupShlim : image.func "__shlim" = some (Fn.__shlim.ir place___shlim) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__shlim.fn, place___shlim⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__shlim")) rfl

/-- The FILE after `__shlim(f, 0)`: `shlim = 0`, `shcnt = buf - rpos`,
`shend = rend`. -/
def shlimStore (m : KernelData) (f : BitVec 64) : KernelData :=
  memStore (memStore (memStore m (f + 192) (0 : BitVec 64)) (f + 200)
    (memLoad m (f + 88) 64 - memLoad m (f + 8) 64)) (f + 184) (memLoad m (f + 16) 64)

def shlimSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Region m (word v 7) 232 ∧ Apart m c.rsp 8 (word v 7) 232 ∧
    word v 6 = 0
  post c o := c.Returns o ∧ Fpu o.values c.args ∧ o.store = shlimStore c.mem (word c.args 7)

theorem shlim_within : SatisfiesWithin image "__shlim" shlimSpec (fun _ => 10) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, file, apart, zero⟩
  change Call at c
  have entry : Thread.enterFn image "__shlim" c.args c.mem [] =
      some ⟨"__shlim", 0, 0, ⟨c.args, Fn.__shlim.b0 place___shlim, c.mem⟩, []⟩ := by
    rw [Thread.enterFn_of_func lookupShlim]; rfl
  have sp1 := space_memStore c.mem (word c.args 7 + 192) (0 : BitVec 64)
  have r16 : memLoad (memStore (memStore c.mem (word c.args 7 + 192) (0 : BitVec 64)) (word c.args 7 + 200)
      (memLoad c.mem (word c.args 7 + 88) 64 - memLoad c.mem (word c.args 7 + 8) 64)) (word c.args 7 + 16) 64 =
      memLoad c.mem (word c.args 7 + 16) 64 := by
    refine (file.skip (a := 16) (b := 200) (w := 64) (r := 64) _ sp1 (by decide)).trans ?_
    exact file.skip (a := 16) (b := 192) (w := 64) (r := 64) _ rfl (by decide)
  have step0 : ∃ u, (⟨"__shlim", 0, 0, ⟨c.args, Fn.__shlim.b0 place___shlim, c.mem⟩, []⟩ : Thread KernelData).blockStep image =
      .next ⟨"__shlim", 2, 0, ⟨u, Fn.__shlim.b2 place___shlim,
        memStore (memStore c.mem (word c.args 7 + 192) (0 : BitVec 64)) (word c.args 7 + 200)
          (memLoad c.mem (word c.args 7 + 88) 64 - memLoad c.mem (word c.args 7 + 8) 64)⟩, []⟩ ∧
      word u 7 = word c.args 7 ∧ word u 2 = memLoad c.mem (word c.args 7 + 16) 64 ∧ Keep c.args u ∧ Fpu u c.args := by
    refine ⟨?_, ?step, ?_⟩
    case step =>
      rw [Thread.blockStep_enter lookupShlim, Fn.__shlim.b0_eval]
      dsimp only
      have w192 : Writable code c.mem (word c.args 7 + 192) 8 := file.writeAt 192 8 (by decide) (by decide)
      have w200 : Writable code (memStore c.mem (word c.args 7 + 192) (0 : BitVec 64)) (word c.args 7 + 200) 8 :=
        (file.ofSpace sp1).writeAt 200 8 (by decide) (by decide)
      have r8 : Readable c.mem (word c.args 7 + 8) 8 := file.readAt 8 8 (by decide) (by decide)
      have r88 : Readable c.mem (word c.args 7 + 88) 8 := file.readAt 88 8 (by decide) (by decide)
      have sp2' : Memory.space (memStore (memStore c.mem (word c.args 7 + 192) (0 : BitVec 64)) (word c.args 7 + 200)
          (memLoad c.mem (word c.args 7 + 88) 64 - memLoad c.mem (word c.args 7 + 8) 64)) = Memory.space c.mem := by
        simp only [space_memStore]
      have r16' : Readable (memStore (memStore c.mem (word c.args 7 + 192) (0 : BitVec 64)) (word c.args 7 + 200)
          (memLoad c.mem (word c.args 7 + 88) 64 - memLoad c.mem (word c.args 7 + 8) 64)) (word c.args 7 + 16) 8 :=
        (file.ofSpace sp2').readAt 16 8 (by decide) (by decide)
      unfold word at zero w192 w200 r16' r16 r8 r88
      simp only [image_code]
      rw [zero]
      erw [ite_eq_left r8, ite_eq_left r88, ite_eq_left w192, ite_eq_left w200, ite_eq_left r16']
      rw [ite_eq_left (by decide)]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookupShlim, Fn.__shlim.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    refine ⟨rfl, r16, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨u, s0, u7, u2, ku, fu⟩ := step0
  have sp2 : Memory.space (memStore (memStore c.mem (word c.args 7 + 192) (0 : BitVec 64)) (word c.args 7 + 200)
      (memLoad c.mem (word c.args 7 + 88) 64 - memLoad c.mem (word c.args 7 + 8) 64)) = Memory.space c.mem := by
    simp only [space_memStore]
  have rsp : word u 4 = c.rsp := congrArg (Value.get 64) ku.2.1
  have retS : memLoad (shlimStore c.mem (word c.args 7)) c.rsp 64 = c.ret := by
    unfold shlimStore
    rw [load_store_apart' _ ((ret.1.memStore _ _).memStore _ _) (Apart.of_space' sp2 (file.apartOut apart 184 8 (by decide) (by decide)))]
    rw [load_store_apart' _ (ret.1.memStore _ _) (Apart.of_space' sp1 (file.apartOut apart 200 8 (by decide) (by decide)))]
    rw [load_store_apart' _ ret.1 (file.apartOut apart 192 8 (by decide) (by decide))]
    rfl
  have done : ∃ o, (⟨"__shlim", 2, 0, ⟨u, Fn.__shlim.b2 place___shlim,
        memStore (memStore c.mem (word c.args 7 + 192) (0 : BitVec 64)) (word c.args 7 + 200)
          (memLoad c.mem (word c.args 7 + 88) 64 - memLoad c.mem (word c.args 7 + 8) 64)⟩, []⟩ : Thread KernelData).blockStep image = .done o ∧
      shlimSpec.post c o := by
    have w184 : Writable code (memStore (memStore c.mem (word c.args 7 + 192) (0 : BitVec 64)) (word c.args 7 + 200)
          (memLoad c.mem (word c.args 7 + 88) 64 - memLoad c.mem (word c.args 7 + 8) 64)) (word c.args 7 + 184) 8 :=
      (file.ofSpace sp2).writeAt 184 8 (by decide) (by decide)
    have rd : Readable (shlimStore c.mem (word c.args 7)) c.rsp 8 := ((ret.1.memStore _ _).memStore _ _).memStore _ _
    have rd' : Readable (memStore (memStore (memStore c.mem (word c.args 7 + 192) (0 : BitVec 64)) (word c.args 7 + 200) (memLoad c.mem (word c.args 7 + 88) 64 - memLoad c.mem (word c.args 7 + 8) 64)) (word c.args 7 + 184) (memLoad c.mem (word c.args 7 + 16) 64)) c.rsp 8 := rd
    have retS' : memLoad (memStore (memStore (memStore c.mem (word c.args 7 + 192) (0 : BitVec 64)) (word c.args 7 + 200) (memLoad c.mem (word c.args 7 + 88) 64 - memLoad c.mem (word c.args 7 + 8) 64)) (word c.args 7 + 184) (memLoad c.mem (word c.args 7 + 16) 64)) c.rsp 64 =
        c.ret := retS
    refine ⟨?_, ?step, ?post⟩
    case step =>
      rw [Thread.blockStep_enter lookupShlim, Fn.__shlim.b2_eval]
      dsimp only
      have u7' : Value.get 64 u[7] = word c.args 7 := u7
      have u2' : Value.get 64 u[2] = memLoad c.mem (word c.args 7 + 16) 64 := u2
      have rsp' : Value.get 64 u[4] = c.rsp := rsp
      rw [u7', u2', rsp']
      simp only [image_code]
      erw [ite_eq_left w184]
      rw [ite_eq_left (And.intro rd' (by rw [retS']; exact ret.2))]
      simp only [Thread.transfer_returned, Thread.ret_nil]
      rfl
    case post =>
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · exact congrArg (fun x => some (⟨64, x⟩ : Value)) retS'
      · rfl
      · exact ⟨congrArg (Value.get 64) ku.1, congrArg (Value.get 64) ku.2.2.1,
          congrArg (Value.get 64) ku.2.2.2.1, congrArg (Value.get 64) ku.2.2.2.2.1,
          congrArg (Value.get 64) ku.2.2.2.2.2.1, congrArg (Value.get 64) ku.2.2.2.2.2.2.1,
          ku.2.2.2.2.2.2.2⟩
      · refine Fpu.trans ?_ fu
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rfl
  obtain ⟨o, s2, post⟩ := done
  exact ⟨_, o, entry, ExecWithin.step lookupShlim (N := 8) (by decide) (by decide) s0
    (ExecWithin.doneAt lookupShlim s2 (by decide : (Fn.__shlim.counts 2).length ≤ 2)), post⟩

/-! ### strtox -/

set_option maxRecDepth 8192 in
theorem lookup : image.func "strtox" = some (Fn.strtox.ir place_strtox) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.strtox.fn, place_strtox⟩)
    (i := entries.findIdx (fun e => e.fn.name == "strtox")) rfl

noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData := ⟨"strtox", b, 0, ⟨v, body place_strtox, m⟩, []⟩

theorem pc14 : place_strtox.pc Fn.strtox.code 14 = 0x40c0d0 := by decide +kernel
theorem pc18 : place_strtox.pc Fn.strtox.code 18 = 0x40c0e0 := by decide +kernel

/-- strtox's prologue at the frame base `rsp - 0x21b8` (strtox's 0x120 bytes and
the 0x2098 below for `__floatscan` and decfloat): four pushes, `sh_fromstring`'s
`rpos`, `buf` and `rend`, and the return address of the `__shlim` call. -/
def entryStore (v : Regs) (m : KernelData) : KernelData :=
  let b := word v 4 - 8632
  let m := memStore m (b + BitVec.ofNat 64 8624) (word v 13)
  let m := memStore m (b + BitVec.ofNat 64 8616) (word v 12)
  let m := memStore m (b + BitVec.ofNat 64 8608) (word v 5)
  let m := memStore m (b + BitVec.ofNat 64 8600) (word v 3)
  let m := memStore m (b + BitVec.ofNat 64 8360) (word v 7)
  let m := memStore m (b + BitVec.ofNat 64 8440) (word v 7)
  let m := memStore m (b + BitVec.ofNat 64 8368) (18446744073709551615 : BitVec 64)
  memStore m (b + BitVec.ofNat 64 8344) (0x40c0d0 : BitVec 64)

set_option maxRecDepth 16384 in
theorem stage0 (v : Regs) (m : KernelData) (frame : Region m (word v 4 - 8632) 8640) :
    ∃ u, (block 0 Fn.strtox.b0 v m).blockStep image =
        .ofOption (Thread.enterFn image "__shlim" u (entryStore v m)
          [.call "strtox" 1 (some ⟨64, 0x40c0d0⟩)]) ∧
      word u 4 = word v 4 - 8632 + BitVec.ofNat 64 8344 ∧ word u 7 = word v 4 - 8632 + BitVec.ofNat 64 8352 ∧
      word u 6 = 0 ∧ word u 3 = word v 7 ∧ word u 5 = word v 6 ∧ word u 12 = ((word v 2).setWidth 32).setWidth 64 ∧
      u[13] = v[13] ∧ u[14] = v[14] ∧ u[15] = v[15] ∧ Fpu u v := by
  have low := (frame.base_toNat (by decide)).1
  have off (k : Nat) (hk : k ≤ 8632) : word v 4 - BitVec.ofNat 64 k = (word v 4 - 8632) + BitVec.ofNat 64 (8632 - k) :=
    Region.sub_as_offset (j := 8632) hk (by decide) low
  have w8 (k : Nat) (hk : 8 ≤ k ∧ k ≤ 288) : Writable code m (word v 4 - BitVec.ofNat 64 k) 8 := by
    rw [off k (by omega)]; exact frame.writeAt _ 8 (by omega) (by omega)
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.strtox.b0_eval]
    dsimp only
    simp only [image_code, writable_memStore_iff]
    erw [ite_eq_left (w8 8 (by omega)), ite_eq_left (w8 16 (by omega)), ite_eq_left (w8 24 (by omega)),
      ite_eq_left (w8 32 (by omega)), ite_eq_left (w8 272 (by omega)), ite_eq_left (w8 192 (by omega)),
      ite_eq_left (w8 264 (by omega)), ite_eq_left (w8 288 (by omega))]
    simp only [Thread.transfer_call_fn]
    have a (k : Nat) (hk : k ≤ 8632) : Value.get 64 v[4] - BitVec.ofNat 64 k = (Value.get 64 v[4] - 8632) + BitVec.ofNat 64 (8632 - k) :=
      off k hk
    rw [show (Value.get 64 v[4] - 8 : BitVec 64) = _ from a 8 (by decide),
      show (Value.get 64 v[4] - 16 : BitVec 64) = _ from a 16 (by decide),
      show (Value.get 64 v[4] - 24 : BitVec 64) = _ from a 24 (by decide),
      show (Value.get 64 v[4] - 32 : BitVec 64) = _ from a 32 (by decide),
      show (Value.get 64 v[4] - 272 : BitVec 64) = _ from a 272 (by decide),
      show (Value.get 64 v[4] - 192 : BitVec 64) = _ from a 192 (by decide),
      show (Value.get 64 v[4] - 264 : BitVec 64) = _ from a 264 (by decide),
      show (Value.get 64 v[4] - 288 : BitVec 64) = _ from a 288 (by decide),
      show (Value.get 64 v[4] - 280 : BitVec 64) = _ from a 280 (by decide), pc14]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

set_option maxRecDepth 16384 in
/-- The `__floatscan(&f, prec, 1)` call. -/
theorem stage1 (v : Regs) (m : KernelData) (w : Writable code m (word v 4 - 8) 8) :
    ∃ u, (block 1 Fn.strtox.b1 v m).blockStep image =
        .ofOption (Thread.enterFn image "__floatscan" u (memStore m (word v 4 - 8) (0x40c0e0 : BitVec 64))
          [.call "strtox" 2 (some ⟨64, 0x40c0e0⟩)]) ∧
      word u 4 = word v 4 - 8 ∧ word u 7 = word v 4 ∧ word u 6 = ((word v 12).setWidth 32).setWidth 64 ∧
      word u 2 = 1 ∧ u[3] = v[3] ∧ u[5] = v[5] ∧ u[12] = v[12] ∧ u[13] = v[13] ∧ u[14] = v[14] ∧ u[15] = v[15] ∧
      Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.strtox.b1_eval]
    dsimp only
    simp only [image_code]
    unfold word at w
    erw [ite_eq_left w]
    simp only [Thread.transfer_call_fn]
    rw [pc18]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

set_option maxRecDepth 16384 in
/-- `endptr == NULL`. -/
theorem stage2 (v : Regs) (m : KernelData) (h : word v 5 = 0) :
    ∃ u, (block 2 Fn.strtox.b2 v m).blockStep image = .next (block 4 Fn.strtox.b4 u m) ∧
      u[3] = v[3] ∧ u[4] = v[4] ∧ u[5] = v[5] ∧ u[12] = v[12] ∧ u[13] = v[13] ∧ u[14] = v[14] ∧ u[15] = v[15] ∧
      Fpu u v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.strtox.b2_eval]
    unfold word at h
    rw [h, ite_eq_left (by decide)]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.strtox.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

set_option maxRecDepth 16384 in
/-- The epilogue. -/
theorem stage4 (v : Regs) (m : KernelData)
    (r : ∀ k ∈ ([248, 256, 264, 272, 280] : List Nat), Readable m (word v 4 + BitVec.ofNat 64 k) 8)
    (low : (memLoad m (word v 4 + 280) 64).toNat < Memory.userLimit) :
    ∃ o, (block 4 Fn.strtox.b4 v m).blockStep image = .done o ∧
      o.tag = some ⟨64, memLoad m (word v 4 + 280) 64⟩ ∧ o.store = m ∧ word o.values 4 = word v 4 + 288 ∧
      word o.values 3 = memLoad m (word v 4 + 248) 64 ∧ word o.values 5 = memLoad m (word v 4 + 256) 64 ∧
      word o.values 12 = memLoad m (word v 4 + 264) 64 ∧ word o.values 13 = memLoad m (word v 4 + 272) 64 ∧
      o.values[14] = v[14] ∧ o.values[15] = v[15] ∧ Fpu o.values v := by
  refine ⟨?_, ?step, ?_⟩
  case step =>
    rw [Thread.blockStep_enter lookup, Fn.strtox.b4_eval]
    unfold word at r low
    erw [ite_eq_left (r 248 (by decide)), ite_eq_left (r 256 (by decide)), ite_eq_left (r 264 (by decide)),
      ite_eq_left (r 272 (by decide)), ite_eq_left (And.intro (r 280 (by decide)) low)]
    simp only [Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end ProvableZdr.Llama2c.Musl.Fmt.Strtox
