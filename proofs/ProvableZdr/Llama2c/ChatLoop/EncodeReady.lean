import ProvableZdr.Llama2c.ChatLoop.EncodeHeap
import ProvableZdr.Llama2c.ChatLoop.EncodeCallSegment
import ProvableZdr.Llama2c.ChatLoop.HeapVisitFacts
import ProvableZdr.Llama2c.ChatLoop.Prompt.Tables
import ProvableZdr.Llama2c.BuildTokenizer.EncodeContract

/-! Full discharge of `Llama2c.BuildTokenizer.Encode.Ready` and the `encode` call
    continuation (`encodeAtCall` / `chatEncodePremisesPipe`) from the concrete
    chat state (`ChatPersistent`, `PipeStdioInv`, `ChatInputAt`, `Handoff`,
    and `ChatEncodeExtras`). -/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls
open Llama2c.BuildTokenizer.Encode

private theorem writable_congr_code_er {c1 c2 m p n} (h : c1 = c2) :
    Writable c1 m p n → Writable c2 m p n := by subst h; exact id

private theorem fs_of_savedControls_er {v w : Regs} (h : savedControls v = savedControls w)
    (hw : word w 53 = 0x418078) : word v 53 = 0x418078 :=
  (congrArg Prod.fst h).trans hw

private theorem bv_sub_sub_lit (x : BitVec 64) (a : Nat) (b : BitVec 64) :
    (x - BitVec.ofNat 64 a) - b = x - BitVec.ofNat 64 (a + b.toNat) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat]; bv_omega

private theorem bv_sub_add_lit (x : BitVec 64) (a : Nat) (b : BitVec 64) (h : b.toNat ≤ a) :
    (x - BitVec.ofNat 64 a) + b = x - BitVec.ofNat 64 (a - b.toNat) := by
  have hEq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b.toNat) + b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.mod_add_mod, Nat.sub_add_cancel h]
  rw [hEq]; bv_omega

private theorem memLoad8_of_memLoad32_zero (m : KernelData) (p : BitVec 64)
    (h : memLoad m p 32 = 0) : memLoad m p 8 = 0 := by
  have hB : memByte m p = 0 := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun x : BitVec 32 => x.getLsbD i) h
    have hR4 : List.range (32 / 8) = [0, 1, 2, 3] := rfl
    unfold memLoad at h0; rw [hR4] at h0
    simp only [List.foldl_cons, List.foldl_nil,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, Nat.mul_zero, BitVec.add_zero] at h0
    have hZ32 : BitVec.getLsbD (0 : BitVec 32) i = false := BitVec.getLsbD_zero
    rw [hZ32] at h0
    simp only [Bool.false_or, Nat.sub_zero, show ¬ (i < 0) by omega,
      show i < 32 by omega, decide_false, decide_true, Bool.not_false,
      Bool.true_and, Bool.or_eq_false_iff] at h0
    change (memByte m p).toNat.testBit i = (0#8).getLsbD i
    rw [BitVec.getLsbD_zero]
    exact h0.1.1.1
  have hR1 : List.range (8 / 8) = [0] := rfl
  unfold memLoad; rw [hR1]
  simp [List.foldl_cons, List.foldl_nil, BitVec.add_zero, hB]

private theorem bv_add_lit_add_lit (x : BitVec 64) (a b : Nat) :
    x + OfNat.ofNat a + OfNat.ofNat b = x + OfNat.ofNat (a + b) := by
  change x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b)
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv_add_lit_eq_sub968 (x : BitVec 64) (a b : Nat) (h : a + b = 968) :
    x + OfNat.ofNat a = (x + 968) - BitVec.ofNat 64 b := by
  change x + BitVec.ofNat 64 a = (x + BitVec.ofNat 64 968) - BitVec.ofNat 64 b
  have hEq : BitVec.ofNat 64 968 = BitVec.ofNat 64 a + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add, h]
  rw [hEq]; bv_omega

private theorem bv_sub_968_eq (x : BitVec 64) :
    (x + 968) - BitVec.ofNat 64 968 = x := by bv_omega

private theorem bv_sub_add_3448_2864 (x : BitVec 64) :
    x + 384 = (x + 968) - BitVec.ofNat 64 3448 + BitVec.ofNat 64 2864 := by bv_omega

private theorem bv_sub_add_3448_2480 (x : BitVec 64) :
    (x + 968) - BitVec.ofNat 64 3448 + BitVec.ofNat 64 2480 = x := by bv_omega

private theorem signExtend32_64_ofNat_er {idx : Nat} (h : idx < 32000) :
    (BitVec.ofNat 32 idx).signExtend 64 = BitVec.ofNat 64 idx := by
  have hMsb : (BitVec.ofNat 32 idx).msb = false := by
    rw [BitVec.msb_eq_decide]
    change decide (2 ^ 31 ≤ (BitVec.ofNat 32 idx).toNat) = false
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hMsb, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem signExtend32_64_shl3_er {idx : Nat} (h : idx < 32000) :
    (BitVec.ofNat 32 idx).signExtend 64 <<< 3 = BitVec.ofNat 64 (8 * idx) := by
  rw [signExtend32_64_ofNat_er h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * idx < 2 ^ 64)]
  omega

private theorem signExtend32_64_shl2_er {idx : Nat} (h : idx < 32000) :
    ((BitVec.ofNat 64 idx).setWidth 32).signExtend 64 <<< 2 = BitVec.ofNat 64 (4 * idx) := by
  have hSw : (BitVec.ofNat 64 idx).setWidth 32 = BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
  rw [hSw, signExtend32_64_ofNat_er h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * idx < 2 ^ 64)]
  omega

private theorem caller_rsp_eq_sp_2376 (c : Call) :
    c.rsp = Alloc.sp c + BitVec.ofNat 64 2376 := by
  unfold Alloc.sp Alloc.bottom; bv_omega

private theorem transformerField_off_le_er {i : Nat} (hi : i < 26) :
    80 + (if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)) + 8 ≤ 968 := by
  by_cases h1 : i < 2
  · simp [h1]; omega
  · by_cases h2 : i < 9
    · simp [h1, h2]; omega
    · by_cases h3 : i = 9
      · simp [h3]
      · simp [h1, h2, h3]; omega

/-! ### Preserved stack frame words across `encode` -/

/-- Caller-frame words on chat's and `encode`'s stack that are initialized by
    chat and `encode`'s prologue (`setupMem`) and remain untouched until tail
    `free(scratch)` returns to `Assistant.guide`. -/
structure EncodeFrameSaved (entry : KernelState) (outer : Call) (tokens : BitVec 64)
    (bytes user : List UInt8) (m : KernelData) : Prop where
  eos : memLoad m ((mainBase entry + 968) - BitVec.ofNat 64 3436) 8 = 0
  ret : memLoad m outer.rsp 64 = outer.ret
  bx : memLoad m ((mainBase entry + 968) - BitVec.ofNat 64 3408) 64 = word outer.args 3
  bp : memLoad m ((mainBase entry + 968) - BitVec.ofNat 64 3400) 64 = word outer.args 5
  r12 : memLoad m ((mainBase entry + 968) - BitVec.ofNat 64 3392) 64 = word outer.args 12
  r13 : memLoad m ((mainBase entry + 968) - BitVec.ofNat 64 3384) 64 = word outer.args 13
  r14 : memLoad m ((mainBase entry + 968) - BitVec.ofNat 64 3376) 64 = word outer.args 14
  r15 : memLoad m ((mainBase entry + 968) - BitVec.ofNat 64 3368) 64 = word outer.args 15
  steps : memLoad m (Alloc.sp (chatCaller entry) + 44) 32 = 512
  saves : Output.Epilogue.Saved (chatCaller entry) m
  arr : memLoad m (Alloc.sp (chatCaller entry) + 8) 64 = tokens
  prevUser : memLoad m (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656
  tr : memLoad m (Alloc.sp (chatCaller entry) + 24) 64 = word (chatCaller entry).args 7
  tok : memLoad m (Alloc.sp (chatCaller entry) + 32) 64 = word (chatCaller entry).args 6
  renderedPtr : memLoad m (Alloc.sp (chatCaller entry) + 48) 64 = Alloc.sp (chatCaller entry) + 1168
  formatPtr : memLoad m (Alloc.sp (chatCaller entry) + 56) 64 = Alloc.sp (chatCaller entry) + 96
  userText : CString m (Alloc.sp (chatCaller entry) + 656) user
  rendered : CString m (Alloc.sp (chatCaller entry) + 1168) bytes

private theorem encodeFrameSaved_of_keepBand {l entry outer tokens bytes user m m' keepOff keepLen}
    {K : List Range}
    (_p : ChatPersistent l entry m)
    (p' : ChatPersistent l entry m')
    (hOuterRsp : outer.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hUserFit : user.length < 512)
    (hBytesFit : bytes.length + 2 ≤ 1152)
    (hSaved : EncodeFrameSaved entry outer tokens bytes user m)
    (hKept : BytesKept m m' K)
    (hMem : ((mainBase entry + 968) - BitVec.ofNat 64 keepOff, keepLen) ∈ K)
    (hBand : 3448 ≤ keepOff ∧ keepLen = keepOff + 56) :
    EncodeFrameSaved entry outer tokens bytes user m' := by
  have bandLoad {k bits : Nat} (hk : k ≤ keepOff) (hFit : (keepOff - k) + bits / 8 ≤ keepLen) :
      memLoad m' ((mainBase entry + 968) - BitVec.ofNat 64 k) bits =
      memLoad m ((mainBase entry + 968) - BitVec.ofNat 64 k) bits := by
    have hEq : (mainBase entry + 968) - BitVec.ofNat 64 k =
        (mainBase entry + 968) - BitVec.ofNat 64 keepOff + BitVec.ofNat 64 (keepOff - k) := by
      rw [bv_sub_add_enc _ keepOff (keepOff - k) (by omega), Nat.sub_sub_self hk]
    rw [hEq]
    exact memLoad_of_bytesKept_sub_enc hKept hMem rfl hFit
  have spLoad {off bits : Nat} (hFit : off + bits / 8 ≤ 2384) :
      memLoad m' (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
      memLoad m (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
    rw [chatCaller_sp_eq, bv_sub_add_enc _ 3352 off (by omega)]
    exact bandLoad (by omega) (by omega)
  have hSaves' : Output.Epilogue.Saved (chatCaller entry) m' := by
    refine ⟨fun i => (spLoad (off := 2328 + 8 * i.val) (bits := 64) (by have := i.isLt; omega)).trans (hSaved.saves.bank i), ?_⟩
    have hRspEq : (chatCaller entry).rsp = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 2376 := by
      unfold Alloc.sp Alloc.bottom; bv_omega
    rw [hRspEq]
    exact (spLoad (off := 2376) (bits := 64) (by decide)).trans (hRspEq ▸ hSaved.saves.ret)
  have hUser' : CString m' (Alloc.sp (chatCaller entry) + 656) user := by
    have hEq656 : Alloc.sp (chatCaller entry) + 656 = (mainBase entry + 968) - BitVec.ofNat 64 2696 := by
      rw [chatCaller_sp_eq]; exact bv_sub_add_enc _ 3352 656 (by decide)
    refine ⟨hSaved.userText.1, by rw [hEq656]; exact p'.window.readAt (by decide) (by omega), ?_⟩
    intro i hi
    have hILt : i < user.length + 1 := by simpa using hi
    have hAddr : Alloc.sp (chatCaller entry) + 656 + BitVec.ofNat 64 i =
        Alloc.sp (chatCaller entry) + BitVec.ofNat 64 (656 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [hAddr]
    exact (spLoad (off := 656 + i) (bits := 8) (by omega)).trans (by rw [← hAddr]; exact hSaved.userText.2.2 i hi)
  have hRend' : CString m' (Alloc.sp (chatCaller entry) + 1168) bytes := by
    have hEq1168 : Alloc.sp (chatCaller entry) + 1168 = (mainBase entry + 968) - BitVec.ofNat 64 2184 := by
      rw [chatCaller_sp_eq]; exact bv_sub_add_enc _ 3352 1168 (by decide)
    refine ⟨hSaved.rendered.1, by rw [hEq1168]; exact p'.window.readAt (by decide) (by omega), ?_⟩
    intro i hi
    have hILt : i < bytes.length + 1 := by simpa using hi
    have hAddr : Alloc.sp (chatCaller entry) + 1168 + BitVec.ofNat 64 i =
        Alloc.sp (chatCaller entry) + BitVec.ofNat 64 (1168 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [hAddr]
    exact (spLoad (off := 1168 + i) (bits := 8) (by omega)).trans (by rw [← hAddr]; exact hSaved.rendered.2.2 i hi)
  exact {
    eos := (bandLoad (k := 3436) (bits := 8) (by omega) (by omega)).trans hSaved.eos
    ret := by rw [hOuterRsp]; exact (bandLoad (k := 3360) (bits := 64) (by omega) (by omega)).trans (hOuterRsp ▸ hSaved.ret)
    bx := (bandLoad (k := 3408) (bits := 64) (by omega) (by omega)).trans hSaved.bx
    bp := (bandLoad (k := 3400) (bits := 64) (by omega) (by omega)).trans hSaved.bp
    r12 := (bandLoad (k := 3392) (bits := 64) (by omega) (by omega)).trans hSaved.r12
    r13 := (bandLoad (k := 3384) (bits := 64) (by omega) (by omega)).trans hSaved.r13
    r14 := (bandLoad (k := 3376) (bits := 64) (by omega) (by omega)).trans hSaved.r14
    r15 := (bandLoad (k := 3368) (bits := 64) (by omega) (by omega)).trans hSaved.r15
    steps := (spLoad (off := 44) (bits := 32) (by decide)).trans hSaved.steps
    saves := hSaves'
    arr := (spLoad (off := 8) (bits := 64) (by decide)).trans hSaved.arr
    prevUser := (spLoad (off := 16) (bits := 64) (by decide)).trans hSaved.prevUser
    tr := (spLoad (off := 24) (bits := 64) (by decide)).trans hSaved.tr
    tok := (spLoad (off := 32) (bits := 64) (by decide)).trans hSaved.tok
    renderedPtr := (spLoad (off := 48) (bits := 64) (by decide)).trans hSaved.renderedPtr
    formatPtr := (spLoad (off := 56) (bits := 64) (by decide)).trans hSaved.formatPtr
    userText := hUser'
    rendered := hRend'
  }

/-- Transport `EncodeFrameSaved` across any `KeptBytes m k W` whose writes are
    disjoint from `[top - 3436, top - 3432)` (the `eos` byte) and from
    `[top - 3408, top - 3260)` and `[top - 3256, top - 968)` (the saved words,
    chat slots, `user`, `rendered`, `Epilogue.Saved`). -/
private theorem encodeFrameSaved_of_kept {l entry outer tokens bytes user m k} {W : List Range}
    (p : ChatPersistent l entry m)
    (hOuterRsp : outer.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hUserFit : user.length < 512)
    (hBytesFit : bytes.length + 2 ≤ 1152)
    (hSaved : EncodeFrameSaved entry outer tokens bytes user m)
    (fr : KeptBytes m k W)
    (hW : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit ∧
      NumDisjoint ((mainBase entry + 968) - BitVec.ofNat 64 3436, 4) w ∧
      NumDisjoint ((mainBase entry + 968) - BitVec.ofNat 64 3408, 148) w ∧
      NumDisjoint ((mainBase entry + 968) - BitVec.ofNat 64 3256, 2288) w) :
    EncodeFrameSaved entry outer tokens bytes user k := by
  have hLow := p.window.low; have hHi := p.window.high
  have hWinSub {a : Ptr} {n : Nat} {k0 len0 : Nat}
      (hk0 : k0 ≤ 32712) (hA : (mainBase entry + 968).toNat - k0 ≤ a.toNat)
      (hA2 : a.toNat + n ≤ (mainBase entry + 968).toNat - k0 + len0)
      (hDisj : ∀ w ∈ W, NumDisjoint ((mainBase entry + 968) - BitVec.ofNat 64 k0, len0) w) :
      ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (a, n) w := by
    intro w hw
    have hBase : ((mainBase entry + 968) - BitVec.ofNat 64 k0).toNat = (mainBase entry + 968).toNat - k0 :=
      p.window.at_ hk0
    have hSub : Within (a, n) ((mainBase entry + 968) - BitVec.ofNat 64 k0, len0) := by
      unfold Within; dsimp only; rw [hBase]; omega
    exact ⟨(hW w hw).1, NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ (hDisj w hw)⟩
  have loadLow {j bits : Nat} (hj1 : 3260 ≤ j) (hj2 : j ≤ 3408) (hFit : bits / 8 ≤ j - 3260) :
      memLoad k ((mainBase entry + 968) - BitVec.ofNat 64 j) bits =
      memLoad m ((mainBase entry + 968) - BitVec.ofNat 64 j) bits := by
    have hNat := p.window.at_ (by omega : j ≤ 32712)
    apply fr.load_disj p.window.injective (by omega)
    exact hWinSub (k0 := 3408) (len0 := 148) (by decide) (by omega) (by omega) (fun w hw => (hW w hw).2.2.1)
  have loadHigh {j bits : Nat} (hj1 : 968 ≤ j) (hj2 : j ≤ 3256) (hFit : bits / 8 ≤ j - 968) :
      memLoad k ((mainBase entry + 968) - BitVec.ofNat 64 j) bits =
      memLoad m ((mainBase entry + 968) - BitVec.ofNat 64 j) bits := by
    have hNat := p.window.at_ (by omega : j ≤ 32712)
    apply fr.load_disj p.window.injective (by omega)
    exact hWinSub (k0 := 3256) (len0 := 2288) (by decide) (by omega) (by omega) (fun w hw => (hW w hw).2.2.2)
  have hEosK : memLoad k ((mainBase entry + 968) - BitVec.ofNat 64 3436) 8 = 0 := by
    have hNat := p.window.at_ (by decide : 3436 ≤ 32712)
    refine (fr.load_disj p.window.injective (by omega) ?_).trans hSaved.eos
    exact hWinSub (k0 := 3436) (len0 := 4) (by decide) (by omega) (by omega) (fun w hw => (hW w hw).2.1)
  have spLow {off bits : Nat} (hFit : off + bits / 8 ≤ 92) :
      memLoad k (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
      memLoad m (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
    rw [chatCaller_sp_eq, bv_sub_add_enc _ 3352 off (by omega)]
    exact loadLow (by omega) (by omega) (by omega)
  have spHigh {off bits : Nat} (hLo : 96 ≤ off) (hFit : off + bits / 8 ≤ 2384) :
      memLoad k (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
      memLoad m (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
    rw [chatCaller_sp_eq, bv_sub_add_enc _ 3352 off (by omega)]
    exact loadHigh (by omega) (by omega) (by omega)
  have hSavesK : Output.Epilogue.Saved (chatCaller entry) k := by
    refine ⟨fun i => (spHigh (off := 2328 + 8 * i.val) (bits := 64) (by omega) (by have := i.isLt; omega)).trans (hSaved.saves.bank i), ?_⟩
    have hRspEq : (chatCaller entry).rsp = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 2376 := by
      unfold Alloc.sp Alloc.bottom; bv_omega
    rw [hRspEq]
    exact (spHigh (off := 2376) (bits := 64) (by decide) (by decide)).trans (hRspEq ▸ hSaved.saves.ret)
  have hUserK : CString k (Alloc.sp (chatCaller entry) + 656) user := by
    refine ⟨hSaved.userText.1, fr.readable hSaved.userText.2.1, ?_⟩
    intro i hi
    have hILt : i < user.length + 1 := by simpa using hi
    have hAddr : Alloc.sp (chatCaller entry) + 656 + BitVec.ofNat 64 i =
        Alloc.sp (chatCaller entry) + BitVec.ofNat 64 (656 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [hAddr]
    exact (spHigh (off := 656 + i) (bits := 8) (by omega) (by omega)).trans (by rw [← hAddr]; exact hSaved.userText.2.2 i hi)
  have hRendK : CString k (Alloc.sp (chatCaller entry) + 1168) bytes := by
    refine ⟨hSaved.rendered.1, fr.readable hSaved.rendered.2.1, ?_⟩
    intro i hi
    have hILt : i < bytes.length + 1 := by simpa using hi
    have hAddr : Alloc.sp (chatCaller entry) + 1168 + BitVec.ofNat 64 i =
        Alloc.sp (chatCaller entry) + BitVec.ofNat 64 (1168 + i) := by
      rw [BitVec.ofNat_add]; bv_omega
    rw [hAddr]
    exact (spHigh (off := 1168 + i) (bits := 8) (by omega) (by omega)).trans (by rw [← hAddr]; exact hSaved.rendered.2.2 i hi)
  exact {
    eos := hEosK
    ret := by rw [hOuterRsp]; exact (loadLow (j := 3360) (bits := 64) (by decide) (by decide) (by decide)).trans (hOuterRsp ▸ hSaved.ret)
    bx := (loadLow (j := 3408) (bits := 64) (by decide) (by decide) (by decide)).trans hSaved.bx
    bp := (loadLow (j := 3400) (bits := 64) (by decide) (by decide) (by decide)).trans hSaved.bp
    r12 := (loadLow (j := 3392) (bits := 64) (by decide) (by decide) (by decide)).trans hSaved.r12
    r13 := (loadLow (j := 3384) (bits := 64) (by decide) (by decide) (by decide)).trans hSaved.r13
    r14 := (loadLow (j := 3376) (bits := 64) (by decide) (by decide) (by decide)).trans hSaved.r14
    r15 := (loadLow (j := 3368) (bits := 64) (by decide) (by decide) (by decide)).trans hSaved.r15
    steps := (spLow (off := 44) (bits := 32) (by decide)).trans hSaved.steps
    saves := hSavesK
    arr := (spLow (off := 8) (bits := 64) (by decide)).trans hSaved.arr
    prevUser := (spLow (off := 16) (bits := 64) (by decide)).trans hSaved.prevUser
    tr := (spLow (off := 24) (bits := 64) (by decide)).trans hSaved.tr
    tok := (spLow (off := 32) (bits := 64) (by decide)).trans hSaved.tok
    renderedPtr := (spLow (off := 48) (bits := 64) (by decide)).trans hSaved.renderedPtr
    formatPtr := (spLow (off := 56) (bits := 64) (by decide)).trans hSaved.formatPtr
    userText := hUserK
    rendered := hRendK
  }

/-! ### Stack-words room helper from `ChatPersistent.window` -/

theorem stackWordsRoom10_of_window {l entry} {c : Call} {off : Nat}
    (p : ChatPersistent l entry c.mem)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 off)
    (hOffLo : 8 ≤ off)
    (hFit : off + 80 ≤ 32712) :
    StackWords.Room 10 c := by
  have hLow := p.window.low; have hHi := p.window.high
  have hSlotEq (i : Fin 11) :
      StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (off + 8 * i.val) := by
    unfold StackWords.slot; rw [hRsp, bv_sub_sub_enc]
  have hSlotNat (i : Fin 11) :
      (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (off + 8 * i.val) := by
    rw [hSlotEq i]; exact p.window.at_ (by have := i.isLt; omega)
  refine ⟨fun i => by
      have hi := i.isLt; rw [hSlotEq i]
      exact p.window.readAt (k := off + 8 * i.val) (n := 8) (by omega) (by omega),
    fun i _ => by
      have hi := i.isLt; rw [hSlotEq i]
      exact p.window.writeAt (k := off + 8 * i.val) (n := 8) (by omega) (by omega), ?_⟩
  intro i j hij
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hi := i.isLt; have hj := j.isLt
  have sI := hSlotNat i; have sJ := hSlotNat j
  refine p.window.injective.apart ?_ ?_ ?_
  · rw [sI]; omega
  · rw [sJ]; omega
  · by_cases hlt : i.val < j.val
    · right; dsimp only; rw [sI, sJ]; omega
    · left; dsimp only; rw [sI, sJ]; omega

/-! ### Unified `SearchMemory` builder for `.dummy`, `.codepoint`, and `.merge` -/

theorem searchMemory {l entry H m} {site : SearchSite} {v : Regs}
    {t : Llama2c.BuildTokenizer.Tables} {sorted : BitVec 64} {src : Nat → Nat} {key : List UInt8}
    (p : ChatPersistent l entry m)
    (inv : HeapInv (heapEnv l) m H)
    (hSp : word v 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448)
    (hTokObj : word v 13 = mainBase entry + 368)
    (_hVoc : memLoad m (mainBase entry + 368) 64 = t.vocab)
    (hSortedSlot : memLoad m (mainBase entry + 384) 64 = sorted)
    (hCount : memLoad m (mainBase entry + 392) 32 = 32000)
    (hSortedNz : sorted ≠ 0)
    (hSortedOwned : (sorted, 512000) ∈ H.allocs)
    (hRec : Llama2c.BuildTokenizer.Records t H m 32000)
    (hSorted : Sorted m sorted src)
    (hPtrs : ∀ i < 32000, memLoad m (SortTree.cell sorted i) 64 = t.ptr m (src i))
    (hKey : CString m (site.key v) key)
    (hKeyLoc : (site = .dummy ∧ site.key v = 0x4130c5 ∧ key = [32]) ∨
      (∃ scr, site.key v = scr ∧ (scr, 57) ∈ H.allocs ∧ key.length + 1 ≤ 57)) :
    SearchMemory site v m key src := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSubOff (k : Nat) (hk : k ≤ 32712) :
      ((mainBase entry + 968) - BitVec.ofNat 64 k).toNat = (mainBase entry + 968).toNat - k :=
    p.window.at_ hk
  have hObj16 : word v 13 + 16 = (mainBase entry + 968) - BitVec.ofNat 64 584 := by
    rw [hTokObj, bv_add_lit_add_lit]; exact bv_add_lit_eq_sub968 _ 384 584 (by decide)
  have hObj24 : word v 13 + 24 = (mainBase entry + 968) - BitVec.ofNat 64 576 := by
    rw [hTokObj, bv_add_lit_add_lit]; exact bv_add_lit_eq_sub968 _ 392 576 (by decide)
  have hSp16 : word v 4 + 16 = (mainBase entry + 968) - BitVec.ofNat 64 3432 := by rw [hSp]; exact bv_sub_add_lit _ 3448 16 (by decide)
  have hSp24 : word v 4 + 24 = (mainBase entry + 968) - BitVec.ofNat 64 3424 := by rw [hSp]; exact bv_sub_add_lit _ 3448 24 (by decide)
  have hSpM8 : word v 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3456 := by rw [hSp]; exact bv_sub_sub_lit _ 3448 8
  have hSlots : SearchSlot v m :=
    ⟨by rw [hObj16]; exact p.window.readAt (by decide) (by decide),
     by rw [hObj24]; exact p.window.readAt (by decide) (by decide),
     by rw [hSp16]; exact p.window.writeAt (by decide) (by decide),
     by rw [hSp24]; exact p.window.writeAt (by decide) (by decide),
     by rw [hSpM8]; exact p.window.writeAt (by decide) (by decide)⟩
  have hSB : sortedBase v m = sorted := by
    unfold sortedBase; rw [hTokObj, bv_add_lit_add_lit]; exact hSortedSlot
  have hCnt : memLoad m (word v 13 + 24) 32 = 32000 := by
    rw [hTokObj, bv_add_lit_add_lit]; exact hCount
  have hWriteBand : ∀ r ∈ site.writes v,
      (mainBase entry + 968).toNat - 3456 ≤ r.1.toNat ∧
      r.1.toNat + r.2 ≤ (mainBase entry + 968).toNat - 3416 := by
    intro r hr
    cases site <;> simp only [SearchSite.writes, List.nil_append, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    all_goals
      rcases hr with rfl | rfl | rfl
      all_goals first
        | (dsimp only; rw [hSp16, hSubOff 3432 (by decide)]; exact ⟨by omega, by omega⟩)
        | (dsimp only; rw [hSp24, hSubOff 3424 (by decide)]; exact ⟨by omega, by omega⟩)
        | (dsimp only; rw [hSpM8, hSubOff 3456 (by decide)]; exact ⟨by omega, by omega⟩)
  have hKeyApartBand : ∀ r : Range,
      (mainBase entry + 968).toNat - 3536 ≤ r.1.toNat →
      r.1.toNat + r.2 ≤ (mainBase entry + 968).toNat - 3416 →
      Apart m (site.key v) (key.length + 1) r.1 r.2 := by
    intro r hr1 hr2
    rcases hKeyLoc with ⟨_, hPtr, hK⟩ | ⟨scr, hPtr, hOwned, hLen⟩
    · rw [hPtr, hK]
      have hC5 : (0x4130c5 : Ptr).toNat + 2 ≤ 0x419000 := by decide
      have hRLo : 0x419000 ≤ r.1.toNat := Nat.le_trans hSb (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hr1)
      exact p.window.injective.apart (by decide) (by omega) (.inl (by change (0x4130c5 : Ptr).toNat + 2 ≤ r.1.toNat; omega))
    · rw [hPtr]
      have hLim := allocLow_enc inv hOwned
      have hSub : Within (scr, key.length + 1) (scr, 57) := ⟨Nat.le_refl _, by dsimp only; omega⟩
      have hD := NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩
        (allocApartStack_enc p inv hOwned (w := r) (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hr1) (by omega))
      exact p.window.injective.apart (Nat.le_trans hSub.2 hLim) (by omega) hD
  have hSortedApartBand : ∀ i < 32000, ∀ r : Range,
      (mainBase entry + 968).toNat - 3536 ≤ r.1.toNat →
      r.1.toNat + r.2 ≤ (mainBase entry + 968).toNat - 3416 →
      Bsearch.separated m (SortTree.cell sorted i) (Calls.Tokenizer.piece (src i)) r ∧
      Apart m (SortTree.cell sorted i + 8) 4 r.1 r.2 := by
    intro i hi r hr1 hr2
    have hInside := hSorted.inside i hi
    have hRdS := (FileHeap.allocationAccess inv hSortedOwned).1
    have hCellNat : (SortTree.cell sorted i).toNat = sorted.toNat + 16 * i :=
      toNat_add_ofNat hRdS.1 (by omega : 16 * i < 512000)
    have hCell8Nat : (SortTree.cell sorted i + 8).toNat = sorted.toNat + 16 * i + 8 := by
      have h8 : SortTree.cell sorted i + 8 = sorted + BitVec.ofNat 64 (16 * i + 8) := by
        unfold SortTree.cell; rw [BitVec.ofNat_add]; bv_omega
      rw [h8, toNat_add_ofNat hRdS.1 (by omega : 16 * i + 8 < 512000)]; omega
    have hSubCell : Within (SortTree.cell sorted i, 8) (sorted, 512000) := by
      unfold Within; dsimp only; rw [hCellNat]; omega
    have hSubId : Within (SortTree.cell sorted i + 8, 4) (sorted, 512000) := by
      unfold Within; dsimp only; rw [hCell8Nat]; omega
    have hRWinLo : (mainBase entry + 968).toNat - 32712 ≤ r.1.toNat :=
      Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hr1
    have hDCell := NumDisjoint.within hSubCell ⟨Nat.le_refl _, Nat.le_refl _⟩
      (allocApartStack_enc p inv hSortedOwned (w := r) hRWinLo (by omega))
    have hDId := NumDisjoint.within hSubId ⟨Nat.le_refl _, Nat.le_refl _⟩
      (allocApartStack_enc p inv hSortedOwned (w := r) hRWinLo (by omega))
    have hPOwned := (hRec.entries (src i) hInside).owned
    have hDPtr := allocApartStack_enc p inv hPOwned (w := r) hRWinLo (by omega)
    refine ⟨⟨p.window.injective.apart (Nat.le_trans hSubCell.2 hRdS.1) (by omega) hDCell, ?_⟩,
      p.window.injective.apart (Nat.le_trans hSubId.2 hRdS.1) (by omega) hDId⟩
    rw [hPtrs i hi]
    exact p.window.injective.apart (allocLow_enc inv hPOwned) (by omega) hDPtr
  refine ⟨hSlots, hSB ▸ hSorted, hSB ▸ hSortedNz, hCnt,
    by rw [hSp16]; exact p.window.readAt (by decide) (by decide),
    p.window.injective.apart (by rw [hSp16, hSubOff 3432 (by decide)]; omega)
      (by rw [hSp24, hSubOff 3424 (by decide)]; omega)
      (.inl (by rw [hSp16, hSp24, hSubOff 3432 (by decide), hSubOff 3424 (by decide)]; omega)),
    p.window.injective.apart (by rw [hSp16, hSubOff 3432 (by decide)]; omega)
      (by rw [hSpM8, hSubOff 3456 (by decide)]; omega)
      (.inr (by rw [hSp16, hSpM8, hSubOff 3432 (by decide), hSubOff 3456 (by decide)]; omega)),
    hKey,
    fun r hr => hKeyApartBand r (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) (hWriteBand r hr).1) (hWriteBand r hr).2,
    fun i hi r hr => hSB ▸ (hSortedApartBand i hi r (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) (hWriteBand r hr).1) (hWriteBand r hr).2).1,
    fun i hi r hr => hSB ▸ (hSortedApartBand i hi r (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) (hWriteBand r hr).1) (hWriteBand r hr).2).2, ?_⟩
  intro w args
  let c := site.activation v w m key src
  have fr := site.frame v w m
  have hWinC : Llama2c.Calls.Window c.mem (mainBase entry + 968) 32712 56 := p.window.of_space fr.space
  have hCRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3456 :=
    (show c.rsp = word v 4 - 8 from args.sp).trans hSpM8
  have hFpBand : ∀ r ∈ c.footprint,
      (mainBase entry + 968).toNat - 3536 ≤ r.1.toNat ∧
      r.1.toNat + r.2 ≤ (mainBase entry + 968).toNat - 3456 := by
    intro r hr
    have hFpEq : c.footprint = bsearchWrites (word v 4) := by
      change [(word w 4 - 8, 8), (word w 4 - 16, 8), (word w 4 - 24, 8), (word w 4 - 32, 8),
        (word w 4 - 40, 8), (word w 4 - 48, 8), (word w 4 - 64, 8), (word w 4 - 72 - 8, 8)] = _
      rw [args.sp]; rfl
    rw [hFpEq] at hr
    unfold bsearchWrites at hr
    rw [hSpM8] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (dsimp only; rw [bv_sub_sub_lit, hSubOff _ (by decide)]; simp only [BitVec.reduceToNat, Nat.reduceAdd]; exact ⟨by omega, by omega⟩)
      | (dsimp only; rw [bv_sub_sub_lit, bv_sub_sub_lit, hSubOff _ (by decide)]; simp only [BitVec.reduceToNat, Nat.reduceAdd]; exact ⟨by omega, by omega⟩)
  have hKeyPtrEq : c.view.keyPtr = (mainBase entry + 968) - BitVec.ofNat 64 3432 :=
    (show c.view.keyPtr = word w 7 from rfl).trans (args.key.trans hSp16)
  have hKeyLoad : memLoad c.mem c.view.keyPtr 64 = site.key v := by
    have hSaved := site.saved hSlots args
      (p.window.injective.apart (by rw [hSp16, hSubOff 3432 (by decide)]; omega)
        (by rw [hSp24, hSubOff 3424 (by decide)]; omega)
        (.inl (by rw [hSp16, hSp24, hSubOff 3432 (by decide), hSubOff 3424 (by decide)]; omega)))
      (p.window.injective.apart (by rw [hSp16, hSubOff 3432 (by decide)]; omega)
        (by rw [hSpM8, hSubOff 3456 (by decide)]; omega)
        (.inr (by rw [hSp16, hSpM8, hSubOff 3432 (by decide), hSubOff 3456 (by decide)]; omega)))
    exact hSaved.2
  have hBaseEq : c.view.base = sorted := args.base.trans hSB
  have hCellEq (i : Nat) : c.view.cell i = SortTree.cell sorted i := by
    unfold Bsearch.TableView.cell SortTree.cell; rw [hBaseEq]
    change BitVec.ofNat 64 i * BitVec.ofNat 64 16 + sorted = sorted + BitVec.ofNat 64 (16 * i)
    rw [BitVec.add_comm]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_comm]
  have hCellLoad (i : Nat) (hi : i < 32000) : memLoad c.mem (c.view.cell i) 64 = t.ptr m (src i) := by
    rw [hCellEq i]
    have hLoad := fr.load (n := 64) (hSorted.entry i hi).1.1
      (fun r hr => (hSortedApartBand i hi r (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) (hWriteBand r hr).1) (hWriteBand r hr).2).1.1)
    exact hLoad.trans (hPtrs i hi)
  have hWinRoom : StackWords.Room 10 c.toCall := by
    have hSlotEq (i : Fin 11) :
        StackWords.slot c.toCall i = (mainBase entry + 968) - BitVec.ofNat 64 (3456 + 8 * i.val) := by
      unfold StackWords.slot; rw [hCRsp, bv_sub_sub_enc]
    have hSlotNat (i : Fin 11) :
        (StackWords.slot c.toCall i).toNat = (mainBase entry + 968).toNat - (3456 + 8 * i.val) := by
      rw [hSlotEq i]; exact hWinC.at_ (by have := i.isLt; omega)
    refine ⟨fun i => by have hi := i.isLt; rw [hSlotEq i]; exact hWinC.readAt (k := 3456 + 8 * i.val) (n := 8) (by omega) (by omega),
      fun i _ => by have hi := i.isLt; rw [hSlotEq i]; exact hWinC.writeAt (k := 3456 + 8 * i.val) (n := 8) (by omega) (by omega), ?_⟩
    intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hi := i.isLt; have hj := j.isLt
    have sI := hSlotNat i; have sJ := hSlotNat j
    refine hWinC.injective.apart ?_ ?_ ?_
    · rw [sI]; omega
    · rw [sJ]; omega
    · by_cases hlt : i.val < j.val
      · right; dsimp only; rw [sI, sJ]; omega
      · left; dsimp only; rw [sI, sJ]; omega
  refine ⟨hWinRoom, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hr1, hr2⟩ := hFpBand r hr
    refine ⟨?_, ?_⟩
    · rw [hKeyPtrEq]
      have h32 := hSubOff 3432 (by decide)
      refine hWinC.injective.apart ?_ ?_ ?_
      · rw [h32]; omega
      · exact Nat.le_trans hr2 (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.le_add_right _ 56) hHi))
      · right; dsimp only; rw [h32]; exact Nat.le_trans hr2 (Nat.sub_le_sub_left (by decide) _)
    · rw [hKeyLoad]
      exact Apart.of_space' fr.space (hKeyApartBand r hr1 (Nat.le_trans hr2 (Nat.sub_le_sub_left (by decide) _)))
  · intro i hi r hr
    obtain ⟨hr1, hr2⟩ := hFpBand r hr
    have hSep := (hSortedApartBand i hi r hr1 (Nat.le_trans hr2 (Nat.sub_le_sub_left (by decide) _))).1
    refine ⟨(hCellEq i).symm ▸ Apart.of_space' fr.space hSep.1, ?_⟩
    rw [hCellLoad i hi]
    have hSep2 := hSep.2; rw [hPtrs i hi] at hSep2
    exact Apart.of_space' fr.space hSep2
  · intro i hi r hr
    obtain ⟨hr1, hr2⟩ := hFpBand r hr
    rw [hBaseEq]
    exact Apart.of_space' fr.space (hSortedApartBand i hi r hr1 (Nat.le_trans hr2 (Nat.sub_le_sub_left (by decide) _))).2

/-! ### `SprintfEntry` and `ProbeRoom` for BPE merge pair formatting -/

theorem pairSprintfEntry {l entry H m v w} {t : Llama2c.BuildTokenizer.Tables} {scratch : BitVec 64} {a b : Nat}
    (p : ChatPersistent l entry m)
    (inv : HeapInv (heapEnv l) m H)
    (hSp : word v 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448)
    (hBuf : word v 12 = scratch)
    (hTokObj : word v 13 = mainBase entry + 368)
    (hVoc : memLoad m (mainBase entry + 368) 64 = t.vocab)
    (hRec : Llama2c.BuildTokenizer.Records t H m 32000)
    (hScrOwned : (scratch, 57) ∈ H.allocs)
    (hScrApart : ∀ j < 32000, t.ptr m j ≠ scratch)
    (hDf : v[22].get 1 = 0)
    (ha : a < 32000) (hb : b < 32000)
    (hId1 : memLoad m (pairCell v) 32 = BitVec.ofNat 32 a)
    (hId2 : memLoad m (pairCell v + 4) 32 = BitVec.ofNat 32 b)
    (args : PairArgs v w m) :
    Musl.Fmt.Print.SprintfEntry (pairCall v w m a b) := by
  let c := pairCall v w m a b
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hPush : KeptBytes m c.mem [(word v 4 - 8, 8)] := KeptBytes.store m _ _
  have hWinC : Llama2c.Calls.Window c.mem (mainBase entry + 968) 32712 56 := p.window.of_space hPush.space
  have hSpM8 : word v 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3456 := by rw [hSp]; exact bv_sub_sub_lit _ 3448 8
  have hCRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3456 := args.stack.trans hSpM8
  have hCRspNat : c.rsp.toNat = (mainBase entry + 968).toNat - 3456 := by
    rw [hCRsp]; exact hWinC.at_ (by decide : 3456 ≤ 32712)
  have hScrRange : Musl.Fmt.Print.scratch c = ((mainBase entry + 968) - BitVec.ofNat 64 4776, 1320) := by
    unfold Musl.Fmt.Print.scratch Musl.Fmt.sprintfFrame; rw [hCRsp, bv_sub_sub_enc]
  have hScrNat : (Musl.Fmt.Print.scratch c).1.toNat = (mainBase entry + 968).toNat - 4776 := by
    rw [hScrRange]; exact hWinC.at_ (by decide : 4776 ≤ 32712)
  have hScrLen : (Musl.Fmt.Print.scratch c).2 = 1320 := rfl
  have hOutLen : (Musl.Fmt.Print.payload c).length + 1 ≤ 55 := by
    have hP : Musl.Fmt.Print.payload c = Calls.Tokenizer.piece a ++ Calls.Tokenizer.piece b := by
      unfold Musl.Fmt.Print.payload; simp [c, pairCall, Musl.Stdio.Formats.StringFormat.render]
    rw [hP]; exact pairFits ha hb
  have hOutPtr : word c.args 7 = scratch := args.dst.trans hBuf
  have hOutSub : Within (Musl.Fmt.Print.output c) (scratch, 57) := by
    unfold Musl.Fmt.Print.output Within; rw [hOutPtr]; exact ⟨Nat.le_refl _, by dsimp only; omega⟩
  have hScrAcc := FileHeap.allocationAccess inv hScrOwned
  have hInvC : HeapInv (heapEnv l) c.mem H := by
    obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
    rw [p.window.base] at fxLo fxHi
    have hSp8Nat : (word v 4 - 8).toNat = (mainBase entry + 968).toNat - 3456 := by
      rw [hSpM8]; exact p.window.at_ (by decide : 3456 ≤ 32712)
    have hInFx : Within (word v 4 - 8, 8) fx := by
      unfold Within; dsimp only; rw [hSp8Nat]; omega
    exact (Calls.HeapStatics.preserve inv p.sys p.window.injective hPush (fun u hu => by
      obtain rfl := List.mem_singleton.mp hu
      refine ⟨by dsimp only; rw [hSp8Nat]; omega,
        .inl ⟨by dsimp only; rw [hSp8Nat]; exact Nat.le_trans hSb (Nat.sub_le_sub_left (by decide) _),
          fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInFx (inv.1.regionsForeign r hr fx hfx)⟩⟩)).1
  have hRet : c.Returnable := by
    have hWr : Writable Img.image.code m (word v 4 - 8) 8 := by
      rw [hSpM8]; exact p.window.writeAt (by decide) (by decide)
    have hRetVal : c.ret = 0x404725 := by
      change memLoad (pairPush v m) (word w 4) 64 = _
      rw [args.stack]; exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ hWr
    exact ⟨by rw [hCRsp]; exact hWinC.readAt (by decide) (by decide), hRetVal ▸ (by decide : (0x404725 : Ptr).toNat < Memory.userLimit)⟩
  have hStackRoom : Musl.Fmt.StackRoom c.toCall Musl.Fmt.sprintfFrame := by
    refine ⟨by unfold Musl.Fmt.sprintfFrame; omega, ?_⟩
    have hEq : c.rsp - BitVec.ofNat 64 Musl.Fmt.sprintfFrame = (mainBase entry + 968) - BitVec.ofNat 64 4776 := by
      unfold Musl.Fmt.sprintfFrame; rw [hCRsp, bv_sub_sub_enc]
    rw [hEq]
    exact ⟨hWinC.readAt (by decide) (by decide), hWinC.writeAt (by decide) (by decide),
      fun x y _ _ => hWinC.injective x y trivial trivial⟩
  have hAlign : c.rsp.toNat % 16 = 8 := by
    have hAbi := p.abi; omega
  have hDstReg : Musl.Fmt.Region c.mem (Musl.Fmt.Print.output c).1 (Musl.Fmt.Print.output c).2 := by
    have hAcc := FileHeap.allocationAccess hInvC hScrOwned
    have hRd : Readable c.mem (Musl.Fmt.Print.output c).1 (Musl.Fmt.Print.output c).2 := by
      dsimp only [Musl.Fmt.Print.output]; rw [hOutPtr]; exact hAcc.1.sub (Nat.le_refl _) (by omega)
    have hWr : Writable Img.image.code c.mem (Musl.Fmt.Print.output c).1 (Musl.Fmt.Print.output c).2 := by
      dsimp only [Musl.Fmt.Print.output]; rw [hOutPtr]
      exact (writable_congr_code_er p.layout.codeEq hAcc.2).sub (Nat.le_refl _) (by omega)
    exact ⟨hRd, hWr, fun x y _ _ => hWinC.injective x y trivial trivial⟩
  have hRoC : RodataAtLaunch c.mem := by
    refine ⟨fun x n lo hi => hPush.readable (p.rodata.access x n lo hi), ?_, hWinC.injective⟩
    intro x lo hi
    have hB : memByte c.mem x = memByte m x := by
      apply hPush.bytes x (by omega)
      intro u hu; obtain rfl := List.mem_singleton.mp hu
      have hSp8Nat : (word v 4 - 8).toNat = (mainBase entry + 968).toNat - 3456 := by
        rw [hSpM8]; exact p.window.at_ (by decide : 3456 ≤ 32712)
      exact p.window.injective.apart (by omega) (by rw [hSp8Nat]; omega)
        (.inl (by dsimp only; rw [hSp8Nat]; omega))
    exact hB.trans (p.rodata.byte x lo hi)
  have hSlotVal (idx : Nat) (hIdx : idx < 32000) (addr : BitVec 64) (hVal : memLoad m addr 32 = BitVec.ofNat 32 idx) :
      memLoad m (pairSlot v m addr) 64 = t.ptr m idx := by
    unfold pairSlot Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell
    rw [hTokObj, hVoc, hVal, signExtend32_64_shl3_er hIdx]
  have hFirstPtr : word c.args 2 = t.ptr m a := args.first.trans (hSlotVal a ha _ hId1)
  have hSecondPtr : word c.args 1 = t.ptr m b := args.second.trans (hSlotVal b hb _ hId2)
  have hInputAlloc (j : Nat) (hj : j < 32000) (ptr : BitVec 64) (hPtr : ptr = t.ptr m j) :
      ptr ≠ 0 ∧ Musl.Fmt.Print.InputString c ptr (Calls.Tokenizer.piece j) := by
    subst hPtr
    have hOwned := (hRec.entries j hj).owned
    have hStrM := (hRec.entries j hj).string
    have hStrC : CString c.mem (t.ptr m j) (Calls.Tokenizer.piece j) :=
      Trinkle.unchangedString hStrM hPush (fun u hu => by
        obtain rfl := List.mem_singleton.mp hu
        have hSp8Nat : (word v 4 - 8).toNat = (mainBase entry + 968).toNat - 3456 := by
          rw [hSpM8]; exact p.window.at_ (by decide : 3456 ≤ 32712)
        exact p.window.injective.apart hStrM.2.1.1 (by rw [hSp8Nat]; omega)
          (allocApartStack_enc p inv hOwned (by rw [hSp8Nat]; omega) (by rw [hSp8Nat]; omega)))
    have hNeScr : (t.ptr m j, (Calls.Tokenizer.piece j).length + 1) ≠ (scratch, 57) :=
      fun h => hScrApart j hj (congrArg Prod.fst h)
    refine ⟨alloc_ne_zero_enc inv hOwned, hStrC, ?_, ?_⟩
    · exact hWinC.injective.apart hStrC.2.1.1 (by rw [hScrNat, hScrLen]; omega)
        (allocApartStack_enc p inv hOwned (by rw [hScrNat]; omega) (by rw [hScrNat, hScrLen]; omega))
    · exact hWinC.injective.apart hStrC.2.1.1 (Nat.le_trans hOutSub.2 hScrAcc.1.1)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hOutSub (allocNumDisjoint_enc inv hOwned hScrOwned hNeScr))
  have hTables : ∀ tbl ∈ [Musl.Fmt.Print.lockAndLbf, Musl.Fmt.Print.stateWord .pointer, Musl.Fmt.Print.popWord .pointer,
      Musl.Fmt.Print.conversionWord .pointer],
      Musl.Fmt.Print.TableAt c.mem tbl [Musl.Fmt.Print.scratch c, Musl.Fmt.Print.output c] := by
    intro tbl hTbl
    have hBase := Prompt.tablesOfImage hRoC tbl hTbl
    have hInRo : Within (tbl.addr, tbl.size) (0x413000, 0x2de8) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hTbl
      rcases hTbl with rfl | rfl | rfl | rfl <;> (unfold Within; decide +kernel)
    have hTblHi : tbl.addr.toNat + tbl.size ≤ 0x419000 := Nat.le_trans hInRo.2 (by decide)
    refine ⟨hBase.readable, hBase.load, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hWinC.injective.apart hBase.readable.1 (by rw [hScrNat, hScrLen]; omega)
        (.inl (by dsimp only; rw [hScrNat]; omega))
    · exact hWinC.injective.apart hBase.readable.1 (Nat.le_trans hOutSub.2 hScrAcc.1.1)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hOutSub
          (allocApartStatic_enc p inv hScrOwned hTblHi (.inr hInRo)).symm)
  refine ⟨hRet, hStackRoom, hAlign,
    by change w[22].get 1 = 0; rw [args.kept.get 22 (by decide) (by decide)]; exact hDf,
    by change (word w 0).setWidth 8 = 0; rw [args.zero]; rfl,
    by change (Musl.Fmt.Print.payload c).length < 2147483647; omega, hDstReg, ?_, ?_,
    by rw [hFirstPtr]; exact hInputAlloc a ha (t.ptr m a) rfl,
    fun _ => by rw [hSecondPtr]; exact hInputAlloc b hb (t.ptr m b) rfl,
    hTables⟩
  · exact hWinC.injective.apart (Nat.le_trans hOutSub.2 hScrAcc.1.1) (by rw [hScrNat]; unfold Musl.Fmt.sprintfFrame; omega)
      (NumDisjoint.within hOutSub ⟨Nat.le_refl _, Nat.le_refl _⟩
        (allocApartStack_enc p inv hScrOwned (by rw [hScrNat]; omega) (by rw [hScrNat]; unfold Musl.Fmt.sprintfFrame; omega)))
  · have hFmtPtr : word c.args 6 = 0x41309b := args.format
    rw [hFmtPtr]
    have hFmtEq : c.format = Musl.Stdio.Formats.StringFormat.pair := rfl
    have hInRo : Within (0x41309b, (Musl.Stdio.Formats.StringFormat.pair.template).length + 1) (0x413000, 0x2de8) := by
      unfold Within; decide +kernel
    have hFmtHi : (0x41309b : Ptr).toNat + ((Musl.Stdio.Formats.StringFormat.pair.template).length + 1) ≤ 0x419000 :=
      Nat.le_trans hInRo.2 (by decide)
    change Musl.Fmt.Print.InputString c 0x41309b Musl.Stdio.Formats.StringFormat.pair.template
    refine ⟨pairFormatCString hRoC,
      hWinC.injective.apart (Nat.le_trans hFmtHi (by decide)) (by rw [hScrNat, hScrLen]; omega)
        (.inl (by dsimp only; rw [hScrNat]; omega)),
      hWinC.injective.apart (Nat.le_trans hFmtHi (by decide)) (Nat.le_trans hOutSub.2 hScrAcc.1.1)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hOutSub
          (allocApartStatic_enc p inv hScrOwned hFmtHi (.inr hInRo)).symm)⟩

/-! ### `MergeArea` and `InputLayout.Room` -/

private theorem bsearchWrites_band {entry : KernelState} {m : KernelData}
    (win : Llama2c.Calls.Window m (mainBase entry + 968) 32712 56) :
    let sp := (mainBase entry + 968) - BitVec.ofNat 64 3448
    ∀ r ∈ bsearchWrites sp,
      (mainBase entry + 968).toNat - 3536 ≤ r.1.toNat ∧
      r.1.toNat + r.2 ≤ (mainBase entry + 968).toNat - 3456 := by
  intro sp r hr
  have hLow := win.low
  have hP : sp - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3456 := by
    dsimp only [sp]; exact bv_sub_sub_lit _ 3448 8
  unfold bsearchWrites at hr; rw [hP] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (dsimp only; rw [bv_sub_sub_lit, win.at_ (by decide)]; simp only [BitVec.reduceToNat, Nat.reduceAdd]; exact ⟨by omega, by omega⟩)
    | (dsimp only; rw [bv_sub_sub_lit, bv_sub_sub_lit, win.at_ (by decide)]; simp only [BitVec.reduceToNat, Nat.reduceAdd]; exact ⟨by omega, by omega⟩)

private theorem searchStackWrites_band {entry : KernelState} {m : KernelData}
    (win : Llama2c.Calls.Window m (mainBase entry + 968) 32712 56) (site : SearchSite) :
    let sp := (mainBase entry + 968) - BitVec.ofNat 64 3448
    ∀ r ∈ site.stackWrites sp,
      (mainBase entry + 968).toNat - 3536 ≤ r.1.toNat ∧
      r.1.toNat + r.2 ≤ (mainBase entry + 968).toNat - 3416 ∧
      NumDisjoint ((mainBase entry + 968) - BitVec.ofNat 64 3444, 4) r ∧
      NumDisjoint ((mainBase entry + 968) - BitVec.ofNat 64 3436, 4) r := by
  intro sp r hr
  have hLow := win.low
  have h16 : (sp + 16).toNat = (mainBase entry + 968).toNat - 3432 := by
    dsimp only [sp]; rw [bv_sub_add_lit _ 3448 16 (by decide)]; exact win.at_ (by decide)
  have h24 : (sp + 24).toNat = (mainBase entry + 968).toNat - 3424 := by
    dsimp only [sp]; rw [bv_sub_add_lit _ 3448 24 (by decide)]; exact win.at_ (by decide)
  have hM8 : (sp - 8).toNat = (mainBase entry + 968).toNat - 3456 := by
    dsimp only [sp]; rw [bv_sub_sub_lit _ 3448 8]; exact win.at_ (by decide)
  have h444 : ((mainBase entry + 968) - BitVec.ofNat 64 3444).toNat = (mainBase entry + 968).toNat - 3444 :=
    win.at_ (by decide)
  have h436 : ((mainBase entry + 968) - BitVec.ofNat 64 3436).toNat = (mainBase entry + 968).toNat - 3436 :=
    win.at_ (by decide)
  unfold SearchSite.stackWrites at hr
  rcases List.mem_append.mp hr with hPre | hBs
  · rcases List.mem_append.mp hPre with hLoc | hRet
    · cases site <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hLoc
      all_goals rcases hLoc with rfl | rfl
      all_goals first
        | exact ⟨by dsimp only; omega, by dsimp only; omega, .inl (by dsimp only; omega), .inl (by dsimp only; omega)⟩
    · obtain rfl := List.mem_singleton.mp hRet
      exact ⟨by dsimp only; omega, by dsimp only; omega, .inr (by dsimp only; omega), .inr (by dsimp only; omega)⟩
  · have hB := bsearchWrites_band win r hBs
    exact ⟨hB.1, by omega, .inr (by dsimp only; omega), .inr (by dsimp only; omega)⟩

private theorem mergeWrites_pure {entry : KernelState} {m : KernelData} {tokens scratch : BitVec 64}
    (win : Llama2c.Calls.Window m (mainBase entry + 968) 32712 56) (hTokNz : tokens ≠ 0) (hScrNz : scratch ≠ 0)
    (g : InputLayout)
    (hSp : g.sp = (mainBase entry + 968) - BitVec.ofNat 64 3448)
    (hBuf : g.buf = scratch) (hArr : g.array = tokens)
    (hNum : g.num = Alloc.sp (chatCaller entry) + 92) :
    ∀ w ∈ g.mergeWrites, EncodePureWrite entry tokens scratch w := by
  intro w hw
  have hLow := win.low
  unfold InputLayout.mergeWrites InputLayout.passWrites InputLayout.probeWrites InputLayout.scoreWrites emitWrites at hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (((rfl | rfl | rfl) | hBs) | (rfl | rfl)) | (rfl | rfl)
  · left; dsimp only; rw [hSp, bv_sub_sub_lit, win.at_ (by decide)]; simp only [BitVec.reduceToNat, Nat.reduceAdd]; exact ⟨by omega, by omega⟩
  · right; right; right; rw [hBuf]; exact ⟨hScrNz, ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  · left; dsimp only; rw [hSp, bv_sub_sub_lit]; unfold Musl.Fmt.sprintfFrame; rw [bv_sub_sub_enc, win.at_ (by decide)]; simp only [BitVec.reduceToNat, Nat.reduceAdd]; exact ⟨by omega, by omega⟩
  · left; have hB := searchStackWrites_band win .merge w (hSp ▸ hBs); exact ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hB.1, Nat.le_trans hB.2.1 (Nat.sub_le_sub_left (by decide) _)⟩
  · left; dsimp only; rw [hSp, bv_sub_add_lit _ 3448 4 (by decide), win.at_ (by decide)]; simp only [BitVec.reduceToNat, Nat.reduceSub]; exact ⟨by omega, by omega⟩
  · left; dsimp only; rw [hSp, bv_sub_add_lit _ 3448 8 (by decide), win.at_ (by decide)]; simp only [BitVec.reduceToNat, Nat.reduceSub]; exact ⟨by omega, by omega⟩
  · right; left; rw [hNum]
  · right; right; left; rw [hArr]; exact ⟨hTokNz, ⟨Nat.le_refl _, Nat.le_refl _⟩⟩

private theorem inputWrites_pure {entry : KernelState} {m : KernelData} {tokens scratch : BitVec 64}
    (win : Llama2c.Calls.Window m (mainBase entry + 968) 32712 56) (hTokNz : tokens ≠ 0) (hScrNz : scratch ≠ 0)
    (g : InputLayout)
    (hSp : g.sp = (mainBase entry + 968) - BitVec.ofNat 64 3448)
    (hBuf : g.buf = scratch) (hArr : g.array = tokens)
    (hNum : g.num = Alloc.sp (chatCaller entry) + 92) :
    ∀ w ∈ g.writes, EncodePureWrite entry tokens scratch w := by
  intro w hw
  have hLow := win.low
  unfold InputLayout.writes InputLayout.collectWrites InputLayout.lookupWrites emitWrites at hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (rfl | hBs) | (rfl | rfl)
  · right; right; right; rw [hBuf]; exact ⟨hScrNz, ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  · left; have hB := searchStackWrites_band win .codepoint w (hSp ▸ hBs); exact ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hB.1, Nat.le_trans hB.2.1 (Nat.sub_le_sub_left (by decide) _)⟩
  · right; left; rw [hNum]
  · right; right; left; rw [hArr]; exact ⟨hTokNz, ⟨Nat.le_refl _, Nat.le_refl _⟩⟩

private theorem mergeWrites_frameSafe {l entry H m tokens scratch}
    (p : ChatPersistent l entry m) (inv : HeapInv (heapEnv l) m H)
    (hTokOwned : (tokens, 4608) ∈ H.allocs) (_hScrNz : scratch ≠ 0) (hScrOwned : (scratch, 57) ∈ H.allocs)
    (g : InputLayout)
    (hSp : g.sp = (mainBase entry + 968) - BitVec.ofNat 64 3448)
    (hBuf : g.buf = scratch) (hArr : g.array = tokens)
    (hNum : g.num = Alloc.sp (chatCaller entry) + 92) :
    ∀ w ∈ g.mergeWrites, w.1.toNat + w.2 ≤ Memory.userLimit ∧
      NumDisjoint ((mainBase entry + 968) - BitVec.ofNat 64 3436, 4) w ∧
      NumDisjoint ((mainBase entry + 968) - BitVec.ofNat 64 3408, 148) w ∧
      NumDisjoint ((mainBase entry + 968) - BitVec.ofNat 64 3256, 2288) w := by
  have hLow := p.window.low; have hHi := p.window.high
  have h436 := p.window.at_ (by decide : 3436 ≤ 32712)
  have h408 := p.window.at_ (by decide : 3408 ≤ 32712)
  have h256 := p.window.at_ (by decide : 3256 ≤ 32712)
  have hCntNat : (Alloc.sp (chatCaller entry) + 92).toNat = (mainBase entry + 968).toNat - 3260 := by
    rw [chatCaller_sp_eq, bv_sub_add_lit _ 3352 92 (by decide)]; exact p.window.at_ (by decide)
  intro w hw
  unfold InputLayout.mergeWrites InputLayout.passWrites InputLayout.probeWrites InputLayout.scoreWrites emitWrites at hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (((rfl | rfl | rfl) | hBs) | (rfl | rfl)) | (rfl | rfl)
  · rw [hSp, bv_sub_sub_lit]; simp only [BitVec.reduceToNat, Nat.reduceAdd]; have h1 := p.window.at_ (by decide : 3456 ≤ 32712)
    exact ⟨by omega, .inr (by dsimp only; omega), .inr (by dsimp only; omega), .inr (by dsimp only; omega)⟩
  · rw [hBuf]
    exact ⟨allocLow_enc inv hScrOwned,
      (allocApartStack_enc p inv hScrOwned (by dsimp only; rw [h436]; omega) (by dsimp only; rw [h436]; omega)).symm,
      (allocApartStack_enc p inv hScrOwned (by dsimp only; rw [h408]; omega) (by dsimp only; rw [h408]; omega)).symm,
      (allocApartStack_enc p inv hScrOwned (by dsimp only; rw [h256]; omega) (by dsimp only; rw [h256]; omega)).symm⟩
  · rw [hSp, bv_sub_sub_lit]; unfold Musl.Fmt.sprintfFrame; rw [bv_sub_sub_enc]; simp only [BitVec.reduceToNat, Nat.reduceAdd]
    have h1 := p.window.at_ (by decide : 4776 ≤ 32712)
    exact ⟨by omega, .inr (by dsimp only; omega), .inr (by dsimp only; omega), .inr (by dsimp only; omega)⟩
  · have hB := searchStackWrites_band p.window .merge w (hSp ▸ hBs)
    exact ⟨by omega, hB.2.2.2, .inr (by dsimp only; omega), .inr (by dsimp only; omega)⟩
  · rw [hSp, bv_sub_add_lit _ 3448 4 (by decide)]; simp only [BitVec.reduceToNat, Nat.reduceSub]; have h1 := p.window.at_ (by decide : 3444 ≤ 32712)
    exact ⟨by omega, .inr (by dsimp only; omega), .inr (by dsimp only; omega), .inr (by dsimp only; omega)⟩
  · rw [hSp, bv_sub_add_lit _ 3448 8 (by decide)]; simp only [BitVec.reduceToNat, Nat.reduceSub]; have h1 := p.window.at_ (by decide : 3440 ≤ 32712)
    exact ⟨by omega, .inr (by dsimp only; omega), .inr (by dsimp only; omega), .inr (by dsimp only; omega)⟩
  · rw [hNum]
    exact ⟨by dsimp only; omega, .inl (by dsimp only; omega), .inl (by dsimp only; omega), .inr (by dsimp only; omega)⟩
  · rw [hArr]
    exact ⟨allocLow_enc inv hTokOwned,
      (allocApartStack_enc p inv hTokOwned (by dsimp only; rw [h436]; omega) (by dsimp only; rw [h436]; omega)).symm,
      (allocApartStack_enc p inv hTokOwned (by dsimp only; rw [h408]; omega) (by dsimp only; rw [h408]; omega)).symm,
      (allocApartStack_enc p inv hTokOwned (by dsimp only; rw [h256]; omega) (by dsimp only; rw [h256]; omega)).symm⟩

/-! ### Preserving `Sorted`, `Records`, `MainHeapApartFrom`, and `StackApart` across pure writes -/

private theorem sortedOfPureWrites {l entry H m k} {need : Nat} {tokens scratch sorted : BitVec 64}
    {t : Llama2c.BuildTokenizer.Tables} {src : Nat → Nat} {W : List Range}
    (p : ChatPersistent l entry m) (ex : ChatEncodeExtras l entry m H need)
    (hTokSlot : memLoad m (Alloc.sp (chatCaller entry) + 8) 64 = tokens)
    (hTokOwned : (tokens, 4608) ∈ H.allocs)
    (hScrOwned : scratch ≠ 0 → (scratch, 57) ∈ H.allocs)
    (hScrApart : scratch ≠ 0 → MainHeapApartFrom entry m t sorted scratch)
    (hVoc : memLoad m (mainBase entry + 368) 64 = t.vocab)
    (hSco : memLoad m (mainBase entry + 376) 64 = t.scores)
    (hSortedSlot : memLoad m (mainBase entry + 384) 64 = sorted)
    (hSortedNz : sorted ≠ 0)
    (fr : KeptBytes m k W)
    (hW : ∀ w ∈ W, EncodePureWrite entry tokens scratch w)
    (hSorted : Sorted m sorted src)
    (hPtrs : ∀ i < 32000, memLoad m (SortTree.cell sorted i) 64 = t.ptr m (src i)) :
    Sorted k sorted src ∧
      (∀ i < 32000, memLoad k (SortTree.cell sorted i) 64 = t.ptr k (src i)) ∧
      (∀ j < 32000, t.ptr k j = t.ptr m j) ∧
      memLoad k (mainBase entry + 368) 64 = t.vocab ∧
      memLoad k (mainBase entry + 376) 64 = t.scores ∧
      memLoad k (mainBase entry + 384) 64 = sorted ∧
      memLoad k (mainBase entry + 392) 32 = 32000 ∧
      Llama2c.BuildTokenizer.Records t H k 32000 ∧
      (∀ p', MainHeapApartFrom entry m t sorted p' → MainHeapApartFrom entry k t sorted p') := by
  have hInv := ex.mainHeap.inv
  have hLow := p.window.low; have hHi := p.window.high
  obtain ⟨t0, s0, ht01, ht02, ht03, ht04, ht0Rec, ht0Idx, _, ht0Tok⟩ := ex.mainHeap.tokenizer
  have hVocEq : t0.vocab = t.vocab := ht01.symm.trans hVoc
  have hScoEq : t0.scores = t.scores := ht02.symm.trans hSco
  have hS0Eq : s0 = sorted := ht03.symm.trans hSortedSlot
  have hSortedOwned : (sorted, 512000) ∈ H.allocs := (hS0Eq ▸ ht0Idx).resolve_left hSortedNz
  have hTokSep := ht0Tok.2 (hTokSlot ▸ alloc_ne_zero_enc hInv hTokOwned)
  have hFacts := fun w hw => encodePureWrite_facts p hInv (fun _ => hTokOwned) hScrOwned (hW w hw)
  have hCntNat : (Alloc.sp (chatCaller entry) + 92).toNat = (mainBase entry + 968).toNat - 3260 := by
    rw [chatCaller_sp_eq, bv_sub_add_lit _ 3352 92 (by decide)]; exact p.window.at_ (by decide)
  have hMainLoad {off bits : Nat} (hFit : off + bits / 8 ≤ 968) :
      memLoad k (mainBase entry + BitVec.ofNat 64 off) bits =
      memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := by
    have hEq : mainBase entry + BitVec.ofNat 64 off = (mainBase entry + 968) - BitVec.ofNat 64 (968 - off) := by
      rw [← bv_sub_add_enc _ 968 off (by omega), bv_sub_968_eq]
    have hNat : (mainBase entry + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - (968 - off) := by
      rw [hEq]; exact p.window.at_ (by omega)
    apply fr.load_disj p.window.injective (by omega)
    intro w hw
    exact ⟨(hFacts w hw).1.1, (hFacts w hw).2.2.1 _ ⟨by dsimp only; omega, by dsimp only; omega⟩ (.inr (by dsimp only; omega))⟩
  have hAllocLoad {a : Range} (ha : a ∈ H.allocs) (hNeTok : a ≠ (tokens, 4608))
      (hNeScr : scratch ≠ 0 → a ≠ (scratch, 57)) {off bits : Nat} (hFit : off + bits / 8 ≤ a.2) :
      memLoad k (a.1 + BitVec.ofNat 64 off) bits = memLoad m (a.1 + BitVec.ofNat 64 off) bits := by
    apply memLoad_congr; intro i hi
    have hLim := allocLow_enc hInv ha
    have aEq := toNat_add_ofNat hLim (by omega : off + i < a.2)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply fr.bytes _ (by omega)
    intro w hw
    have hSub : Within (a.1 + BitVec.ofNat 64 (off + i), 1) a := by unfold Within; dsimp only; rw [aEq]; omega
    exact p.window.injective.apart (by omega) (hFacts w hw).1.1
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ ((hFacts w hw).2.2.2 a ha (fun _ => hNeTok) hNeScr))
  have hVocOwned : (t.vocab, 256000) ∈ H.allocs := hVocEq ▸ ht0Rec.vocab
  have hScoOwned : (t.scores, 128000) ∈ H.allocs := hScoEq ▸ ht0Rec.scores
  have hVocNeTok : (t.vocab, 256000) ≠ (tokens, 4608) := fun h => hTokSep.1 (hTokSlot ▸ (hVocEq ▸ congrArg Prod.fst h).symm)
  have hScoNeTok : (t.scores, 128000) ≠ (tokens, 4608) := fun h => hTokSep.2.1 (hTokSlot ▸ (hScoEq ▸ congrArg Prod.fst h).symm)
  have hVocNeScr : scratch ≠ 0 → (t.vocab, 256000) ≠ (scratch, 57) := fun hnz h => (hScrApart hnz).2.1 (congrArg Prod.fst h)
  have hScoNeScr : scratch ≠ 0 → (t.scores, 128000) ≠ (scratch, 57) := fun hnz h => (hScrApart hnz).2.2.1 (congrArg Prod.fst h)
  have hSNeTok : (sorted, 512000) ≠ (tokens, 4608) := fun h => hTokSep.2.2.1 (hTokSlot ▸ (hS0Eq ▸ congrArg Prod.fst h).symm)
  have hSNeScr : scratch ≠ 0 → (sorted, 512000) ≠ (scratch, 57) := fun hnz h => (hScrApart hnz).2.2.2.1 hSortedNz (congrArg Prod.fst h)
  have hPtrEq : ∀ j < 32000, t.ptr k j = t.ptr m j := fun j hj => by
    unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell
    exact hAllocLoad hVocOwned hVocNeTok hVocNeScr (by omega)
  have hCellPtr : ∀ i < 32000, memLoad k (SortTree.cell sorted i) 64 = memLoad m (SortTree.cell sorted i) 64 := fun i hi => by
    unfold SortTree.cell; exact hAllocLoad hSortedOwned hSNeTok hSNeScr (by omega)
  have hCellId : ∀ i < 32000, memLoad k (SortTree.cell sorted i + 8) 32 = memLoad m (SortTree.cell sorted i + 8) 32 := fun i hi => by
    have hEq : SortTree.cell sorted i + 8 = sorted + BitVec.ofNat 64 (16 * i + 8) := by
      unfold SortTree.cell; rw [BitVec.ofNat_add]; bv_omega
    rw [hEq]; exact hAllocLoad hSortedOwned hSNeTok hSNeScr (by omega)
  have hT0PtrEq : ∀ j < 32000, t0.ptr m j = t.ptr m j := fun j _ => by
    unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell; rw [hVocEq]
  have hRecK : Llama2c.BuildTokenizer.Records t H k 32000 := by
    refine ⟨ht0Rec.bound, hVocOwned, hScoOwned, ?_, fun i hi j hj ne => by
      rw [hPtrEq i hi, hPtrEq j hj, ← hT0PtrEq i hi, ← hT0PtrEq j hj]; exact ht0Rec.distinct i hi j hj ne⟩
    intro i hi
    have e := ht0Rec.entries i hi
    have hPOwned : (t.ptr m i, (Calls.Tokenizer.piece i).length + 1) ∈ H.allocs := hT0PtrEq i hi ▸ e.owned
    have hPNeTok : (t.ptr m i, (Calls.Tokenizer.piece i).length + 1) ≠ (tokens, 4608) :=
      fun h => hTokSep.2.2.2.1 i hi (hTokSlot ▸ ((hT0PtrEq i hi).trans (congrArg Prod.fst h)).symm)
    have hPNeScr : scratch ≠ 0 → (t.ptr m i, (Calls.Tokenizer.piece i).length + 1) ≠ (scratch, 57) :=
      fun hnz h => (hScrApart hnz).2.2.2.2.1 i hi (congrArg Prod.fst h)
    have hScoI : memLoad k (t.score i) 32 = memLoad m (t.score i) 32 := by
      unfold Llama2c.BuildTokenizer.Tables.score; exact hAllocLoad hScoOwned hScoNeTok hScoNeScr (by omega)
    have hScoEqI : t.score i = t0.score i := by unfold Llama2c.BuildTokenizer.Tables.score; rw [hScoEq]
    refine ⟨(hPtrEq i hi).symm ▸ hPOwned, ?_, hScoI.trans (hScoEqI ▸ e.score)⟩
    rw [hPtrEq i hi]
    have hStr0 := hT0PtrEq i hi ▸ e.string
    refine ⟨hStr0.1, fr.readable hStr0.2.1, ?_⟩
    intro b hb
    have hBLt : b < (Calls.Tokenizer.piece i).length + 1 := by simpa using hb
    exact (hAllocLoad hPOwned hPNeTok hPNeScr (by omega)).trans (hStr0.2.2 b hb)
  have hSortedK : Sorted k sorted src := by
    refine ⟨fr.readable hSorted.read, ?_, fun i hi => (hCellId i hi).trans (hSorted.id i hi),
      hSorted.inside, hSorted.covers, hSorted.order⟩
    intro i hi
    have hInside := hSorted.inside i hi
    have hOld := hSorted.entry i hi
    have hCellEq : memLoad k (SortTree.cell sorted i) 64 = t.ptr k (src i) := by
      rw [hPtrEq (src i) hInside]; exact (hCellPtr i hi).trans (hPtrs i hi)
    refine ⟨fr.readable hOld.1, ?_⟩
    rw [hCellEq]; exact (hRecK.entries (src i) hInside).string
  have hTrEq : ∀ i < 26, Main.Cleanup.transformerField k (mainBase entry + 80) i =
      Main.Cleanup.transformerField m (mainBase entry + 80) i := by
    intro i hi
    unfold Main.Cleanup.transformerField
    let off : Nat := if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)
    change memLoad k (mainBase entry + 80 + BitVec.ofNat 64 off) 64 =
      memLoad m (mainBase entry + 80 + BitVec.ofNat 64 off) 64
    have hAdd : mainBase entry + 80 + BitVec.ofNat 64 off = mainBase entry + BitVec.ofNat 64 (80 + off) := by
      change mainBase entry + BitVec.ofNat 64 80 + BitVec.ofNat 64 off = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hAdd]; exact hMainLoad (bits := 64) (transformerField_off_le_er hi)
  have hTokSlotK : memLoad k (Alloc.sp (chatCaller entry) + 8) 64 = memLoad m (Alloc.sp (chatCaller entry) + 8) 64 := by
    have hNat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 := by
      rw [chatCaller_sp_eq, bv_sub_add_lit _ 3352 8 (by decide)]; exact p.window.at_ (by decide)
    apply fr.load_disj p.window.injective (by omega)
    intro w hw; exact ⟨(hFacts w hw).1.1, (hFacts w hw).2.2.1 _ ⟨by dsimp only; omega, by dsimp only; omega⟩ (.inl (by dsimp only; omega))⟩
  have hSamK : memLoad k (mainBase entry + 56) 64 = memLoad m (mainBase entry + 56) 64 :=
    hMainLoad (off := 56) (bits := 64) (by decide)
  exact ⟨hSortedK, fun i hi => by rw [hPtrEq (src i) (hSorted.inside i hi)]; exact (hCellPtr i hi).trans (hPtrs i hi),
    hPtrEq,
    (hMainLoad (off := 368) (bits := 64) (by decide)).trans hVoc,
    (hMainLoad (off := 376) (bits := 64) (by decide)).trans hSco,
    (hMainLoad (off := 384) (bits := 64) (by decide)).trans hSortedSlot,
    (hMainLoad (off := 392) (bits := 32) (by decide)).trans ht04,
    hRecK,
    fun p' hAp => ⟨fun i hi => by rw [hTrEq i hi]; exact hAp.1 i hi, hAp.2.1, hAp.2.2.1, hAp.2.2.2.1,
      fun j hj => by rw [hPtrEq j hj]; exact hAp.2.2.2.2.1 j hj,
      by rw [hTokSlotK]; exact hAp.2.2.2.2.2.1,
      by rw [hSamK]; exact hAp.2.2.2.2.2.2⟩⟩

private theorem mainHeapApartFrom_of_malloc {l entry m m' H} {p : BitVec 64}
    (mh : MainHeapState l entry m H)
    (hKeepBand : BytesKept m m' [((mainBase entry + 968) - BitVec.ofNat 64 3448, 3504)])
    (hKeepA : BytesKept m m' H.allocs)
    (hFresh : ∀ a ∈ H.allocs, a.1 ≠ p) :
    ∀ (t : Llama2c.BuildTokenizer.Tables) (sorted : BitVec 64),
      memLoad m' (mainBase entry + 368) 64 = t.vocab →
      memLoad m' (mainBase entry + 376) 64 = t.scores →
      memLoad m' (mainBase entry + 384) 64 = sorted →
      MainHeapApartFrom entry m' t sorted p := by
  have hMemB : ((mainBase entry + 968) - BitVec.ofNat 64 3448, 3504) ∈
      [((mainBase entry + 968) - BitVec.ofNat 64 3448, 3504)] := List.mem_cons_self
  have mainLoad {off bits : Nat} (hFit : off + bits / 8 ≤ 976) :
      memLoad m' (mainBase entry + BitVec.ofNat 64 off) bits =
      memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := by
    have hEq : mainBase entry + BitVec.ofNat 64 off =
        (mainBase entry + 968) - BitVec.ofNat 64 3448 + BitVec.ofNat 64 (2480 + off) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, bv_sub_add_3448_2480]
    exact memLoad_of_bytesKept_sub_enc hKeepBand hMemB hEq (by omega)
  have hTrEq : ∀ i < 26, Main.Cleanup.transformerField m' (mainBase entry + 80) i =
      Main.Cleanup.transformerField m (mainBase entry + 80) i := by
    intro i hi
    unfold Main.Cleanup.transformerField
    let off : Nat := if i < 2 then 32 + 8 * i else if i < 9 then 48 + 8 * i else if i = 9 then 128 else 136 + 8 * (i - 10)
    change memLoad m' (mainBase entry + 80 + BitVec.ofNat 64 off) 64 =
      memLoad m (mainBase entry + 80 + BitVec.ofNat 64 off) 64
    have hAdd : mainBase entry + 80 + BitVec.ofNat 64 off = mainBase entry + BitVec.ofNat 64 (80 + off) := by
      change mainBase entry + BitVec.ofNat 64 80 + BitVec.ofNat 64 off = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hAdd]; exact mainLoad (bits := 64) (Nat.le_trans (transformerField_off_le_er hi) (by decide))
  have hTokEq : memLoad m' (Alloc.sp (chatCaller entry) + 8) 64 = memLoad m (Alloc.sp (chatCaller entry) + 8) 64 := by
    have hEq : Alloc.sp (chatCaller entry) + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3448 + BitVec.ofNat 64 104 := by
      rw [chatCaller_sp_eq, bv_sub_add_lit _ 3352 8 (by decide), bv_sub_add_enc _ 3448 104 (by decide)]; rfl
    exact memLoad_of_bytesKept_sub_enc hKeepBand hMemB hEq (by decide)
  have hSamEq : memLoad m' (mainBase entry + 56) 64 = memLoad m (mainBase entry + 56) 64 :=
    mainLoad (off := 56) (bits := 64) (by decide)
  obtain ⟨t0, s0, ht01, ht02, ht03, _, ht0Rec, ht0Idx, _, ht0Tok⟩ := mh.tokenizer
  intro t sorted hVoc hSco hIdx
  have hVocEq : t0.vocab = t.vocab := ht01.symm.trans ((mainLoad (off := 368) (bits := 64) (by decide)).symm.trans hVoc)
  have hScoEq : t0.scores = t.scores := ht02.symm.trans ((mainLoad (off := 376) (bits := 64) (by decide)).symm.trans hSco)
  have hIdxEq : s0 = sorted := ht03.symm.trans ((mainLoad (off := 384) (bits := 64) (by decide)).symm.trans hIdx)
  have hPtrEq : ∀ j < 32000, t.ptr m' j = t0.ptr m j := fun j hj => by
    unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell; rw [← hVocEq]
    exact memLoad_of_bytesKept_sub_enc hKeepA ht0Rec.vocab rfl (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hnz
    rw [hTrEq i hi] at hnz ⊢
    rcases mh.owns i hi with h0 | ⟨n, hIn⟩
    · exact (hnz h0).elim
    · exact hFresh _ hIn
  · exact hFresh (t.vocab, 256000) (hVocEq ▸ ht0Rec.vocab)
  · exact hFresh (t.scores, 128000) (hScoEq ▸ ht0Rec.scores)
  · intro hnz; exact hFresh (sorted, 512000) (hIdxEq ▸ ht0Idx.resolve_left (hIdxEq.symm ▸ hnz))
  · intro j hj; rw [hPtrEq j hj]; exact hFresh _ (ht0Rec.entries j hj).owned
  · intro hnz; rw [hTokEq] at hnz ⊢; exact hFresh _ (ht0Tok.1.resolve_left hnz)
  · intro hnz; rw [hSamEq] at hnz ⊢; exact hFresh _ (mh.sampler.1.resolve_left hnz)

private theorem stackApart_empty {l entry m} (p : ChatPersistent l entry m) :
    StackApart m [] [(Alloc.sp (chatCaller entry) - 8, 8)] := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSp8 : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [chatCaller_sp_eq, bv_sub_sub_lit]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  refine ⟨?_, ?_⟩
  · intro r hr w hw
    obtain rfl := List.mem_singleton.mp hw
    have hAll : ∀ q ∈ Refill.globalWords, q.1.toNat + q.2 / 8 ≤ 0x419000 := by decide +kernel
    have hR := hAll r hr
    exact p.window.injective.apart (Nat.le_trans hR (by decide)) (by dsimp only; omega)
      (.inl (by dsimp only; omega))
  · intro ptr hPtr w hw
    obtain rfl := List.mem_singleton.mp hw
    have hPtrHi : ptr.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by
      rcases hPtr with rfl | rfl | rfl | ⟨_, h, _⟩
      · decide
      · decide
      · decide
      · exact nomatch h
    exact p.window.injective.apart (Nat.le_trans hPtrHi (by decide)) (by dsimp only; omega)
      (.inl (by dsimp only; omega))

private theorem seedWrites_pure {l entry H m tokens scratch}
    (p : ChatPersistent l entry m) (inv : HeapInv (heapEnv l) m H)
    (hTokOwned : (tokens, 4608) ∈ H.allocs) :
    ∀ w ∈ seedWrites ((mainBase entry + 968) - BitVec.ofNat 64 3448) tokens (Alloc.sp (chatCaller entry) + 92),
      EncodePureWrite entry tokens scratch w := by
  intro w hw
  have hTokNz := alloc_ne_zero_enc inv hTokOwned
  have hTokLim := allocLow_enc inv hTokOwned
  have hT4 : (tokens + 4).toNat = tokens.toNat + 4 := toNat_add_ofNat hTokLim (by decide : 4 < 4608)
  unfold seedWrites at hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ((rfl | rfl) | hBs) | (rfl | rfl)
  · right; left; rfl
  · right; right; left; exact ⟨hTokNz, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩
  · left; have hB := searchStackWrites_band p.window .dummy w hBs
    exact ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hB.1, Nat.le_trans hB.2.1 (Nat.sub_le_sub_left (by decide) _)⟩
  · right; left; rfl
  · right; right; left; exact ⟨hTokNz, by unfold Within; dsimp only; rw [hT4]; omega⟩

private theorem seedWrites_frameSafe {l entry H m tokens}
    (p : ChatPersistent l entry m) (inv : HeapInv (heapEnv l) m H)
    (hTokOwned : (tokens, 4608) ∈ H.allocs) :
    ∀ w ∈ seedWrites ((mainBase entry + 968) - BitVec.ofNat 64 3448) tokens (Alloc.sp (chatCaller entry) + 92),
      w.1.toNat + w.2 ≤ Memory.userLimit ∧
      NumDisjoint ((mainBase entry + 968) - BitVec.ofNat 64 3436, 4) w ∧
      NumDisjoint ((mainBase entry + 968) - BitVec.ofNat 64 3408, 148) w ∧
      NumDisjoint ((mainBase entry + 968) - BitVec.ofNat 64 3256, 2288) w := by
  have hLow := p.window.low; have hHi := p.window.high
  have h436 := p.window.at_ (by decide : 3436 ≤ 32712)
  have h408 := p.window.at_ (by decide : 3408 ≤ 32712)
  have h256 := p.window.at_ (by decide : 3256 ≤ 32712)
  have hCntNat : (Alloc.sp (chatCaller entry) + 92).toNat = (mainBase entry + 968).toNat - 3260 := by
    rw [chatCaller_sp_eq, bv_sub_add_lit _ 3352 92 (by decide)]; exact p.window.at_ (by decide)
  have hTokLim := allocLow_enc inv hTokOwned
  have hT4 : (tokens + 4).toNat = tokens.toNat + 4 := toNat_add_ofNat hTokLim (by decide : 4 < 4608)
  intro w hw
  unfold seedWrites at hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ((rfl | rfl) | hBs) | (rfl | rfl)
  · exact ⟨by dsimp only; omega, .inl (by dsimp only; omega), .inl (by dsimp only; omega), .inr (by dsimp only; omega)⟩
  · have hSub : Within (tokens, 4) (tokens, 4608) := ⟨Nat.le_refl _, by dsimp only; omega⟩
    exact ⟨Nat.le_trans hSub.2 hTokLim,
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ (allocApartStack_enc p inv hTokOwned (by dsimp only; rw [h436]; omega) (by dsimp only; rw [h436]; omega))).symm,
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ (allocApartStack_enc p inv hTokOwned (by dsimp only; rw [h408]; omega) (by dsimp only; rw [h408]; omega))).symm,
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ (allocApartStack_enc p inv hTokOwned (by dsimp only; rw [h256]; omega) (by dsimp only; rw [h256]; omega))).symm⟩
  · have hB := searchStackWrites_band p.window .dummy w hBs
    exact ⟨by omega, hB.2.2.2, .inr (by dsimp only; omega), .inr (by dsimp only; omega)⟩
  · exact ⟨by dsimp only; omega, .inl (by dsimp only; omega), .inl (by dsimp only; omega), .inr (by dsimp only; omega)⟩
  · have hSub : Within (tokens + 4, 4) (tokens, 4608) := by unfold Within; dsimp only; rw [hT4]; omega
    exact ⟨Nat.le_trans hSub.2 hTokLim,
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ (allocApartStack_enc p inv hTokOwned (by dsimp only; rw [h436]; omega) (by dsimp only; rw [h436]; omega))).symm,
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ (allocApartStack_enc p inv hTokOwned (by dsimp only; rw [h408]; omega) (by dsimp only; rw [h408]; omega))).symm,
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ (allocApartStack_enc p inv hTokOwned (by dsimp only; rw [h256]; omega) (by dsimp only; rw [h256]; omega))).symm⟩

private theorem v5CallerFrame_of_free {l entry H m pipePhase}
    {a : Public.Activation} {tokens : BitVec 64} {s : Prompt.Site} {pos remNeed : Nat}
    {vCaller : Regs} {mBefore mPre : KernelData} {bytes user : List UInt8}
    {outer : Call}
    (hAct : a.caller = chatCaller entry ∧ a.launch = l ∧ a.tid = l.tid ∧
      a.env = heapEnv l ∧ a.files = [] ∧ a.tp = 0x418078)
    (hUserFit : user.length < 512)
    (hPersEq : a.persistent = ChatPersistent l entry)
    (hSaved : EncodeFrameSaved entry outer tokens bytes user mPre)
    (hKept : BytesKept mPre m (encodeFreeKeep entry))
    (p' : ChatPersistent l entry m)
    (stdio' : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input' : ChatInputAt l { l.initial with external := m } pipePhase)
    (task' : CallsTaskEntry m l.tid)
    (hSpent' : Loop.pipeSpent l m ≤ Loop.pipeSpent l outer.mem)
    (hHeapFacts' : a.heapFacts m H)
    (hDataRoom' : Mallocng.DataRoom m H remNeed)
    (hSortedNz' : memLoad m (word (chatCaller entry).args 6 + 16) 64 ≠ 0) :
    let pc : ChatCall := ⟨l, a.loop tokens, outer, s, vCaller, mBefore, bytes, pos, Public.history, a.persistent, remNeed⟩
    CallerFrame pc m H pipePhase m user := by
  intro pc
  have hMemBand : ((mainBase entry + 968) - BitVec.ofNat 64 3352, 3408) ∈ encodeFreeKeep entry :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have spLoad {off bits : Nat} (hFit : off + bits / 8 ≤ 2384) :
      memLoad m (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
      memLoad mPre (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
    rw [chatCaller_sp_eq]
    exact memLoad_of_bytesKept_sub_enc hKept hMemBand rfl (by omega)
  have hSaves' : Output.Epilogue.Saved (chatCaller entry) m := by
    refine ⟨fun i => (spLoad (off := 2328 + 8 * i.val) (bits := 64) (by have := i.isLt; omega)).trans (hSaved.saves.bank i), ?_⟩
    have hRspEq : (chatCaller entry).rsp = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 2376 :=
      caller_rsp_eq_sp_2376 (chatCaller entry)
    rw [hRspEq]
    exact (spLoad (off := 2376) (bits := 64) (by decide)).trans (hRspEq ▸ hSaved.saves.ret)
  have hUser' : CString m (Alloc.sp (chatCaller entry) + 656) user := by
    have hEq656 : Alloc.sp (chatCaller entry) + 656 = (mainBase entry + 968) - BitVec.ofNat 64 2696 := by
      rw [chatCaller_sp_eq]; exact bv_sub_add_lit _ 3352 656 (by decide)
    refine ⟨hSaved.userText.1, by rw [hEq656]; exact p'.window.readAt (by decide) (by omega), ?_⟩
    intro i hi
    have hILt : i < user.length + 1 := by simpa using hi
    have hAddr : Alloc.sp (chatCaller entry) + 656 + BitVec.ofNat 64 i =
        Alloc.sp (chatCaller entry) + BitVec.ofNat 64 (656 + i) := by
      change Alloc.sp (chatCaller entry) + BitVec.ofNat 64 656 + BitVec.ofNat 64 i = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hAddr]
    exact (spLoad (off := 656 + i) (bits := 8) (by omega)).trans (by rw [← hAddr]; exact hSaved.userText.2.2 i hi)
  have hLoopCaller : pc.loop.caller = chatCaller entry := hAct.1
  have hLoopFiles : pc.loop.files = [] := hAct.2.2.2.2.1
  have hLoopTid : pc.loop.tid = l.tid := hAct.2.2.1
  have hRoom : Musl.Fmt.Region m (Alloc.sp (chatCaller entry) - 8) 2392 := by
    have hEq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
      rw [chatCaller_sp_eq, bv_sub_sub_lit]; rfl
    rw [hEq]
    exact ⟨p'.window.readAt (by decide) (by decide), p'.window.writeAt (by decide) (by decide),
      fun x y _ _ => p'.window.injective x y trivial trivial⟩
  have hPrintfRoom : Musl.Fmt.Region m (Alloc.sp (chatCaller entry) - 232) 232 := by
    have hEq : Alloc.sp (chatCaller entry) - 232 = (mainBase entry + 968) - BitVec.ofNat 64 3584 := by
      rw [chatCaller_sp_eq, bv_sub_sub_lit]; rfl
    rw [hEq]
    exact ⟨p'.window.readAt (by decide) (by decide), p'.window.writeAt (by decide) (by decide),
      fun x y _ _ => p'.window.injective x y trivial trivial⟩
  refine {
    room := by change Musl.Fmt.Region m (Alloc.sp pc.loop.caller - 8) 2392; rw [hLoopCaller]; exact hRoom
    steps := by change memLoad m (Alloc.sp pc.loop.caller + 44) 32 = 512; rw [hLoopCaller]; exact (spLoad (off := 44) (bits := 32) (by decide)).trans hSaved.steps
    saves := by change Output.Epilogue.Saved pc.loop.caller m; rw [hLoopCaller]; exact hSaves'
    pointers := fun off val hmem => by
      rw [hLoopCaller] at hmem ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact (spLoad (off := 8) (bits := 64) (by decide)).trans hSaved.arr
      · rw [h1, h2]; exact (spLoad (off := 24) (bits := 64) (by decide)).trans hSaved.tr
      · rw [h1, h2]; exact (spLoad (off := 32) (bits := 64) (by decide)).trans hSaved.tok
      · rw [h1, h2]; exact (spLoad (off := 16) (bits := 64) (by decide)).trans hSaved.prevUser
      · rw [h1, h2]; exact (spLoad (off := 48) (bits := 64) (by decide)).trans hSaved.renderedPtr
      · rw [h1, h2]; exact (spLoad (off := 56) (bits := 64) (by decide)).trans hSaved.formatPtr
    timers := ⟨TimersExpired.refl m, (Exists.choose_spec p'.timers).quiet⟩
    userText := by change CString m (Alloc.sp pc.loop.caller + 656) user; rw [hLoopCaller]; exact hUser'
    userFit := hUserFit
    stdio := by change PipeStdioInv l (FileHeap.owns H) pc.loop.files { l.initial with external := m }; rw [hLoopFiles]; exact stdio'
    input := input'
    task := by change CallsTaskEntry m pc.loop.tid; rw [hLoopTid]; exact task'
    printfRoom := by change Musl.Fmt.Region m (Alloc.sp pc.loop.caller - 232) 232; rw [hLoopCaller]; exact hPrintfRoom
    printfApart := by change StackApart m pc.loop.files [(Alloc.sp pc.loop.caller - 8, 8)]; rw [hLoopCaller, hLoopFiles]; exact stackApart_empty p'
    output := hSpent'
    live := by change a.persistent m; rw [hPersEq]; exact p'
    heapFacts := hHeapFacts'
    dataRoom := hDataRoom'
    sortedNonNull := by change memLoad m (word pc.loop.caller.args 6 + 16) 64 ≠ 0; rw [hLoopCaller]; exact hSortedNz'
  }

/-! ### Shared continuation from `b2` (`ScratchAt` → `SeedAt` → `BodyAt` → `ReleaseAt`) -/

private theorem bv_384_of_3352_2768 (x : BitVec 64) :
    x + 384 = (x + 968) - BitVec.ofNat 64 3352 + BitVec.ofNat 64 2768 := by bv_omega

private theorem tokOwned_of_extras {l entry m H need tokens}
    (ex : ChatEncodeExtras l entry m H need)
    (hTokSlot : memLoad m (Alloc.sp (chatCaller entry) + 8) 64 = tokens) :
    tokens ≠ 0 → (tokens, 4608) ∈ H.allocs := fun hnz => by
  obtain ⟨_, _, _, _, _, _, _, _, _, htTok⟩ := ex.mainHeap.tokenizer
  exact (hTokSlot ▸ htTok.1).resolve_left hnz

namespace SelectedEncode

/-- Both malloc sites retain the incoming heap and pass the very heap named in the
    split post to their continuation. -/
noncomputable def mallocCall (l : Launch) (entry : KernelState) (J : HeapState) (d : Call) : HeapCall :=
  ⟨d, heapEnv l, J, 0x418078, encodeMallocKeep entry⟩

def MallocResult (hc : HeapCall) (o : Public.Out) (J : HeapState) : Prop :=
  HeapPost hc o J ∧ BytesKept hc.call.mem o.store hc.H.allocs ∧
    ((word o.values 0 = 0 ∧ J.allocs = hc.H.allocs) ∨
      NewAlloc hc.E o.store hc.H J (word o.values 0) (word hc.call.args 7).toNat)

/-- The encode caller's resources immediately after a malloc RET, at its selected heap. -/
structure MallocFrame (p : ChatCall) (entry : KernelState) (user : List UInt8)
    (phase : ChatInputPhase) (J : HeapState) (need : Nat) (c : Call) : Prop where
  saved : EncodeFrameSaved entry p.outer p.loop.tokens p.bytes user c.mem
  persistent : ChatPersistent p.launch entry c.mem
  extras : ChatEncodeExtras p.launch entry c.mem J need
  stdio : PipeStdioInv p.launch (FileHeap.owns J) [] { p.launch.initial with external := c.mem }
  input : ChatInputAt p.launch { p.launch.initial with external := c.mem } phase
  task : CallsTaskEntry c.mem p.launch.tid
  spent : Loop.pipeSpent p.launch c.mem ≤ Loop.pipeSpent p.launch p.outer.mem

structure Malloc (l : Launch) (entry : KernelState) (J : HeapState) (a : Allocation)
    (c : Call) (after : HeapState → Call → Prop) : Prop where
  room : AllocRoom a c
  heap : ∀ w, AllocArgs a c w →
    let d := a.child c w
    let hc := mallocCall l entry J d
    Llama2c.BuildTokenizer.Build.allocSpec.pre hc w d.mem ∧
      ∀ o K, MallocResult hc o K → after K ⟨o.values,o.store⟩

theorem Malloc.forget {l entry J a c after post} (r : Malloc l entry J a c after)
    (f : ∀ {K out}, after K out → post out) : MallocAt a c post := by
  refine ⟨r.room, fun w args => ⟨_,rfl,(r.heap w args).1,?_⟩⟩
  rintro o rs ⟨_, K, hp, mem⟩
  exact f ((r.heap w args).2 o K ⟨hp,mem⟩)

structure Release (p : ChatCall) (entry : KernelState) (J : HeapState) (ptr : Ptr) (g : InputLayout) (v : Regs) (m : KernelData) : Prop where
  stack : ReleaseRoom p.outer v m
  array : g.array = p.loop.tokens
  count : g.num = Alloc.sp p.loop.caller + 92
  other : p.loop.tokens ≠ word v 12
  heap : ∀ w, ReleaseArgs p.outer v w m →
    let hc : HeapCall := ⟨⟨w,m⟩, p.loop.env, J, 0x418078, encodeFreeKeep entry⟩
    word w 7 = ptr ∧
    (freeSpec replyRule).pre hc w m ∧ (p.loop.tokens, 4608) ∈ hc.H.allocs ∧ FileHeap.Covered hc.keep g.num 4 ∧
    ∀ o H, HeapPost hc o H freeScratch none → H.allocs = hc.H.allocs.filter (·.1 != word hc.call.args 7) →
      BytesKept hc.call.mem o.store H.allocs → ∃ phase epoch user, CallerFrame p o.store H phase epoch user

structure Body (p : ChatCall) (entry : KernelState) (J : HeapState) (ptr : Ptr) (v : Regs) (k : KernelData) (bs : List UInt8) (src : Nat → Nat) : Prop where
  direction : v[22].get 1 = 0
  input : InputRoom (activationLayout v k src)
  merge : MergeArea (activationLayout v k src)
  text : TextApart (activationLayout v k src) k (word v 3) (91 :: bs)
  length : (91 :: bs).length + 2 ≤ 1152
  eos : ∀ m, let g := activationLayout v k src; KeptBytes k m g.mergeWrites → Readable m (g.sp + 12) 1 ∧ memLoad m (g.sp + 12) 8 = 0
  release : ∀ w m ids, MergeState (activationLayout v k src) ids w m → Release p entry J ptr (activationLayout v k src) w m

structure Seed (p : ChatCall) (entry : KernelState) (J : HeapState) (ptr : Ptr) (v : Regs) (m : KernelData) : Prop where
  bosNull : word v 5 = 0 → Writable Img.image.code m (word v 14) 4 ∧ FaultRoom p m ∧
    Loop.pipeSpent p.launch (memStore m (word v 14) (1#32)) ≤ Loop.pipeSpent p.launch p.outer.mem
  start : word v 5 ≠ 0 → ∃ bs src, StartRoom v m bs src ∧ p.bytes = 91 :: bs ∧
    ∀ w k, CalleeSavedKept v w → word w 4 = word v 4 → w[22] = v[22] →
      KeptBytes m k (seedWrites (word v 4) (word v 5) (word v 14)) →
      (word w 12 = 0 → FaultRoom p k) ∧ (word w 12 ≠ 0 → Body p entry J ptr w k bs src)

structure ScratchReturn (p : ChatCall) (entry : KernelState) (J : HeapState) (c : Call) : Prop where
  bos : (word c.args 15).setWidth 8 = 1
  seed : ∀ w, w[12] = ⟨64, word c.args 0⟩ → RegistersKeptBut [12, 19] c.args w → Seed p entry J (word c.args 0) w c.mem

theorem ScratchReturn.forget {p entry J c} (r : ScratchReturn p entry J c) : ScratchReturned p c := by
  refine ⟨r.bos, fun w reg kept => ?_⟩
  obtain ⟨bos, start⟩ := r.seed w reg kept
  refine ⟨bos, fun nz => ?_⟩
  obtain ⟨bs, src, area, eqn, next⟩ := start nz
  refine ⟨bs, src, area, eqn, fun y k saved sp df fr => ?_⟩
  obtain ⟨fault, ok⟩ := next y k saved sp df fr
  refine ⟨fault, fun ptr => ?_⟩
  obtain ⟨dir, input, merge, text, len, eos, finish⟩ := ok ptr
  refine ⟨dir, input, merge, text, len, eos, fun z m ids fin => ?_⟩
  obtain ⟨stack, arr, count, other, free⟩ := finish z m ids fin
  exact ⟨stack, arr, count, other, fun v args =>
    ⟨_, rfl, rfl, (free v args).2⟩⟩

/-- State available between installing the index and preparing the scratch call. -/
structure Installed (p : ChatCall) (entry : KernelState) (user : List UInt8)
    (phase : ChatInputPhase) (J : HeapState) (c : Call) : Prop where
  sp : c.rsp = (mainBase entry + 968) - 3448
  text : word c.args 3 = Alloc.sp (chatCaller entry) + 1168
  array : word c.args 5 = p.loop.tokens
  obj : word c.args 13 = mainBase entry + 368
  count : word c.args 14 = Alloc.sp (chatCaller entry) + 92
  bos : (word c.args 15).setWidth 8 = 1
  controls : savedControls c.args = savedControls (chatCaller entry).args
  df : c.args[22].get 1 = 0
  sorted : memLoad c.mem (mainBase entry + 384) 64 ≠ 0
  persistent : ChatPersistent p.launch entry c.mem
  extras : ChatEncodeExtras p.launch entry c.mem J (Budget.need 57 + p.remNeed)
  stdio : PipeStdioInv p.launch (FileHeap.owns J) [] {p.launch.initial with external := c.mem}
  input : ChatInputAt p.launch {p.launch.initial with external := c.mem} phase
  task : CallsTaskEntry c.mem p.launch.tid
  spent : Loop.pipeSpent p.launch c.mem ≤ Loop.pipeSpent p.launch p.outer.mem
  saved : EncodeFrameSaved entry p.outer p.loop.tokens p.bytes user c.mem

structure IndexReturn (p : ChatCall) (entry : KernelState) (user : List UInt8) (phase : ChatInputPhase) (J : HeapState) (c : Call) (t : Llama2c.BuildTokenizer.Tables) : Prop where
  room : IndexReturnRoom c t
  failure : word c.args 0 = 0 → Readable (installed c) t.vocab 8 ∧ FaultRoom p (installed c)
  sort : ∀ x, IndexRegs x t (word c.args 0) 0 → RegistersKeptBut [0, 2, 6, 7, 19, 20, 21] c.args x →
    word c.args 0 ≠ 0 → SortGeometry x (installed c) t (word c.args 0) (heapEnv p.launch) J ∧
      ∀ y k src, Sorted k (word c.args 0) src →
        (∀ i < 32000, memLoad k (SortTree.cell (word c.args 0) i) 64 = t.ptr (installed c) (src i)) →
        CalleeSavedKept x y → word y 4 = word x 4 → y[22].get 1 = 0 →
        KeptBytes (installed c) k (indexWritesAll (word x 4) (word c.args 0)) → Installed p entry user phase J ⟨y,k⟩

end SelectedEncode

set_option maxHeartbeats 800000 in
theorem selectedScratchAt
    {l : Launch} {entry : KernelState} {H : HeapState} {m : KernelData}
    {pipePhase : ChatInputPhase} {need remNeed : Nat}
    {a : Public.Activation} {tokens : BitVec 64} {s : Prompt.Site} {pos : Nat}
    {vCaller : Regs} {mBefore : KernelData} {bytes user : List UInt8}
    {outer c : Call}
    (hAct : a.caller = chatCaller entry ∧ a.launch = l ∧ a.tid = l.tid ∧
      a.env = heapEnv l ∧ a.files = [] ∧ a.tp = 0x418078)
    (hOuterRsp : outer.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hOuterRetLow : outer.ret.toNat < Memory.userLimit)
    (hTokObjArg : word (chatCaller entry).args 6 = mainBase entry + 368)
    (hFsCaller : word (chatCaller entry).args 53 = 0x418078)
    (hMxcsrCaller : ((chatCaller entry).args[39].get 32).extractLsb' 7 6 = 63)
    (hOuterCtrl : savedControls outer.args = savedControls (chatCaller entry).args)
    (hUserFit : user.length < 512)
    (hBytes : ∃ bs, bytes = 91 :: bs ∧ bytes.length + 2 ≤ 1152)
    (hMemC : c.mem = m)
    (hSpC : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3448)
    (hTextC : word c.args 3 = Alloc.sp (chatCaller entry) + 1168)
    (hArrC : word c.args 5 = tokens)
    (hObjC : word c.args 13 = mainBase entry + 368)
    (hNumC : word c.args 14 = Alloc.sp (chatCaller entry) + 92)
    (hBosC : (word c.args 15).setWidth 8 = 1)
    (hCtrlC : savedControls c.args = savedControls (chatCaller entry).args)
    (hDfC : c.args[22].get 1 = 0)
    (hSortedNz : memLoad m (mainBase entry + 384) 64 ≠ 0)
    (p : ChatPersistent l entry m)
    (ex : ChatEncodeExtras l entry m H need)
    (hNeed57 : Budget.need 57 + remNeed ≤ need)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input : ChatInputAt l { l.initial with external := m } pipePhase)
    (task : CallsTaskEntry m l.tid)
    (hSpentLe : Loop.pipeSpent l m ≤ Loop.pipeSpent l outer.mem)
    (hSaved : EncodeFrameSaved entry outer tokens bytes user m)
    (hPersEq : a.persistent = ChatPersistent l entry)
    (hHeapFacts : ∀ m' H', MainHeapState l entry m' H' → SortedValid entry m' → a.heapFacts m' H') :
    let pc : ChatCall := ⟨l, a.loop tokens, outer, s, vCaller, mBefore, bytes, pos, Public.history, a.persistent, remNeed⟩
    SelectedEncode.Malloc l entry H .scratch c (fun K out =>
      SelectedEncode.MallocFrame pc entry user pipePhase K remNeed out ∧ SelectedEncode.ScratchReturn pc entry K out) := by
  intro pc
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSpM8 : c.rsp - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3456 := by rw [hSpC]; exact bv_sub_sub_lit _ 3448 8
  have hObj28 : word c.args 13 + 28 = (mainBase entry + 968) - BitVec.ofNat 64 572 := by
    rw [hObjC, bv_add_lit_add_lit]; exact bv_add_lit_eq_sub968 _ 396 572 (by decide)
  have hAllocRoom : AllocRoom .scratch c := by
    refine ⟨by rw [hMemC, hSpM8]; exact p.window.writeAt (by decide) (by decide),
      by rw [hMemC, hObj28]; exact p.window.readAt (by decide) (by decide),
      by rw [hMemC, hObjC]; exact ex.maxTokenLen⟩
  refine ⟨hAllocRoom, ?_⟩
  intro wMalloc argsMalloc
  let d57 := Allocation.scratch.child c wMalloc
  have hPush57 : KeptBytes m d57.mem [(c.rsp - 8, 8)] := hMemC ▸ KeptBytes.store c.mem (c.rsp - 8) Allocation.scratch.guard
  have hPushPure : ∀ w ∈ [(c.rsp - 8, 8)], EncodePureWrite entry tokens 0 w := fun w hw => by
    obtain rfl := List.mem_singleton.mp hw
    left; dsimp only; rw [hSpM8, p.window.at_ (by decide : 3456 ≤ 32712)]; omega
  obtain ⟨p1, stdio1, input1, hSpent1, task1, ex1⟩ :=
    encodeAfterPureWrites (scratch := 0) p ex stdio input task hSaved.arr (tokOwned_of_extras ex hSaved.arr)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) hPush57 hPushPure
  have hSaved1 : EncodeFrameSaved entry outer tokens bytes user d57.mem :=
    encodeFrameSaved_of_kept p hOuterRsp hUserFit hBytes.choose_spec.2 hSaved hPush57 (fun w hw => by
      obtain rfl := List.mem_singleton.mp hw
      have h1 := p.window.at_ (by decide : 3456 ≤ 32712)
      have h436 := p.window.at_ (by decide : 3436 ≤ 32712)
      have h408 := p.window.at_ (by decide : 3408 ≤ 32712)
      have h256 := p.window.at_ (by decide : 3256 ≤ 32712)
      exact ⟨by dsimp only; rw [hSpM8]; omega, .inr (by dsimp only; rw [hSpM8]; omega),
        .inr (by dsimp only; rw [hSpM8]; omega), .inr (by dsimp only; rw [hSpM8]; omega)⟩)
  have hD57Sp : d57.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3456 := argsMalloc.sp.trans hSpM8
  have hD57Ret : d57.Returnable := by
    have hG := Allocation.returnWord hAllocRoom argsMalloc
    exact ⟨by rw [hD57Sp]; exact p1.window.readAt (by decide) (by decide),
      hG ▸ (by decide : (0x4046b2 : Ptr).toNat < Memory.userLimit)⟩
  have hD57Fs : word d57.args 53 = 0x418078 := by
    change Value.get 64 wMalloc[53] = _
    rw [argsMalloc.live.2.get 53 (by decide) (by decide)]
    exact fs_of_savedControls_er hCtrlC hFsCaller
  have hD57Df : d57.args[22].get 1 = 0 := by
    change wMalloc[22].get 1 = 0
    rw [argsMalloc.live.2.get 22 (by decide) (by decide)]; exact hDfC
  have hD57Align : d57.rsp.toNat % 16 = 8 := by
    rw [hD57Sp, p1.window.at_ (by decide : 3456 ≤ 32712)]; have := p1.abi; omega
  have hD57Req : (word d57.args 7).toNat = 57 := by
    change (word wMalloc 7).toNat = 57; rw [argsMalloc.bytes]; rfl
  let hc57 : HeapCall := ⟨d57, heapEnv l, H, 0x418078, encodeMallocKeep entry⟩
  have hPre57 : Llama2c.BuildTokenizer.Build.allocSpec.pre hc57 wMalloc d57.mem := by
    refine ⟨?_, heapReplyRule _⟩
    exact encodeHeapPre_gen (rspOff := 3456) (keepOff := 3448) (keepLen := 3504)
      (depth := stackScratch) (request := some (word d57.args 7).toNat)
      p1 ex1.mainHeap stdio1 rfl hD57Sp (by unfold stackScratch; decide) (by decide) (by decide)
      hD57Ret hD57Fs hD57Df hD57Align (fun n hn _ => by
        have hEqN : n = 57 := (Option.some.inj hn).symm.trans hD57Req
        subst hEqN
        exact fun proc lim hp hl => Nat.le_trans (Nat.add_le_add_left (by omega : Budget.need 57 ≤ need) _) (ex1.dataRoom proc lim hp hl))
  refine ⟨hPre57, ?_⟩
  intro o H2 result
  change SelectedEncode.MallocResult hc57 o H2 at result
  obtain ⟨post2, keptA2, allocCase2⟩ := result
  have hScrFloor57 : 0x419000 ≤ (scratchBase hc57 stackScratch).toNat := by
    change 0x419000 ≤ (d57.rsp - BitVec.ofNat 64 stackScratch).toNat
    rw [hD57Sp, bv_sub_sub_enc, p1.window.at_ (by unfold stackScratch; decide)]
    exact Nat.le_trans p1.layout.stackBase (Nat.sub_le_sub_left (by decide) _)
  have hSurvive2 : ∀ x ∈ H.allocs, x.1 ≠ 0 → x ∈ H2.allocs ∧ x ∈ H.allocs := fun x hx _ => by
    rcases allocCase2 with ⟨_, hEqH⟩ | ⟨_, hEqH, _, _⟩
    · exact ⟨hEqH.symm ▸ hx, hx⟩
    · exact ⟨hEqH.symm ▸ List.mem_cons_of_mem _ hx, hx⟩
  obtain ⟨p2, stdio2, input2, hSpent2, task2, ex2⟩ :=
    encodeAfterHeapPost (keepOff := 3448) (keepLen := 3504) (depth := stackScratch) (need' := remNeed)
      (request := some (word d57.args 7).toNat) (A := H.allocs) (skip := 0)
      p1 ex1 stdio1 input1 task1 rfl rfl (by decide) hScrFloor57 post2 keptA2 hSurvive2 (.inl rfl)
      (by rw [hD57Req]; dsimp only; omega)
  have hSaved2 : EncodeFrameSaved entry outer tokens bytes user o.store :=
    encodeFrameSaved_of_keepBand (keepOff := 3448) (keepLen := 3504) p1 p2 hOuterRsp hUserFit
      hBytes.choose_spec.2 hSaved1 post2.keep (by simp [hc57, encodeMallocKeep]) (by decide)
  have hSpentLe2 : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l outer.mem :=
    by rw [hSpent2, hSpent1]; exact hSpentLe
  have hRet2 := post2.returns
  have hSpO : word o.values 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := by
    rw [hRet2.2.1, hD57Sp]; exact bv_sub_add_lit _ 3456 8 (by decide)
  have hKeepC : ∀ j, j ∈ ([3, 5, 13, 14, 15] : List Nat) → (hj : j < Reg.count) → word wMalloc j hj = word c.args j hj :=
    fun j hj _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact congrArg (Value.get 64) (argsMalloc.live.2.get _ (by decide) (by decide))
  have hTextO : word o.values 3 = Alloc.sp (chatCaller entry) + 1168 :=
    hRet2.2.2.1.trans ((hKeepC 3 (by decide) (by decide)).trans hTextC)
  have hArrO : word o.values 5 = tokens :=
    hRet2.2.2.2.1.trans ((hKeepC 5 (by decide) (by decide)).trans hArrC)
  have hObjO : word o.values 13 = mainBase entry + 368 :=
    hRet2.2.2.2.2.2.1.trans ((hKeepC 13 (by decide) (by decide)).trans hObjC)
  have hNumO : word o.values 14 = Alloc.sp (chatCaller entry) + 92 :=
    hRet2.2.2.2.2.2.2.1.trans ((hKeepC 14 (by decide) (by decide)).trans hNumC)
  have hBosO : (word o.values 15).setWidth 8 = 1 := by
    have h15 : word o.values 15 = word c.args 15 := hRet2.2.2.2.2.2.2.2.1.trans (hKeepC 15 (by decide) (by decide))
    rw [h15]; exact hBosC
  have hCtrlO : savedControls o.values = savedControls (chatCaller entry).args := by
    have hCtrlW : savedControls wMalloc = savedControls c.args :=
      savedControls_of_eq (congrArg (Value.get 64) (argsMalloc.live.2.get 53 (by decide) (by decide)))
        (congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32))
          (argsMalloc.live.2.get 39 (by decide) (by decide)))
    exact hRet2.2.2.2.2.2.2.2.2.trans (hCtrlW.trans hCtrlC)
  have hDfO : o.values[22].get 1 = 0 := post2.df
  refine ⟨⟨hSaved2, p2, ex2, stdio2, input2, task2, hSpentLe2⟩, hBosO, ?_⟩
  intro wSeed hR12Seed hKeptSeed
  have hSpS : word wSeed 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448 :=
    (congrArg (Value.get 64) (hKeptSeed.get 4 (by decide) (by decide))).trans hSpO
  have hTextS : word wSeed 3 = Alloc.sp (chatCaller entry) + 1168 :=
    (congrArg (Value.get 64) (hKeptSeed.get 3 (by decide) (by decide))).trans hTextO
  have hArrS : word wSeed 5 = tokens :=
    (congrArg (Value.get 64) (hKeptSeed.get 5 (by decide) (by decide))).trans hArrO
  have hObjS : word wSeed 13 = mainBase entry + 368 :=
    (congrArg (Value.get 64) (hKeptSeed.get 13 (by decide) (by decide))).trans hObjO
  have hNumS : word wSeed 14 = Alloc.sp (chatCaller entry) + 92 :=
    (congrArg (Value.get 64) (hKeptSeed.get 14 (by decide) (by decide))).trans hNumO
  have hScrS : word wSeed 12 = word o.values 0 := by
    change Value.get 64 wSeed[12] = _; rw [hR12Seed]; rfl
  have hCtrlS : savedControls wSeed = savedControls (chatCaller entry).args :=
    (savedControls_of_eq (congrArg (Value.get 64) (hKeptSeed.get 53 (by decide) (by decide)))
      (congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32))
        (hKeptSeed.get 39 (by decide) (by decide)))).trans hCtrlO
  have hDfS : wSeed[22].get 1 = 0 := by rw [hKeptSeed.get 22 (by decide) (by decide)]; exact hDfO
  obtain ⟨bs, hBytesEq, hBytesLen⟩ := hBytes
  obtain ⟨t2, sorted2, ht21, ht22, ht23, ht24, ht2Rec, ht2Idx, _, _⟩ := ex2.mainHeap.tokenizer
  have hSortedNz2 : sorted2 ≠ 0 := by
    have hSlotEq : memLoad o.store (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 := by
      have hS1 : memLoad d57.mem (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 := by
        have hEq384 : mainBase entry + 384 = (mainBase entry + 968) - BitVec.ofNat 64 584 := bv_add_lit_eq_sub968 _ 384 584 (by decide)
        rw [hEq384]
        apply hPush57.load_disj p.window.injective (by rw [p.window.at_ (by decide : 584 ≤ 32712)]; omega)
        intro u hu; obtain rfl := List.mem_singleton.mp hu
        exact ⟨by dsimp only; rw [hSpM8, p.window.at_ (by decide : 3456 ≤ 32712)]; omega,
          .inr (by dsimp only; rw [hSpM8, p.window.at_ (by decide : 3456 ≤ 32712), p.window.at_ (by decide : 584 ≤ 32712)]; omega)⟩
      have hS2 : memLoad o.store (mainBase entry + 384) 64 = memLoad d57.mem (mainBase entry + 384) 64 :=
        memLoad_of_bytesKept_sub_enc post2.keep (base := (mainBase entry + 968) - BitVec.ofNat 64 3448) (len := 3504)
          (by simp [hc57, encodeMallocKeep]) (bv_sub_add_3448_2864 _) (by decide)
      exact hS2.trans hS1
    rw [← ht23, hSlotEq]; exact hSortedNz
  obtain ⟨src2, hSorted2, hPtrs2⟩ := ex2.sortedValid t2 sorted2 ht21 ht23 hSortedNz2
  have hSortedOwned2 : (sorted2, 512000) ∈ H2.allocs := ht2Idx.resolve_left hSortedNz2
  have hLow2 := p2.window.low; have hHi2 := p2.window.high
  have hCntEq : Alloc.sp (chatCaller entry) + 92 = (mainBase entry + 968) - BitVec.ofNat 64 3260 := by
    rw [chatCaller_sp_eq]; exact bv_sub_add_lit _ 3352 92 (by decide)
  have hCntNat : (Alloc.sp (chatCaller entry) + 92).toNat = (mainBase entry + 968).toNat - 3260 := by
    rw [hCntEq]; exact p2.window.at_ (by decide)
  refine ⟨fun _ => ?_, ?_⟩
  · have hBosFr : KeptBytes o.store (memStore o.store (word wSeed 14) (1#32))
        [(Alloc.sp (chatCaller entry) + 92, 4)] :=
      hNumS ▸ KeptBytes.store o.store _ (1#32)
    have hBosPure : ∀ w ∈ [(Alloc.sp (chatCaller entry) + 92, 4)], EncodePureWrite entry tokens 0 w :=
      fun w hw => by obtain rfl := List.mem_singleton.mp hw; right; left; rfl
    obtain ⟨_, _, _, hSpentBos, _, _⟩ :=
      encodeAfterPureWrites (scratch := 0) p2 ex2 stdio2 input2 task2 hSaved2.arr
        (tokOwned_of_extras ex2 hSaved2.arr) (fun h => (h rfl).elim) (fun h => (h rfl).elim) hBosFr hBosPure
    exact ⟨by rw [hNumS, hCntEq]; exact p2.window.writeAt (by decide) (by decide),
      ⟨ex2.hole, ex2.low, by change Llama2c.BuildTokenizer.FaultProcess o.store a.tid; rw [hAct.2.2.1]; exact ex2.process, hSpentLe2⟩,
      by rw [hSpentBos]; exact hSpentLe2⟩
  intro hW5Nz
  have hTokNz2 : tokens ≠ 0 := hArrS ▸ hW5Nz
  have hTokOwned2 : (tokens, 4608) ∈ H2.allocs := tokOwned_of_extras ex2 hSaved2.arr hTokNz2
  have hTokAcc2 := FileHeap.allocationAccess ex2.mainHeap.inv hTokOwned2
  have hRendEq : Alloc.sp (chatCaller entry) + 1168 = (mainBase entry + 968) - BitVec.ofNat 64 2184 := by
    rw [chatCaller_sp_eq]; exact bv_sub_add_lit _ 3352 1168 (by decide)
  have hRendNat : (Alloc.sp (chatCaller entry) + 1168).toNat = (mainBase entry + 968).toNat - 2184 := by
    rw [hRendEq]; exact p2.window.at_ (by decide)
  have hStartRoom : StartRoom wSeed o.store bs src2 := by
    refine {
      text := by rw [hTextS, ← hBytesEq]; exact hSaved2.rendered
      readArray := by rw [hArrS]; exact hTokAcc2.1
      writeArray := by rw [hArrS]; exact writable_congr_code_er p2.layout.codeEq hTokAcc2.2
      readCount := by rw [hNumS, hCntEq]; exact p2.window.readAt (by decide) (by decide)
      writeCount := by rw [hNumS, hCntEq]; exact p2.window.writeAt (by decide) (by decide)
      split := by
        rw [hNumS, hArrS]
        exact p2.window.injective.apart (by omega) hTokAcc2.1.1
          (allocApartStack_enc p2 ex2.mainHeap.inv hTokOwned2 (by dsimp only; omega) (by dsimp only; omega)).symm
      injective := p2.window.injective
      textAway := fun r hr => by
        rw [hTextS]; rw [hSpS, hArrS, hNumS] at hr
        have hF := seedWrites_frameSafe p2 ex2.mainHeap.inv hTokOwned2 r hr
        have hSub : Within (Alloc.sp (chatCaller entry) + 1168, (91 :: bs).length + 1)
            ((mainBase entry + 968) - BitVec.ofNat 64 3256, 2288) := by
          unfold Within; dsimp only; rw [hRendNat, p2.window.at_ (by decide : 3256 ≤ 32712)]
          rw [hBytesEq] at hBytesLen; omega
        exact p2.window.injective.apart (by rw [hBytesEq] at hBytesLen; omega) hF.1
          (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ hF.2.2.2)
      arrayAway := fun r hr => by
        rw [hArrS]; rw [hSpS] at hr
        have hB := searchStackWrites_band p2.window .dummy r hr
        exact p2.window.injective.apart hTokAcc2.1.1 (by omega)
          (allocApartStack_enc p2 ex2.mainHeap.inv hTokOwned2 (by dsimp only; omega) (by dsimp only; omega))
      countAway := fun r hr => by
        rw [hNumS]; rw [hSpS] at hr
        have hB := searchStackWrites_band p2.window .dummy r hr
        exact p2.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
      search := fun x hKeptX => by
        have hFr1 : KeptBytes o.store (seedStore wSeed o.store (word wSeed 5) 1 1)
            [(Alloc.sp (chatCaller entry) + 92, 4), (tokens, 4)] := by
          unfold seedStore; rw [hNumS, hArrS]
          exact (KeptBytes.store o.store _ (1#32)).trans (KeptBytes.store _ _ (1#32))
        have hW1 : ∀ w ∈ [(Alloc.sp (chatCaller entry) + 92, 4), (tokens, 4)], EncodePureWrite entry tokens 0 w := by
          intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · right; left; rfl
          · right; right; left; exact ⟨hTokNz2, Nat.le_refl _, by dsimp only; omega⟩
        obtain ⟨pD, _, _, _, _, exD⟩ := encodeAfterPureWrites (scratch := 0) p2 ex2 stdio2 input2 task2
          hSaved2.arr (fun _ => hTokOwned2) (fun h => (h rfl).elim) (fun h => (h rfl).elim) hFr1 hW1
        obtain ⟨hSortedD, hPtrsD, _, hVocD, _, hIdxD, hCntD, hRecD, _⟩ :=
          sortedOfPureWrites (scratch := 0) p2 ex2 hSaved2.arr hTokOwned2
            (fun h => (h rfl).elim) (fun h => (h rfl).elim) ht21 ht22 ht23 hSortedNz2 hFr1 hW1 hSorted2 hPtrs2
        exact searchMemory (site := .dummy) pD exD.mainHeap.inv
          ((congrArg (Value.get 64) (hKeptX.get 4 (by decide) (by decide))).trans hSpS)
          ((congrArg (Value.get 64) (hKeptX.get 13 (by decide) (by decide))).trans hObjS)
          hVocD hIdxD hCntD hSortedNz2 hSortedOwned2 hRecD hSortedD hPtrsD
          (dummySpaceCString pD.rodata) (.inl ⟨rfl, rfl, rfl⟩)
    }
  refine ⟨bs, src2, hStartRoom, hBytesEq, ?_⟩
  intro wBody mBody hSavedSeed hSpBody hDfBody hFrSeed
  rw [hSpS, hArrS, hNumS] at hFrSeed
  obtain ⟨p3, stdio3, input3, hSpent3, task3, ex3⟩ :=
    encodeAfterPureWrites (scratch := 0) p2 ex2 stdio2 input2 task2 hSaved2.arr (fun _ => hTokOwned2)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) hFrSeed (seedWrites_pure p2 ex2.mainHeap.inv hTokOwned2)
  obtain ⟨hSorted3, hPtrs3, _, hVoc3, hSco3, hIdx3, hCnt3, hRec3, hAp3Of2⟩ :=
    sortedOfPureWrites (scratch := 0) p2 ex2 hSaved2.arr hTokOwned2
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) ht21 ht22 ht23 hSortedNz2
      hFrSeed (seedWrites_pure p2 ex2.mainHeap.inv hTokOwned2) hSorted2 hPtrs2
  have hSaved3 : EncodeFrameSaved entry outer tokens bytes user mBody :=
    encodeFrameSaved_of_kept p2 hOuterRsp hUserFit hBytesLen hSaved2 hFrSeed
      (seedWrites_frameSafe p2 ex2.mainHeap.inv hTokOwned2)
  have hSpentLe3 : Loop.pipeSpent l mBody ≤ Loop.pipeSpent l outer.mem := by rw [hSpent3]; exact hSpentLe2
  refine ⟨fun _ => ⟨ex3.hole, ex3.low, by change Llama2c.BuildTokenizer.FaultProcess mBody a.tid; rw [hAct.2.2.1]; exact ex3.process, hSpentLe3⟩, ?_⟩
  intro hScrNz
  have hScrEq : word wBody 12 = word o.values 0 := hSavedSeed.2.2.1.trans hScrS
  have hONz : word o.values 0 ≠ 0 := hScrEq ▸ hScrNz
  rcases allocCase2 with ⟨hO0, _⟩ | ⟨_, hH2Eq, _, _⟩
  · exact (hONz hO0).elim
  let scratch := word o.values 0
  have hScrOwned2 : (scratch, 57) ∈ H2.allocs := by
    rw [hH2Eq, hD57Req]; exact List.mem_cons_self
  have hFreshScr : ∀ x ∈ H.allocs, x.1 ≠ scratch := by
    have hPw := pointerKeys_enc post2.inv
    rw [hH2Eq] at hPw
    exact fun x hx hEq => (List.pairwise_cons.mp hPw).1 x hx hEq.symm
  have hKeepBand2 : BytesKept d57.mem o.store [((mainBase entry + 968) - BitVec.ofNat 64 3448, 3504)] :=
    fun r hr => post2.keep r (by obtain rfl := List.mem_singleton.mp hr; simp [hc57, encodeMallocKeep])
  have hAp2 : MainHeapApartFrom entry o.store t2 sorted2 scratch :=
    mainHeapApartFrom_of_malloc ex1.mainHeap hKeepBand2 keptA2 hFreshScr t2 sorted2 ht21 ht22 ht23
  have hAp3 : MainHeapApartFrom entry mBody t2 sorted2 scratch := hAp3Of2 scratch hAp2
  have hAp3All : ∀ (t' : Llama2c.BuildTokenizer.Tables) (s' : BitVec 64),
      memLoad mBody (mainBase entry + 368) 64 = t'.vocab →
      memLoad mBody (mainBase entry + 376) 64 = t'.scores →
      memLoad mBody (mainBase entry + 384) 64 = s' →
      MainHeapApartFrom entry mBody t' s' scratch := by
    intro t' s' hv' hs' hi'
    have hVEq : t'.vocab = t2.vocab := hv'.symm.trans hVoc3
    have hSEq : t'.scores = t2.scores := hs'.symm.trans hSco3
    have hIEq : s' = sorted2 := hi'.symm.trans hIdx3
    subst hIEq
    exact ⟨hAp3.1, hVEq.symm ▸ hAp3.2.1, hSEq.symm ▸ hAp3.2.2.1, hAp3.2.2.2.1,
      fun j hj => by unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell; rw [hVEq]; exact hAp3.2.2.2.2.1 j hj,
      hAp3.2.2.2.2.2.1, hAp3.2.2.2.2.2.2⟩
  -- Registers at `wBody`
  let g := activationLayout wBody mBody src2
  have hGSp : g.sp = (mainBase entry + 968) - BitVec.ofNat 64 3448 := hSpBody.trans hSpS
  have hGBuf : g.buf = scratch := hScrEq
  have hGArr : g.array = tokens := hSavedSeed.2.1.trans hArrS
  have hGNum : g.num = Alloc.sp (chatCaller entry) + 92 := hSavedSeed.2.2.2.2.1.trans hNumS
  have hGObj : g.object = mainBase entry + 368 := hSavedSeed.2.2.2.1.trans hObjS
  have hGCtrl : g.controls = savedControls (chatCaller entry).args := hSavedSeed.2.2.2.2.2.2.trans hCtrlS
  have hTextBody : word wBody 3 = Alloc.sp (chatCaller entry) + 1168 := hSavedSeed.1.trans hTextS
  have hDfBody0 : wBody[22].get 1 = 0 := by rw [hDfBody]; exact hDfS
  have hScrAcc3 := FileHeap.allocationAccess ex3.mainHeap.inv hScrOwned2
  have hTokAcc3 := FileHeap.allocationAccess ex3.mainHeap.inv hTokOwned2
  have hLow3 := p3.window.low; have hHi3 := p3.window.high
  have hTokNeScr : (tokens, 4608) ≠ (scratch, 57) :=
    fun h => hAp3.2.2.2.2.2.1 (hSaved3.arr ▸ hTokNz2) (hSaved3.arr.symm ▸ congrArg Prod.fst h)
  have hBufReg3 : Musl.Fmt.Region mBody scratch 57 :=
    ⟨hScrAcc3.1, writable_congr_code_er p3.layout.codeEq hScrAcc3.2,
      fun x y _ _ => p3.window.injective x y trivial trivial⟩
  have hInputRoom : InputRoom g := by
    refine {
      buf := hGBuf.symm ▸ hBufReg3
      array := hGArr.symm ▸ writable_congr_code_er p3.layout.codeEq hTokAcc3.2
      num := by rw [hGNum, hCntEq]; exact p3.window.writeAt (by decide) (by decide)
      readCount := by rw [hGNum, hCntEq]; exact p3.window.readAt (by decide) (by decide)
      countArray := by
        rw [hGNum, hGArr]
        exact p3.window.injective.apart (by omega) hTokAcc3.1.1
          (allocApartStack_enc p3 ex3.mainHeap.inv hTokOwned2 (by dsimp only; omega) (by dsimp only; omega)).symm
      arrayAway := fun r hr => by
        rw [hGArr]; unfold InputLayout.collectWrites InputLayout.lookupWrites at hr
        rcases List.mem_cons.mp hr with rfl | hBs
        · rw [hGBuf]; exact p3.window.injective.apart hTokAcc3.1.1 hScrAcc3.1.1
            (allocNumDisjoint_enc ex3.mainHeap.inv hTokOwned2 hScrOwned2 hTokNeScr)
        · have hB := searchStackWrites_band p3.window .codepoint r (hGSp ▸ hBs)
          exact p3.window.injective.apart hTokAcc3.1.1 (by omega)
            (allocApartStack_enc p3 ex3.mainHeap.inv hTokOwned2 (by dsimp only; omega) (by dsimp only; omega))
      numAway := fun r hr => by
        rw [hGNum]; unfold InputLayout.collectWrites InputLayout.lookupWrites at hr
        rcases List.mem_cons.mp hr with rfl | hBs
        · rw [hGBuf]; exact p3.window.injective.apart (by omega) hScrAcc3.1.1
            (allocApartStack_enc p3 ex3.mainHeap.inv hScrOwned2 (by dsimp only; omega) (by dsimp only; omega)).symm
        · have hB := searchStackWrites_band p3.window .codepoint r (hGSp ▸ hBs)
          exact p3.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
      scratchAway := fun r hr => by
        rw [hGBuf]; unfold InputLayout.lookupWrites at hr
        have hB := searchStackWrites_band p3.window .codepoint r (hGSp ▸ hr)
        exact p3.window.injective.apart hScrAcc3.1.1 (by omega)
          (allocApartStack_enc p3 ex3.mainHeap.inv hScrOwned2 (by dsimp only; omega) (by dsimp only; omega))
      low := fun r hr => by
        unfold InputLayout.lookupWrites at hr
        have hB := searchStackWrites_band p3.window .codepoint r (hGSp ▸ hr); omega
      injective := p3.window.injective
      search := fun vIn mIn key hRegsIn hFrIn hKeyIn hKeyLen => by
        have hWPure := inputWrites_pure p3.window hTokNz2 hONz g hGSp hGBuf hGArr hGNum
        obtain ⟨pIn, _, _, _, _, exIn⟩ := encodeAfterPureWrites p3 ex3 stdio3 input3 task3
          hSaved3.arr (fun _ => hTokOwned2) (fun _ => hScrOwned2) (fun _ => hAp3All) hFrIn hWPure
        obtain ⟨hSortedIn, hPtrsIn, _, hVocIn, _, hIdxIn, hCntIn, hRecIn, _⟩ :=
          sortedOfPureWrites p3 ex3 hSaved3.arr hTokOwned2 (fun _ => hScrOwned2) (fun _ => hAp3)
            hVoc3 hSco3 hIdx3 hSortedNz2 hFrIn hWPure hSorted3 hPtrs3
        exact searchMemory (site := .codepoint) pIn exIn.mainHeap.inv
          (hRegsIn.sp.trans hGSp) (hRegsIn.object.trans hGObj)
          hVocIn hIdxIn hCntIn hSortedNz2 hSortedOwned2 hRecIn hSortedIn hPtrsIn
          (by change CString mIn (word vIn 12) key; rw [hRegsIn.buf]; exact hKeyIn)
          (.inr ⟨scratch, by change word vIn 12 = scratch; exact hRegsIn.buf.trans hGBuf, hScrOwned2, by omega⟩)
    }
  have hMergeRoom : MergeRoom g := by
    have h444 : g.sp + 4 = (mainBase entry + 968) - BitVec.ofNat 64 3444 := by rw [hGSp]; exact bv_sub_add_lit _ 3448 4 (by decide)
    have h440 : g.sp + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3440 := by rw [hGSp]; exact bv_sub_add_lit _ 3448 8 (by decide)
    have h444Nat : (g.sp + 4).toNat = (mainBase entry + 968).toNat - 3444 := by rw [h444]; exact p3.window.at_ (by decide)
    have h440Nat : (g.sp + 8).toNat = (mainBase entry + 968).toNat - 3440 := by rw [h440]; exact p3.window.at_ (by decide)
    refine {
      count := by rw [hGNum, hCntEq]; exact p3.window.readAt (by decide) (by decide)
      id := by rw [h444]; exact p3.window.readAt (by decide) (by decide)
      idWrite := by rw [h444]; exact p3.window.writeAt (by decide) (by decide)
      scoreWrite := by rw [h440]; exact p3.window.writeAt (by decide) (by decide)
      rom := initialScoreReadable p3.rodata
      scoreApart := p3.window.injective.apart (by omega) (by omega) (.inl (by dsimp only; omega))
      idApart := fun r hr => by
        unfold InputLayout.probeWrites at hr
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with (rfl | rfl | rfl) | hBs
        · rw [h444, hGSp, bv_sub_sub_lit]; simp only [BitVec.reduceToNat, Nat.reduceAdd]
          have h1 := p3.window.at_ (by decide : 3456 ≤ 32712)
          have h2 := p3.window.at_ (by decide : 3444 ≤ 32712)
          exact p3.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
        · rw [hGBuf]; exact p3.window.injective.apart (by omega) hScrAcc3.1.1
            (allocApartStack_enc p3 ex3.mainHeap.inv hScrOwned2 (by dsimp only; omega) (by dsimp only; omega)).symm
        · rw [h444, hGSp, bv_sub_sub_lit]; unfold Musl.Fmt.sprintfFrame; rw [bv_sub_sub_enc]; simp only [BitVec.reduceToNat, Nat.reduceAdd]
          have h1 := p3.window.at_ (by decide : 4776 ≤ 32712)
          have h2 := p3.window.at_ (by decide : 3444 ≤ 32712)
          exact p3.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
        · have hB := searchStackWrites_band p3.window .merge r (hGSp ▸ hBs)
          exact p3.window.injective.apart (by omega) (by omega) (h444 ▸ hB.2.2.1)
      countApart := fun r hr => by
        unfold InputLayout.passWrites InputLayout.probeWrites InputLayout.scoreWrites at hr
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [hGNum]
        rcases hr with ((rfl | rfl | rfl) | hBs) | (rfl | rfl)
        · rw [hGSp, bv_sub_sub_lit]; simp only [BitVec.reduceToNat, Nat.reduceAdd]; have h1 := p3.window.at_ (by decide : 3456 ≤ 32712)
          exact p3.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
        · rw [hGBuf]; exact p3.window.injective.apart (by omega) hScrAcc3.1.1
            (allocApartStack_enc p3 ex3.mainHeap.inv hScrOwned2 (by dsimp only; omega) (by dsimp only; omega)).symm
        · rw [hGSp, bv_sub_sub_lit]; unfold Musl.Fmt.sprintfFrame; rw [bv_sub_sub_enc]; simp only [BitVec.reduceToNat, Nat.reduceAdd]
          have h1 := p3.window.at_ (by decide : 4776 ≤ 32712)
          exact p3.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
        · have hB := searchStackWrites_band p3.window .merge r (hGSp ▸ hBs)
          exact p3.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
        · exact p3.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
        · exact p3.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      arrayApart := fun r hr => by
        unfold InputLayout.passWrites InputLayout.probeWrites InputLayout.scoreWrites at hr
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [hGArr]
        rcases hr with ((rfl | rfl | rfl) | hBs) | (rfl | rfl)
        · rw [hGSp, bv_sub_sub_lit]; simp only [BitVec.reduceToNat, Nat.reduceAdd]; have h1 := p3.window.at_ (by decide : 3456 ≤ 32712)
          exact p3.window.injective.apart hTokAcc3.1.1 (by omega)
            (allocApartStack_enc p3 ex3.mainHeap.inv hTokOwned2 (by dsimp only; omega) (by dsimp only; omega))
        · rw [hGBuf]; exact p3.window.injective.apart hTokAcc3.1.1 hScrAcc3.1.1
            (allocNumDisjoint_enc ex3.mainHeap.inv hTokOwned2 hScrOwned2 hTokNeScr)
        · rw [hGSp, bv_sub_sub_lit]; unfold Musl.Fmt.sprintfFrame; rw [bv_sub_sub_enc]; simp only [BitVec.reduceToNat, Nat.reduceAdd]
          have h1 := p3.window.at_ (by decide : 4776 ≤ 32712)
          exact p3.window.injective.apart hTokAcc3.1.1 (by omega)
            (allocApartStack_enc p3 ex3.mainHeap.inv hTokOwned2 (by dsimp only; omega) (by dsimp only; omega))
        · have hB := searchStackWrites_band p3.window .merge r (hGSp ▸ hBs)
          exact p3.window.injective.apart hTokAcc3.1.1 (by omega)
            (allocApartStack_enc p3 ex3.mainHeap.inv hTokOwned2 (by dsimp only; omega) (by dsimp only; omega))
        · exact p3.window.injective.apart hTokAcc3.1.1 (by dsimp only; omega)
            (allocApartStack_enc p3 ex3.mainHeap.inv hTokOwned2 (by dsimp only; omega) (by dsimp only; omega))
        · exact p3.window.injective.apart hTokAcc3.1.1 (by dsimp only; omega)
            (allocApartStack_enc p3 ex3.mainHeap.inv hTokOwned2 (by dsimp only; omega) (by dsimp only; omega))
      low := fun r hr => (mergeWrites_frameSafe p3 ex3.mainHeap.inv hTokOwned2 hONz hScrOwned2 g hGSp hGBuf hGArr hGNum r hr).1
      probe := fun vP mP ids idx hInside hCap hRegsP hFrP hStP hSeqP hIdxP => by
        have hWPure := mergeWrites_pure p3.window hTokNz2 hONz g hGSp hGBuf hGArr hGNum
        obtain ⟨pP, stdioP, inputP, _, taskP, exP⟩ := encodeAfterPureWrites p3 ex3 stdio3 input3 task3
          hSaved3.arr (fun _ => hTokOwned2) (fun _ => hScrOwned2) (fun _ => hAp3All) hFrP hWPure
        obtain ⟨hSortedP, hPtrsP, _, hVocP, hScoP, hIdxSlotP, hCntP, hRecP, hApPOf3⟩ :=
          sortedOfPureWrites p3 ex3 hSaved3.arr hTokOwned2 (fun _ => hScrOwned2) (fun _ => hAp3)
            hVoc3 hSco3 hIdx3 hSortedNz2 hFrP hWPure hSorted3 hPtrs3
        have hApP : MainHeapApartFrom entry mP t2 sorted2 scratch := hApPOf3 scratch hAp3
        have hApPAll : ∀ (t' : Llama2c.BuildTokenizer.Tables) (s' : BitVec 64),
            memLoad mP (mainBase entry + 368) 64 = t'.vocab →
            memLoad mP (mainBase entry + 376) 64 = t'.scores →
            memLoad mP (mainBase entry + 384) 64 = s' →
            MainHeapApartFrom entry mP t' s' scratch := by
          intro t' s' hv' hs' hi'
          have hVEq : t'.vocab = t2.vocab := hv'.symm.trans hVocP
          have hSEq : t'.scores = t2.scores := hs'.symm.trans hScoP
          have hIEq : s' = sorted2 := hi'.symm.trans hIdxSlotP
          subst hIEq
          exact ⟨hApP.1, hVEq.symm ▸ hApP.2.1, hSEq.symm ▸ hApP.2.2.1, hApP.2.2.2.1,
            fun j hj => by unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell; rw [hVEq]; exact hApP.2.2.2.2.1 j hj,
            hApP.2.2.2.2.2.1, hApP.2.2.2.2.2.2⟩
        have hSavedP : EncodeFrameSaved entry outer tokens bytes user mP :=
          encodeFrameSaved_of_kept p3 hOuterRsp hUserFit hBytesLen hSaved3 hFrP
            (mergeWrites_frameSafe p3 ex3.mainHeap.inv hTokOwned2 hONz hScrOwned2 g hGSp hGBuf hGArr hGNum)
        let aId := ids.get ⟨idx, by omega⟩
        let bId := ids.get ⟨idx + 1, hInside⟩
        have haId : aId < 32000 := hSeqP.valid _ (List.getElem_mem (by omega : idx < ids.length))
        have hbId : bId < 32000 := hSeqP.valid _ (List.getElem_mem hInside)
        have hCell1 : pairCell vP = Assistant.cell tokens idx := by
          unfold pairCell Assistant.cell
          rw [hRegsP.array, hGArr, hIdxP]
          apply congrArg (tokens + ·); apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 4 * idx < 2 ^ 64)]
          omega
        have hCell2 : pairCell vP + 4 = Assistant.cell tokens (idx + 1) := by
          rw [hCell1]; unfold Assistant.cell
          change tokens + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 4 = _
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega]
        have hTokRdP : Readable mP tokens 4608 := hGArr ▸ hStP.read
        have hId1Val : memLoad mP (pairCell vP) 32 = BitVec.ofNat 32 aId := by
          rw [hCell1]; exact hGArr ▸ hStP.cells idx (by omega)
        have hId2Val : memLoad mP (pairCell vP + 4) 32 = BitVec.ofNat 32 bId := by
          rw [hCell2]; exact hGArr ▸ hStP.cells (idx + 1) hInside
        have hVocRdP : Readable mP t2.vocab 256000 := (FileHeap.allocationAccess exP.mainHeap.inv hRecP.vocab).1
        have hPairRoom : PairRoom vP mP := by
          refine {
            vocab := by
              rw [hRegsP.object, hGObj, bv_add_lit_eq_sub968 _ 368 600 (by decide)]
              exact pP.window.readAt (by decide) (by decide)
            id1 := by
              rw [hCell1]; unfold Assistant.cell
              have hA := toNat_add_ofNat hTokRdP.1 (by omega : 4 * idx < 4608)
              exact hTokRdP.sub (by omega) (by omega)
            id2 := by
              rw [hCell2]; unfold Assistant.cell
              have hA := toNat_add_ofNat hTokRdP.1 (by omega : 4 * (idx + 1) < 4608)
              exact hTokRdP.sub (by omega) (by omega)
            first := by
              unfold pairSlot; rw [hRegsP.object, hGObj, hVocP, hId1Val, signExtend32_64_shl3_er haId]
              have hA := toNat_add_ofNat hVocRdP.1 (by omega : 8 * aId < 256000)
              exact hVocRdP.sub (by omega) (by omega)
            second := by
              unfold pairSlot; rw [hRegsP.object, hGObj, hVocP, hId2Val, signExtend32_64_shl3_er hbId]
              have hA := toNat_add_ofNat hVocRdP.1 (by omega : 8 * bId < 256000)
              exact hVocRdP.sub (by omega) (by omega)
            guard := by
              rw [hRegsP.sp, hGSp, bv_sub_sub_lit]; exact pP.window.writeAt (by decide) (by decide)
          }
        refine ⟨hPairRoom, fun wFmt argsFmt =>
          pairSprintfEntry pP exP.mainHeap.inv (hRegsP.sp.trans hGSp) (hRegsP.buf.trans hGBuf)
            (hRegsP.object.trans hGObj) hVocP hRecP hScrOwned2 hApP.2.2.2.2.1 hRegsP.df haId hbId hId1Val hId2Val argsFmt, ?_⟩
        intro wFmt oFmt argsFmt _cFmt abiFmt hStrFmt hFrFmt
        have hWFmtPure : ∀ w ∈ ([(word vP 4 - 8, 8)] ++
            [Musl.Fmt.Print.output (pairCall vP wFmt mP aId bId), Musl.Fmt.Print.scratch (pairCall vP wFmt mP aId bId)]),
            EncodePureWrite entry tokens scratch w := by
          intro w hw
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · left; dsimp only; rw [hRegsP.sp, hGSp, bv_sub_sub_lit]; simp only [BitVec.reduceToNat, Nat.reduceAdd]
            rw [pP.window.at_ (by decide : 3456 ≤ 32712)]
            have := pP.window.low; omega
          · right; right; right
            have hLen := pairFits haId hbId
            refine ⟨hONz, ?_⟩
            unfold Musl.Fmt.Print.output Within
            change (word wFmt 7).toNat ≥ scratch.toNat ∧ (word wFmt 7).toNat + ((Musl.Fmt.Print.payload (pairCall vP wFmt mP aId bId)).length + 1) ≤ scratch.toNat + 57
            have hDst : word wFmt 7 = scratch := argsFmt.dst.trans (hRegsP.buf.trans hGBuf)
            have hPl : Musl.Fmt.Print.payload (pairCall vP wFmt mP aId bId) = Calls.Tokenizer.piece aId ++ Calls.Tokenizer.piece bId := by
              unfold Musl.Fmt.Print.payload; simp [pairCall, Musl.Stdio.Formats.StringFormat.render]
            rw [hDst, hPl]; omega
          · left
            unfold Musl.Fmt.Print.scratch Musl.Fmt.sprintfFrame
            change (mainBase entry + 968).toNat - 32712 ≤ (word wFmt 4 - BitVec.ofNat 64 1320).toNat ∧
              (word wFmt 4 - BitVec.ofNat 64 1320).toNat + 1320 ≤ (mainBase entry + 968).toNat - 3352
            rw [argsFmt.stack, hRegsP.sp, hGSp, bv_sub_sub_lit, bv_sub_sub_enc]; simp only [BitVec.reduceToNat, Nat.reduceAdd]
            rw [pP.window.at_ (by decide : 4776 ≤ 32712)]
            have := pP.window.low; omega
        obtain ⟨pFmt, _, _, _, _, exFmt⟩ := encodeAfterPureWrites pP exP stdioP inputP taskP
          hSavedP.arr (fun _ => hTokOwned2) (fun _ => hScrOwned2) (fun _ => hApPAll) hFrFmt hWFmtPure
        obtain ⟨hSortedFmt, hPtrsFmt, _, hVocFmt, _, hIdxFmt, hCntFmt, hRecFmt, _⟩ :=
          sortedOfPureWrites pP exP hSavedP.arr hTokOwned2 (fun _ => hScrOwned2) (fun _ => hApP)
            hVocP hScoP hIdxSlotP hSortedNz2 hFrFmt hWFmtPure hSortedP hPtrsP
        have hSpFmt : word oFmt.values 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := by
          rw [abiFmt.2.1, show (pairCall vP wFmt mP aId bId).rsp = word vP 4 - 8 from argsFmt.stack,
            BitVec.sub_add_cancel, hRegsP.sp, hGSp]
        have hObjFmt : word oFmt.values 13 = mainBase entry + 368 :=
          abiFmt.2.2.2.2.2.1.trans ((congrArg (Value.get 64) (argsFmt.kept.get 13 (by decide) (by decide))).trans (hRegsP.object.trans hGObj))
        have hBufFmt : word oFmt.values 12 = scratch :=
          abiFmt.2.2.2.2.1.trans ((congrArg (Value.get 64) (argsFmt.kept.get 12 (by decide) (by decide))).trans (hRegsP.buf.trans hGBuf))
        exact searchMemory (site := .merge) pFmt exFmt.mainHeap.inv hSpFmt hObjFmt
          hVocFmt hIdxFmt hCntFmt hSortedNz2 hSortedOwned2 hRecFmt hSortedFmt hPtrsFmt
          hStrFmt (.inr ⟨scratch, hBufFmt, hScrOwned2, Nat.le_trans (pairFits haId hbId) (by decide)⟩)
      score := fun vSc mSc idx hRegsSc hFrSc hIdxLt hAxSc => by
        have hWPure := mergeWrites_pure p3.window hTokNz2 hONz g hGSp hGBuf hGArr hGNum
        obtain ⟨pSc, _, _, _, _, exSc⟩ := encodeAfterPureWrites p3 ex3 stdio3 input3 task3
          hSaved3.arr (fun _ => hTokOwned2) (fun _ => hScrOwned2) (fun _ => hAp3All) hFrSc hWPure
        obtain ⟨_, _, _, _, hScoSc, _, _, hRecSc, _⟩ :=
          sortedOfPureWrites p3 ex3 hSaved3.arr hTokOwned2 (fun _ => hScrOwned2) (fun _ => hAp3)
            hVoc3 hSco3 hIdx3 hSortedNz2 hFrSc hWPure hSorted3 hPtrs3
        have hObj8 : word vSc 13 + 8 = (mainBase entry + 968) - BitVec.ofNat 64 592 := by
          rw [hRegsSc.object, hGObj, bv_add_lit_add_lit]; exact bv_add_lit_eq_sub968 _ 376 592 (by decide)
        have hSp4 : word vSc 4 + 4 = (mainBase entry + 968) - BitVec.ofNat 64 3444 := by
          rw [hRegsSc.sp, hGSp]; exact bv_sub_add_lit _ 3448 4 (by decide)
        have hSp8 : word vSc 4 + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3440 := by
          rw [hRegsSc.sp, hGSp]; exact bv_sub_add_lit _ 3448 8 (by decide)
        have hScoRd : Readable mSc t2.scores 128000 := (FileHeap.allocationAccess exSc.mainHeap.inv hRecSc.scores).1
        have hScoAddr : scoreAddr vSc mSc = t2.scores + BitVec.ofNat 64 (4 * idx) := by
          unfold scoreAddr
          rw [hRegsSc.object, hGObj, bv_add_lit_add_lit, hScoSc, hAxSc, signExtend32_64_shl2_er hIdxLt]
        refine {
          table := by rw [hObj8]; exact pSc.window.readAt (by decide) (by decide)
          score := by
            rw [hScoAddr]
            have hA := toNat_add_ofNat hScoRd.1 (by omega : 4 * idx < 128000)
            exact hScoRd.sub (by omega) (by omega)
          old := by rw [hSp8]; exact pSc.window.readAt (by decide) (by decide)
          id := by rw [hSp4]; exact pSc.window.readAt (by decide) (by decide)
          saveId := by rw [hSp4]; exact pSc.window.writeAt (by decide) (by decide)
          saveScore := by rw [hSp8]; exact pSc.window.writeAt (by decide) (by decide)
          masks := mxcsrMasks_of_controls (hRegsSc.controls.trans hGCtrl) hMxcsrCaller
        }
    }
  have hMergeArea : MergeArea g :=
    ⟨hMergeRoom, hGArr.symm ▸ writable_congr_code_er p3.layout.codeEq hTokAcc3.2,
     by rw [hGNum, hCntEq]; exact p3.window.writeAt (by decide) (by decide),
     by rw [hGNum, hGArr]; exact p3.window.injective.apart (by omega) hTokAcc3.1.1
          (allocApartStack_enc p3 ex3.mainHeap.inv hTokOwned2 (by dsimp only; omega) (by dsimp only; omega)).symm,
     p3.window.injective⟩
  have hTextApart : TextApart g mBody (word wBody 3) (91 :: bs) := by
    intro r hr
    rw [hTextBody]
    have hF := mergeWrites_frameSafe p3 ex3.mainHeap.inv hTokOwned2 hONz hScrOwned2 g hGSp hGBuf hGArr hGNum
      r (g.inputWritesWithin hr)
    have hSub : Within (Alloc.sp (chatCaller entry) + 1168, (91 :: bs).length + 1)
        ((mainBase entry + 968) - BitVec.ofNat 64 3256, 2288) := by
      unfold Within; dsimp only; rw [hRendNat, p3.window.at_ (by decide : 3256 ≤ 32712)]
      rw [hBytesEq] at hBytesLen; omega
    exact p3.window.injective.apart (by rw [hBytesEq] at hBytesLen; omega) hF.1
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ hF.2.2.2)
  refine ⟨hDfBody0, hInputRoom, hMergeArea, hTextApart, hBytesEq ▸ hBytesLen, ?_, ?_⟩
  · -- `eos` preserved across `g.mergeWrites`
    intro mE _gE hFrE
    have hSavedE := encodeFrameSaved_of_kept p3 hOuterRsp hUserFit hBytesLen hSaved3 hFrE
      (mergeWrites_frameSafe p3 ex3.mainHeap.inv hTokOwned2 hONz hScrOwned2 g hGSp hGBuf hGArr hGNum)
    have hEq436 : g.sp + 12 = (mainBase entry + 968) - BitVec.ofNat 64 3436 := by
      rw [hGSp]; exact bv_sub_add_lit _ 3448 12 (by decide)
    rw [hEq436]
    exact ⟨hFrE.readable (p3.window.readAt (by decide) (by decide)), hSavedE.eos⟩
  · -- `release : ReleaseAt` → tail `free(scratch)` → `CallerFrame`
    intro wRel mRel idsRel hMergeSt
    have hWPure := mergeWrites_pure p3.window hTokNz2 hONz g hGSp hGBuf hGArr hGNum
    obtain ⟨pRel, stdioRel, inputRel, hSpentRel, taskRel, exRel⟩ :=
      encodeAfterPureWrites p3 ex3 stdio3 input3 task3 hSaved3.arr (fun _ => hTokOwned2)
        (fun _ => hScrOwned2) (fun _ => hAp3All) hMergeSt.frame hWPure
    obtain ⟨_, _, _, hVocRel, hScoRel, hIdxRel, _, _, hApRelOf3⟩ :=
      sortedOfPureWrites p3 ex3 hSaved3.arr hTokOwned2 (fun _ => hScrOwned2) (fun _ => hAp3)
        hVoc3 hSco3 hIdx3 hSortedNz2 hMergeSt.frame hWPure hSorted3 hPtrs3
    have hApRel := hApRelOf3 scratch hAp3
    have hApRelAll : ∀ (t' : Llama2c.BuildTokenizer.Tables) (s' : BitVec 64),
        memLoad mRel (mainBase entry + 368) 64 = t'.vocab →
        memLoad mRel (mainBase entry + 376) 64 = t'.scores →
        memLoad mRel (mainBase entry + 384) 64 = s' →
        MainHeapApartFrom entry mRel t' s' scratch := by
      intro t' s' hv' hs' hi'
      have hVEq : t'.vocab = t2.vocab := hv'.symm.trans hVocRel
      have hSEq : t'.scores = t2.scores := hs'.symm.trans hScoRel
      have hIEq : s' = sorted2 := hi'.symm.trans hIdxRel
      subst hIEq
      exact ⟨hApRel.1, hVEq.symm ▸ hApRel.2.1, hSEq.symm ▸ hApRel.2.2.1, hApRel.2.2.2.1,
        fun j hj => by unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell; rw [hVEq]; exact hApRel.2.2.2.2.1 j hj,
        hApRel.2.2.2.2.2.1, hApRel.2.2.2.2.2.2⟩
    have hSavedRel : EncodeFrameSaved entry outer tokens bytes user mRel :=
      encodeFrameSaved_of_kept p3 hOuterRsp hUserFit hBytesLen hSaved3 hMergeSt.frame
        (mergeWrites_frameSafe p3 ex3.mainHeap.inv hTokOwned2 hONz hScrOwned2 g hGSp hGBuf hGArr hGNum)
    have hSpRel : word wRel 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := hMergeSt.regs.sp.trans hGSp
    have hRelRoom : ReleaseRoom outer wRel mRel := by
      refine {
        reads := fun off hoff => by
          rw [hSpRel]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl
          all_goals (rw [bv_sub_add_lit _ 3448 _ (by decide)]; exact pRel.window.readAt (by decide) (by decide))
        stack := by rw [hSpRel, hOuterRsp]; exact bv_sub_add_lit _ 3448 88 (by decide)
        ret := hSavedRel.ret
        bx := by rw [hSpRel, bv_sub_add_lit _ 3448 40 (by decide)]; exact hSavedRel.bx
        bp := by rw [hSpRel, bv_sub_add_lit _ 3448 48 (by decide)]; exact hSavedRel.bp
        r12 := by rw [hSpRel, bv_sub_add_lit _ 3448 56 (by decide)]; exact hSavedRel.r12
        r13 := by rw [hSpRel, bv_sub_add_lit _ 3448 64 (by decide)]; exact hSavedRel.r13
        r14 := by rw [hSpRel, bv_sub_add_lit _ 3448 72 (by decide)]; exact hSavedRel.r14
        r15 := by rw [hSpRel, bv_sub_add_lit _ 3448 80 (by decide)]; exact hSavedRel.r15
        controls := (hMergeSt.regs.controls.trans hGCtrl).trans hOuterCtrl.symm
      }
    refine ⟨hRelRoom, hGArr, by change _ = Alloc.sp a.caller + 92; rw [hAct.1]; exact hGNum,
      by change tokens ≠ word wRel 12; rw [hMergeSt.regs.buf, hGBuf]; exact fun h => hApRel.2.2.2.2.2.1 (hSavedRel.arr ▸ hTokNz2) (hSavedRel.arr.symm ▸ h), ?_⟩
    intro wFree argsFree
    let dFree : Call := ⟨wFree, mRel⟩
    let hcFree : HeapCall := ⟨dFree, heapEnv l, H2, 0x418078, encodeFreeKeep entry⟩
    have hFreeSp : dFree.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := argsFree.stack.trans hOuterRsp
    have hFreeRet : dFree.Returnable :=
      ⟨by rw [hFreeSp]; exact pRel.window.readAt (by decide) (by decide), argsFree.ret.symm ▸ hOuterRetLow⟩
    have hFreeFs : word dFree.args 53 = 0x418078 :=
      fs_of_savedControls_er (argsFree.saved.2.2.2.2.2.2.trans hOuterCtrl) hFsCaller
    have hFreeDf : dFree.args[22].get 1 = 0 := by
      change wFree[22].get 1 = 0; rw [argsFree.df]; exact hMergeSt.regs.df
    have hFreeAlign : dFree.rsp.toNat % 16 = 8 := by
      rw [hFreeSp, pRel.window.at_ (by decide : 3360 ≤ 32712)]; have := pRel.abi; omega
    have hFreePtr : word wFree 7 = scratch := argsFree.pointer.trans (hMergeSt.regs.buf.trans hGBuf)
    have hPreFree : (freeSpec replyRule).pre hcFree wFree mRel := by
      refine ⟨?_, .inr ⟨57, hFreePtr.symm ▸ hScrOwned2⟩, heapReplyRule _⟩
      exact encodeHeapPre_gen (rspOff := 3360) (keepOff := 3352) (keepLen := 3408)
        (depth := freeScratch) (request := none)
        pRel exRel.mainHeap stdioRel rfl hFreeSp (by unfold freeScratch; decide) (by decide) (by decide)
        hFreeRet hFreeFs hFreeDf hFreeAlign (fun _ h => nomatch h)
    refine ⟨hFreePtr, ?_, hTokOwned2,
      hGNum.symm ▸ encodeFreeKeep_count_covered entry, ?_⟩
    · change (freeSpec replyRule).pre ⟨dFree,a.env,H2,0x418078,encodeFreeKeep entry⟩ wFree mRel
      rwa [hAct.2.2.2.1]
    intro oF HF postF hAllocsF hKeptF
    change HeapPost ⟨dFree,a.env,H2,0x418078,encodeFreeKeep entry⟩ oF HF freeScratch none at postF
    rw [hAct.2.2.2.1] at postF
    have hScrFloorFree : 0x419000 ≤ (scratchBase hcFree freeScratch).toNat := by
      change 0x419000 ≤ (dFree.rsp - BitVec.ofNat 64 freeScratch).toNat
      rw [hFreeSp, bv_sub_sub_enc, pRel.window.at_ (by unfold freeScratch; decide)]
      exact Nat.le_trans pRel.layout.stackBase (Nat.sub_le_sub_left (by decide) _)
    have hSurviveF : ∀ x ∈ H2.allocs, x.1 ≠ scratch → x ∈ HF.allocs ∧ x ∈ HF.allocs := fun x hx hne => by
      have hIn : x ∈ HF.allocs := by
        rw [hAllocsF, List.mem_filter]; refine ⟨hx, ?_⟩
        change (x.1 != word wFree 7) = true; rw [hFreePtr]; exact bne_iff_ne.mpr hne
      exact ⟨hIn, hIn⟩
    obtain ⟨pF, stdioF, inputF, hSpentF, taskF, exF⟩ :=
      encodeAfterHeapPost (keepOff := 3352) (keepLen := 3408) (depth := freeScratch) (need' := remNeed)
        (request := none) (A := HF.allocs) (skip := scratch)
        pRel exRel stdioRel inputRel taskRel rfl rfl (by decide) hScrFloorFree postF hKeptF
        hSurviveF (.inr hApRelAll) (by dsimp only; omega)
    have hSortedF : memLoad oF.store (word (chatCaller entry).args 6 + 16) 64 ≠ 0 := by
      rw [hTokObjArg, bv_add_lit_add_lit]
      have hMemBand : ((mainBase entry + 968) - BitVec.ofNat 64 3352, 3408) ∈ encodeFreeKeep entry :=
        List.mem_cons_of_mem _ List.mem_cons_self
      have hL := memLoad_of_bytesKept_sub_enc (bits := 64) postF.keep hMemBand (bv_384_of_3352_2768 (mainBase entry)) (by decide)
      rw [hL, hIdxRel]; exact hSortedNz2
    exact ⟨pipePhase, oF.store, user,
      v5CallerFrame_of_free hAct hUserFit hPersEq hSavedRel postF.keep pF stdioF inputF taskF
        (by rw [hSpentF, hSpentRel]; exact hSpentLe3)
        (hHeapFacts oF.store HF exF.mainHeap exF.sortedValid) exF.dataRoom hSortedF⟩

private theorem v5ScratchAt_of_state
    {l : Launch} {entry : KernelState} {H : HeapState} {m : KernelData}
    {pipePhase : ChatInputPhase} {need remNeed : Nat}
    {a : Public.Activation} {tokens : BitVec 64} {s : Prompt.Site} {pos : Nat}
    {vCaller : Regs} {mBefore : KernelData} {bytes user : List UInt8}
    {outer c : Call}
    (hAct : a.caller = chatCaller entry ∧ a.launch = l ∧ a.tid = l.tid ∧
      a.env = heapEnv l ∧ a.files = [] ∧ a.tp = 0x418078)
    (hOuterRsp : outer.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hOuterRetLow : outer.ret.toNat < Memory.userLimit)
    (hTokObjArg : word (chatCaller entry).args 6 = mainBase entry + 368)
    (hFsCaller : word (chatCaller entry).args 53 = 0x418078)
    (hMxcsrCaller : ((chatCaller entry).args[39].get 32).extractLsb' 7 6 = 63)
    (hOuterCtrl : savedControls outer.args = savedControls (chatCaller entry).args)
    (hUserFit : user.length < 512)
    (hBytes : ∃ bs, bytes = 91 :: bs ∧ bytes.length + 2 ≤ 1152)
    (hMemC : c.mem = m)
    (hSpC : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3448)
    (hTextC : word c.args 3 = Alloc.sp (chatCaller entry) + 1168)
    (hArrC : word c.args 5 = tokens)
    (hObjC : word c.args 13 = mainBase entry + 368)
    (hNumC : word c.args 14 = Alloc.sp (chatCaller entry) + 92)
    (hBosC : (word c.args 15).setWidth 8 = 1)
    (hCtrlC : savedControls c.args = savedControls (chatCaller entry).args)
    (hDfC : c.args[22].get 1 = 0)
    (hSortedNz : memLoad m (mainBase entry + 384) 64 ≠ 0)
    (p : ChatPersistent l entry m)
    (ex : ChatEncodeExtras l entry m H need)
    (hNeed57 : Budget.need 57 + remNeed ≤ need)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input : ChatInputAt l { l.initial with external := m } pipePhase)
    (task : CallsTaskEntry m l.tid)
    (hSpentLe : Loop.pipeSpent l m ≤ Loop.pipeSpent l outer.mem)
    (hSaved : EncodeFrameSaved entry outer tokens bytes user m)
    (hPersEq : a.persistent = ChatPersistent l entry)
    (hHeapFacts : ∀ m' H', MainHeapState l entry m' H' → SortedValid entry m' → a.heapFacts m' H') :
    let pc : ChatCall := ⟨l, a.loop tokens, outer, s, vCaller, mBefore, bytes, pos, Public.history, a.persistent, remNeed⟩
    ScratchAt pc c := by
  exact (selectedScratchAt (s := s) (pos := pos) (vCaller := vCaller) (mBefore := mBefore)
    hAct hOuterRsp hOuterRetLow hTokObjArg hFsCaller hMxcsrCaller hOuterCtrl hUserFit hBytes
    hMemC hSpC hTextC hArrC hObjC hNumC hBosC hCtrlC hDfC hSortedNz p ex hNeed57 stdio input
    task hSpentLe hSaved hPersEq hHeapFacts).forget (fun h => h.2.forget)

/-! ### First-call sorted-index allocation and `qsort` -/

theorem selectedIndexAt
    {l : Launch} {entry : KernelState} {H : HeapState} {m : KernelData}
    {pipePhase : ChatInputPhase} {need remNeed : Nat}
    {a : Public.Activation} {tokens : BitVec 64} {s : Prompt.Site} {pos : Nat}
    {vCaller : Regs} {mBefore : KernelData} {bytes user : List UInt8}
    {outer c : Call}
    (hAct : a.caller = chatCaller entry ∧ a.launch = l ∧ a.tid = l.tid ∧
      a.env = heapEnv l ∧ a.files = [] ∧ a.tp = 0x418078)
    (hOuterRsp : outer.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hFsCaller : word (chatCaller entry).args 53 = 0x418078)
    (hUserFit : user.length < 512)
    (hBytes : ∃ bs, bytes = 91 :: bs ∧ bytes.length + 2 ≤ 1152)
    (hMemC : c.mem = m)
    (hSpC : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3448)
    (hTextC : word c.args 3 = Alloc.sp (chatCaller entry) + 1168)
    (hArrC : word c.args 5 = tokens)
    (hObjDiC : word c.args 7 = mainBase entry + 368)
    (hObjC : word c.args 13 = mainBase entry + 368)
    (hNumC : word c.args 14 = Alloc.sp (chatCaller entry) + 92)
    (hBosC : (word c.args 15).setWidth 8 = 1)
    (hCtrlC : savedControls c.args = savedControls (chatCaller entry).args)
    (hDfC : c.args[22].get 1 = 0)
    (hSortedZero : memLoad m (mainBase entry + 384) 64 = 0)
    (p : ChatPersistent l entry m)
    (ex : ChatEncodeExtras l entry m H need)
    (hNeedBoth : Budget.need 512000 + Budget.need 57 + remNeed ≤ need)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input : ChatInputAt l { l.initial with external := m } pipePhase)
    (task : CallsTaskEntry m l.tid)
    (hSpentLe : Loop.pipeSpent l m ≤ Loop.pipeSpent l outer.mem)
    (hSaved : EncodeFrameSaved entry outer tokens bytes user m) :
    let pc : ChatCall := ⟨l, a.loop tokens, outer, s, vCaller, mBefore, bytes, pos, Public.history, a.persistent, remNeed⟩
    SelectedEncode.Malloc l entry H .index c (fun K out =>
      SelectedEncode.MallocFrame pc entry user pipePhase K (Budget.need 57 + remNeed) out ∧
        ∃ t, SelectedEncode.IndexReturn pc entry user pipePhase K out t) := by
  intro pc
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hSpM8 : c.rsp - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3456 := by rw [hSpC]; exact bv_sub_sub_lit _ 3448 8
  have hSpP4 : c.rsp + 4 = (mainBase entry + 968) - BitVec.ofNat 64 3444 := by rw [hSpC]; exact bv_sub_add_lit _ 3448 4 (by decide)
  have hObj24 : word c.args 7 + 24 = (mainBase entry + 968) - BitVec.ofNat 64 576 := by
    rw [hObjDiC, bv_add_lit_add_lit]; exact bv_add_lit_eq_sub968 _ 392 576 (by decide)
  obtain ⟨_, _, _, _, _, ht0Cnt, _, _, _, _⟩ := ex.mainHeap.tokenizer
  have hAllocRoom : AllocRoom .index c := by
    refine ⟨by rw [hMemC, hSpM8]; exact p.window.writeAt (by decide) (by decide),
      by rw [hMemC, hObj24]; exact p.window.readAt (by decide) (by decide),
      by rw [hMemC, hObjDiC, bv_add_lit_add_lit]; exact ht0Cnt,
      by rw [hMemC, hSpP4]; exact p.window.writeAt (by decide) (by decide)⟩
  refine ⟨hAllocRoom, ?_⟩
  intro wMalloc argsMalloc
  let dIdx := Allocation.index.child c wMalloc
  have hPrepFr : KeptBytes m (Allocation.index.prepared c) [(c.rsp + 4, 4)] :=
    hMemC ▸ Allocation.frame .index c
  have hPushFr : KeptBytes (Allocation.index.prepared c) dIdx.mem [(c.rsp - 8, 8)] :=
    KeptBytes.store _ (c.rsp - 8) Allocation.index.guard
  have hPrepPush : KeptBytes m dIdx.mem [(c.rsp + 4, 4), (c.rsp - 8, 8)] := hPrepFr.trans hPushFr
  have hPrepPure : ∀ w ∈ [(c.rsp + 4, 4), (c.rsp - 8, 8)], EncodePureWrite entry tokens 0 w := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · left; dsimp only; rw [hSpP4, p.window.at_ (by decide : 3444 ≤ 32712)]; omega
    · left; dsimp only; rw [hSpM8, p.window.at_ (by decide : 3456 ≤ 32712)]; omega
  obtain ⟨p1, stdio1, input1, hSpent1, task1, ex1⟩ :=
    encodeAfterPureWrites (scratch := 0) p ex stdio input task hSaved.arr (tokOwned_of_extras ex hSaved.arr)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) hPrepPush hPrepPure
  have hSaved1 : EncodeFrameSaved entry outer tokens bytes user dIdx.mem :=
    encodeFrameSaved_of_kept p hOuterRsp hUserFit hBytes.choose_spec.2 hSaved hPrepPush (fun w hw => by
      have h444 := p.window.at_ (by decide : 3444 ≤ 32712)
      have h456 := p.window.at_ (by decide : 3456 ≤ 32712)
      have h436 := p.window.at_ (by decide : 3436 ≤ 32712)
      have h408 := p.window.at_ (by decide : 3408 ≤ 32712)
      have h256 := p.window.at_ (by decide : 3256 ≤ 32712)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨by dsimp only; rw [hSpP4]; omega, .inr (by dsimp only; rw [hSpP4]; omega),
          .inr (by dsimp only; rw [hSpP4]; omega), .inr (by dsimp only; rw [hSpP4]; omega)⟩
      · exact ⟨by dsimp only; rw [hSpM8]; omega, .inr (by dsimp only; rw [hSpM8]; omega),
          .inr (by dsimp only; rw [hSpM8]; omega), .inr (by dsimp only; rw [hSpM8]; omega)⟩)
  have hSpillD : memLoad dIdx.mem (c.rsp + 4) 32 = 32000 := by
    have h1 : memLoad (Allocation.index.prepared c) (c.rsp + 4) 32 = 32000 := by
      change memLoad (memStore c.mem (c.rsp + 4) (32000 : BitVec 32)) (c.rsp + 4) 32 = 32000
      exact memLoad_memStore_kernel Img.image.code c.mem _ (by decide) (by decide) _
        (by rw [hMemC, hSpP4]; exact p.window.writeAt (by decide) (by decide))
    have h444 := p.window.at_ (by decide : 3444 ≤ 32712)
    have h456 := p.window.at_ (by decide : 3456 ≤ 32712)
    refine (hPushFr.load_disj (p.window.injective.of_space hPrepFr.space) (by rw [hSpP4]; omega) (fun u hu => ?_)).trans h1
    obtain rfl := List.mem_singleton.mp hu
    exact ⟨by dsimp only; rw [hSpM8]; omega, .inr (by dsimp only; rw [hSpP4, hSpM8]; omega)⟩
  have hDIdxSp : dIdx.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3456 := argsMalloc.sp.trans hSpM8
  have hDIdxRet : dIdx.Returnable := by
    have hG := Allocation.returnWord hAllocRoom argsMalloc
    exact ⟨by rw [hDIdxSp]; exact p1.window.readAt (by decide) (by decide),
      hG ▸ (by decide : (0x4049cd : Ptr).toNat < Memory.userLimit)⟩
  have hDIdxFs : word dIdx.args 53 = 0x418078 := by
    change Value.get 64 wMalloc[53] = _
    rw [argsMalloc.live.2.get 53 (by decide) (by decide)]
    exact fs_of_savedControls_er hCtrlC hFsCaller
  have hDIdxDf : dIdx.args[22].get 1 = 0 := by
    change wMalloc[22].get 1 = 0
    rw [argsMalloc.live.2.get 22 (by decide) (by decide)]; exact hDfC
  have hDIdxAlign : dIdx.rsp.toNat % 16 = 8 := by
    rw [hDIdxSp, p1.window.at_ (by decide : 3456 ≤ 32712)]; have := p1.abi; omega
  have hDIdxReq : (word dIdx.args 7).toNat = 512000 := by
    change (word wMalloc 7).toNat = 512000; rw [argsMalloc.bytes]; rfl
  let hcIdx : HeapCall := ⟨dIdx, heapEnv l, H, 0x418078, encodeMallocKeep entry⟩
  have hPreIdx : Llama2c.BuildTokenizer.Build.allocSpec.pre hcIdx wMalloc dIdx.mem := by
    refine ⟨?_, heapReplyRule _⟩
    exact encodeHeapPre_gen (rspOff := 3456) (keepOff := 3448) (keepLen := 3504)
      (depth := stackScratch) (request := some (word dIdx.args 7).toNat)
      p1 ex1.mainHeap stdio1 rfl hDIdxSp (by unfold stackScratch; decide) (by decide) (by decide)
      hDIdxRet hDIdxFs hDIdxDf hDIdxAlign (fun n hn _ => by
        have hEqN : n = 512000 := (Option.some.inj hn).symm.trans hDIdxReq
        subst hEqN
        exact fun proc lim hp hl => Nat.le_trans (Nat.add_le_add_left (by omega : Budget.need 512000 ≤ need) _)
          (ex1.dataRoom proc lim hp hl))
  refine ⟨hPreIdx, ?_⟩
  intro o H2 result
  change SelectedEncode.MallocResult hcIdx o H2 at result
  obtain ⟨post2, keptA2, allocCase2⟩ := result
  have hScrFloorIdx : 0x419000 ≤ (scratchBase hcIdx stackScratch).toNat := by
    change 0x419000 ≤ (dIdx.rsp - BitVec.ofNat 64 stackScratch).toNat
    rw [hDIdxSp, bv_sub_sub_enc, p1.window.at_ (by unfold stackScratch; decide)]
    exact Nat.le_trans p1.layout.stackBase (Nat.sub_le_sub_left (by decide) _)
  have hSurvive2 : ∀ x ∈ H.allocs, x.1 ≠ 0 → x ∈ H2.allocs ∧ x ∈ H.allocs := fun x hx _ => by
    rcases allocCase2 with ⟨_, hEqH⟩ | ⟨_, hEqH, _, _⟩
    · exact ⟨hEqH.symm ▸ hx, hx⟩
    · exact ⟨hEqH.symm ▸ List.mem_cons_of_mem _ hx, hx⟩
  obtain ⟨p2, stdio2, input2, hSpent2, task2, ex2⟩ :=
    encodeAfterHeapPost (keepOff := 3448) (keepLen := 3504) (depth := stackScratch) (need' := Budget.need 57 + remNeed)
      (request := some (word dIdx.args 7).toNat) (A := H.allocs) (skip := 0)
      p1 ex1 stdio1 input1 task1 rfl rfl (by decide) hScrFloorIdx post2 keptA2 hSurvive2 (.inl rfl)
      (by rw [hDIdxReq]; dsimp only; omega)
  have hSaved2 : EncodeFrameSaved entry outer tokens bytes user o.store :=
    encodeFrameSaved_of_keepBand (keepOff := 3448) (keepLen := 3504) p1 p2 hOuterRsp hUserFit
      hBytes.choose_spec.2 hSaved1 post2.keep (by simp [hcIdx, encodeMallocKeep]) (by decide)
  have hSpentLe2 : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l outer.mem :=
    by rw [hSpent2, hSpent1]; exact hSpentLe
  have hRet2 := post2.returns
  have hSpO : word o.values 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := by
    rw [hRet2.2.1, hDIdxSp]; exact bv_sub_add_lit _ 3456 8 (by decide)
  have hKeepC : ∀ j, j ∈ ([3, 5, 13, 14, 15] : List Nat) → (hj : j < Reg.count) → word wMalloc j hj = word c.args j hj :=
    fun j hj _ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact congrArg (Value.get 64) (argsMalloc.live.2.get _ (by decide) (by decide))
  have hTextO : word o.values 3 = Alloc.sp (chatCaller entry) + 1168 :=
    hRet2.2.2.1.trans ((hKeepC 3 (by decide) (by decide)).trans hTextC)
  have hArrO : word o.values 5 = tokens :=
    hRet2.2.2.2.1.trans ((hKeepC 5 (by decide) (by decide)).trans hArrC)
  have hR12O : word o.values 12 = 32000 := by
    refine hRet2.2.2.2.2.1.trans ?_
    change Value.get 64 wMalloc[12] = 32000; rw [argsMalloc.live.1]; rfl
  have hObjO : word o.values 13 = mainBase entry + 368 :=
    hRet2.2.2.2.2.2.1.trans ((hKeepC 13 (by decide) (by decide)).trans hObjC)
  have hNumO : word o.values 14 = Alloc.sp (chatCaller entry) + 92 :=
    hRet2.2.2.2.2.2.2.1.trans ((hKeepC 14 (by decide) (by decide)).trans hNumC)
  have hBosO : (word o.values 15).setWidth 8 = 1 := by
    have h15 : word o.values 15 = word c.args 15 := hRet2.2.2.2.2.2.2.2.1.trans (hKeepC 15 (by decide) (by decide))
    rw [h15]; exact hBosC
  have hCtrlO : savedControls o.values = savedControls (chatCaller entry).args := by
    have hCtrlW : savedControls wMalloc = savedControls c.args :=
      savedControls_of_eq (congrArg (Value.get 64) (argsMalloc.live.2.get 53 (by decide) (by decide)))
        (congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32))
          (argsMalloc.live.2.get 39 (by decide) (by decide)))
    exact hRet2.2.2.2.2.2.2.2.2.trans (hCtrlW.trans hCtrlC)
  have hDfO : o.values[22].get 1 = 0 := post2.df
  obtain ⟨t2, s2, ht21, ht22, ht23, ht24, ht2Rec, ht2Idx, _, _⟩ := ex2.mainHeap.tokenizer
  have hS2Zero : s2 = 0 := by
    have hS1 : memLoad dIdx.mem (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 := by
      have hEq384 : mainBase entry + 384 = (mainBase entry + 968) - BitVec.ofNat 64 584 := bv_add_lit_eq_sub968 _ 384 584 (by decide)
      rw [hEq384]
      apply hPrepPush.load_disj p.window.injective (by rw [p.window.at_ (by decide : 584 ≤ 32712)]; omega)
      intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      have h584 := p.window.at_ (by decide : 584 ≤ 32712)
      rcases hu with rfl | rfl
      · have h444 := p.window.at_ (by decide : 3444 ≤ 32712)
        exact ⟨by dsimp only; rw [hSpP4]; omega, .inr (by dsimp only; rw [hSpP4]; omega)⟩
      · have h456 := p.window.at_ (by decide : 3456 ≤ 32712)
        exact ⟨by dsimp only; rw [hSpM8]; omega, .inr (by dsimp only; rw [hSpM8]; omega)⟩
    have hS2 : memLoad o.store (mainBase entry + 384) 64 = memLoad dIdx.mem (mainBase entry + 384) 64 :=
      memLoad_of_bytesKept_sub_enc post2.keep (base := (mainBase entry + 968) - BitVec.ofNat 64 3448) (len := 3504)
        (by simp [hcIdx, encodeMallocKeep]) (bv_sub_add_3448_2864 _) (by decide)
    exact ht23.symm.trans (hS2.trans (hS1.trans hSortedZero))
  subst hS2Zero
  have hLow2 := p2.window.low; have hHi2 := p2.window.high
  have hObj16Eq : word o.values 13 + 16 = mainBase entry + 384 := by rw [hObjO, bv_add_lit_add_lit]
  have hObjEq600 : mainBase entry + 368 = (mainBase entry + 968) - BitVec.ofNat 64 600 := bv_add_lit_eq_sub968 _ 368 600 (by decide)
  have hObj16Eq584 : mainBase entry + 384 = (mainBase entry + 968) - BitVec.ofNat 64 584 := bv_add_lit_eq_sub968 _ 384 584 (by decide)
  have hSpillO : memLoad o.store (word o.values 4 + 4) 32 = 32000 := by
    have hEq : word o.values 4 + 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448 + BitVec.ofNat 64 4 := by
      rw [hSpO]; rfl
    have hL := memLoad_of_bytesKept_sub_enc post2.keep (base := (mainBase entry + 968) - BitVec.ofNat 64 3448) (len := 3504) (bits := 32)
      (by simp [hcIdx, encodeMallocKeep]) hEq (by decide)
    have hAddr : word o.values 4 + 4 = c.rsp + 4 := by rw [hSpO, hSpC]
    exact hL.trans (hAddr ▸ hSpillD)
  let outCall : Call := ⟨o.values, o.store⟩
  have hIdxRoom : IndexReturnRoom outCall t2 := {
    spill := by
      change Readable o.store (word o.values 4 + 4) 4
      rw [hSpO, bv_sub_add_lit _ 3448 4 (by decide)]; exact p2.window.readAt (by decide) (by decide)
    size := hSpillO
    slot := by
      change Writable Img.image.code o.store (word o.values 13 + 16) 8
      rw [hObj16Eq, hObj16Eq584]; exact p2.window.writeAt (by decide) (by decide)
    table := by
      change Readable o.store (word o.values 13) 8
      rw [hObjO, hObjEq600]; exact p2.window.readAt (by decide) (by decide)
    vocab := by change memLoad o.store (word o.values 13) 64 = t2.vocab; rw [hObjO]; exact ht21
    apart := by
      change Apart o.store (word o.values 13) 8 (word o.values 13 + 16) 8
      rw [hObj16Eq, hObjO, hObjEq600, hObj16Eq584]
      have h600 := p2.window.at_ (by decide : 600 ≤ 32712)
      have h584 := p2.window.at_ (by decide : 584 ≤ 32712)
      exact p2.window.injective.apart (by omega) (by omega) (.inl (by dsimp only; omega))
    count := hR12O
  }
  have hInstFr : KeptBytes o.store (installed outCall) [(mainBase entry + 384, 8)] := by
    unfold installed; change KeptBytes o.store (memStore o.store (word o.values 13 + 16) (word o.values 0)) _
    rw [hObj16Eq]; exact KeptBytes.store ..
  refine ⟨⟨hSaved2, p2, ex2, stdio2, input2, task2, hSpentLe2⟩, t2, hIdxRoom, ?_, ?_⟩
  · -- Failure (`word o.values 0 = 0`): `Readable (installed outCall) t2.vocab 8 ∧ FaultRoom`
    intro _
    have hVocRd : Readable o.store t2.vocab 8 :=
      (FileHeap.allocationAccess ex2.mainHeap.inv ht2Rec.vocab).1.sub (Nat.le_refl _) (by omega)
    have hSpentInst : Loop.pipeSpent l (installed outCall) = Loop.pipeSpent l o.store := by
      obtain ⟨_, hEqInst⟩ := hInstFr.eq
      have hStaticEq {u : Ptr} (hu : Within (u, 8) (0x416fa0, 0x1220)) :
          memLoad (installed outCall) u 64 = memLoad o.store u 64 := by
        have hHuHi : u.toNat + 8 ≤ 0x419000 := Nat.le_trans hu.2 (by decide)
        apply hInstFr.load_disj p2.window.injective (Nat.le_trans hHuHi (by decide))
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        have h584 := p2.window.at_ (by decide : 584 ≤ 32712)
        have hSb2 := p2.layout.stackBase
        exact ⟨by dsimp only; rw [hObj16Eq584]; omega, .inl (by dsimp only; rw [hObj16Eq584]; omega)⟩
      have o40 : memLoad (installed outCall) (stdout + 40) 64 = memLoad o.store (stdout + 40) 64 := hStaticEq (by unfold Within; decide)
      have o56 : memLoad (installed outCall) (stdout + 56) 64 = memLoad o.store (stdout + 56) 64 := hStaticEq (by unfold Within; decide)
      have e40 : memLoad (installed outCall) (stderr + 40) 64 = memLoad o.store (stderr + 40) 64 := hStaticEq (by unfold Within; decide)
      have e56 : memLoad (installed outCall) (stderr + 56) 64 = memLoad o.store (stderr + 56) 64 := hStaticEq (by unfold Within; decide)
      dsimp only [stdout, stderr] at o40 o56 e40 e56
      unfold Loop.pipeSpent pipeWritten stdoutPending stderrPending filePending
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, show (installed outCall).pipes = o.store.pipes by rw [hEqInst],
        o40, o56, e40, e56]
    exact ⟨hInstFr.readable hVocRd, hInstFr.space.symm ▸ ex2.hole, hInstFr.space.symm ▸ ex2.low,
      by change Llama2c.BuildTokenizer.FaultProcess (installed outCall) a.tid; rw [hAct.2.2.1]; exact ex2.process.kept hInstFr,
      by rw [hSpentInst]; exact hSpentLe2⟩
  · -- Success (`word o.values 0 ≠ 0`): `SortGeometry` + `encodeAfterInstallIndex` → `v5ScratchAt_of_state`
    intro x hIdxRegs hKeptX hDstNz
    rcases allocCase2 with ⟨hO0, _⟩ | ⟨_, hH2Eq, _, _⟩
    · exact (hDstNz hO0).elim
    let dst := word o.values 0
    have hDstOwned2 : (dst, 512000) ∈ H2.allocs := by
      rw [hH2Eq, hDIdxReq]; exact List.mem_cons_self
    have hFreshDst : ∀ z ∈ H.allocs, z.1 ≠ dst := by
      have hPw := pointerKeys_enc post2.inv
      rw [hH2Eq] at hPw
      exact fun z hz hEq => (List.pairwise_cons.mp hPw).1 z hz hEq.symm
    have hKeepBand2 : BytesKept dIdx.mem o.store [((mainBase entry + 968) - BitVec.ofNat 64 3448, 3504)] :=
      fun r hr => post2.keep r (by obtain rfl := List.mem_singleton.mp hr; simp [hcIdx, encodeMallocKeep])
    have hDstApart : MainHeapApartFrom entry o.store t2 0 dst :=
      mainHeapApartFrom_of_malloc ex1.mainHeap hKeepBand2 keptA2 hFreshDst t2 0 ht21 ht22 ht23
    -- HeapInv and Records at `installed outCall`
    have h584 := p2.window.at_ (by decide : 584 ≤ 32712)
    have hInstInv : HeapInv (heapEnv l) (installed outCall) H2 := by
      obtain ⟨fx, hfx, fxLo, fxHi⟩ := p2.layout.stackForeign
      rw [p2.window.base] at fxLo fxHi
      have hInFx : Within (mainBase entry + 384, 8) fx := by
        unfold Within; dsimp only; rw [hObj16Eq584]; omega
      exact (Calls.HeapStatics.preserve ex2.mainHeap.inv p2.sys p2.window.injective hInstFr (fun u hu => by
        obtain rfl := List.mem_singleton.mp hu
        have hSb2 := p2.layout.stackBase
        refine ⟨by dsimp only; rw [hObj16Eq584]; omega,
          .inl ⟨by dsimp only; rw [hObj16Eq584, h584]; exact Nat.le_trans hSb2 (Nat.sub_le_sub_left (by decide) _),
            fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInFx (ex2.mainHeap.inv.1.regionsForeign r hr fx hfx)⟩⟩)).1
    have hInstAllocLoad {z : Range} (hz : z ∈ H2.allocs) {off bits : Nat} (hFit : off + bits / 8 ≤ z.2) :
        memLoad (installed outCall) (z.1 + BitVec.ofNat 64 off) bits = memLoad o.store (z.1 + BitVec.ofNat 64 off) bits := by
      have hLim := allocLow_enc ex2.mainHeap.inv hz
      have hUL : Memory.userLimit < 2 ^ 64 := by decide
      have hA : (z.1 + BitVec.ofNat 64 off).toNat = z.1.toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hSub : Within (z.1 + BitVec.ofNat 64 off, bits / 8) z := by unfold Within; dsimp only; rw [hA]; omega
      apply hInstFr.load_disj p2.window.injective (by omega)
      intro u hu; obtain rfl := List.mem_singleton.mp hu
      exact ⟨by dsimp only; rw [hObj16Eq584]; omega,
        NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩
          (allocApartStack_enc p2 ex2.mainHeap.inv hz (by dsimp only; rw [hObj16Eq584]; omega)
            (by dsimp only; rw [hObj16Eq584]; omega))⟩
    have hInstPtrEq : ∀ j < 32000, t2.ptr (installed outCall) j = t2.ptr o.store j := fun j hj => by
      unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell; exact hInstAllocLoad ht2Rec.vocab (by omega)
    have hInstRec : Llama2c.BuildTokenizer.Records t2 H2 (installed outCall) 32000 := by
      refine ⟨ht2Rec.bound, ht2Rec.vocab, ht2Rec.scores, ?_, fun i hi j hj ne => by
        rw [hInstPtrEq i hi, hInstPtrEq j hj]; exact ht2Rec.distinct i hi j hj ne⟩
      intro i hi
      have e := ht2Rec.entries i hi
      refine ⟨(hInstPtrEq i hi).symm ▸ e.owned, ?_, (hInstAllocLoad ht2Rec.scores (by omega)).trans e.score⟩
      rw [hInstPtrEq i hi]
      refine ⟨e.string.1, hInstFr.readable e.string.2.1, ?_⟩
      intro b hb
      have hBLt : b < (Calls.Tokenizer.piece i).length + 1 := by simpa using hb
      exact (hInstAllocLoad e.owned (by omega)).trans (e.string.2.2 b hb)
    have hSpX : word x 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448 :=
      (congrArg (Value.get 64) (hKeptX.get 4 (by decide) (by decide))).trans hSpO
    have hWinInst : Llama2c.Calls.Window (installed outCall) (mainBase entry + 968) 32712 56 :=
      p2.window.of_space hInstFr.space
    have hGeom : SortGeometry x (installed outCall) t2 dst (heapEnv l) H2 := by
      refine {
        heap := hInstInv
        code := p2.layout.codeEq
        records := hInstRec
        owned := hDstOwned2
        inj := hWinInst.injective
        push := by rw [hSpX, bv_sub_sub_lit]; exact hWinInst.writeAt (by decide) (by decide)
        df := by rw [hKeptX.get 22 (by decide) (by decide)]; exact hDfO
        stack := fun x' k' hFill hKeptX' wSort argsSort => by
          let cSort := (indexCall x' wSort k').toCall
          have hSpX' : word x' 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448 :=
            (congrArg (Value.get 64) (hKeptX'.get 4 (by decide) (by decide))).trans hSpX
          have hCSortSp : cSort.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3456 := by
            change word wSort 4 = _; rw [argsSort.sp, hSpX', bv_sub_sub_lit]; rfl
          have hCSortBot : Qsort.bottom cSort = (mainBase entry + 968) - BitVec.ofNat 64 5744 := by
            unfold Qsort.bottom; rw [hCSortSp, bv_sub_sub_lit]; rfl
          have hPushSort : KeptBytes k' cSort.mem [(word x' 4 - 8, 8)] := KeptBytes.store k' _ _
          have hWinSort : Llama2c.Calls.Window cSort.mem (mainBase entry + 968) 32712 56 :=
            (hWinInst.of_space hFill.frame.space).of_space hPushSort.space
          have hBotNat : (Qsort.bottom cSort).toNat = (mainBase entry + 968).toNat - 5744 := by
            rw [hCSortBot]; exact hWinSort.at_ (by decide : 5744 ≤ 32712)
          have hQStack : Qsort.Stack cSort := {
            low := by rw [hCSortSp, hWinSort.at_ (by decide : 3456 ≤ 32712)]; omega
            read := by rw [hCSortBot]; exact hWinSort.readAt (by decide) (by decide)
            write := by rw [hCSortBot]; exact hWinSort.writeAt (by decide) (by decide)
            injective := hWinSort.injective
            aligned := by rw [hCSortSp, hWinSort.at_ (by decide : 3456 ≤ 32712)]; have := p2.abi; omega
          }
          refine ⟨hQStack,
            allocApartStack_enc p2 ex2.mainHeap.inv hDstOwned2 (by dsimp only; rw [hBotNat]; omega)
              (by dsimp only; rw [hBotNat]; omega), ?_⟩
          intro i hi
          rw [hInstPtrEq i hi]
          exact allocApartStack_enc p2 ex2.mainHeap.inv (ht2Rec.entries i hi).owned
            (by dsimp only; rw [hBotNat]; omega) (by dsimp only; rw [hBotNat]; omega)
      }
    refine ⟨hGeom, ?_⟩
    intro y k srcY hSortedY hPtrsY hSavedY hSpY hDfY hWritesY
    rw [hSpX] at hWritesY
    have hAllFr : KeptBytes o.store k ((mainBase entry + 384, 8) ::
        indexWritesAll ((mainBase entry + 968) - BitVec.ofNat 64 3448) dst) := hInstFr.trans hWritesY
    have hSlotInInst : memLoad (installed outCall) (mainBase entry + 384) 64 = dst := by
      unfold installed; rw [hObj16Eq]
      exact memLoad_memStore_kernel Img.image.code o.store _ (by decide) (by decide) _
        (by rw [hObj16Eq584]; exact p2.window.writeAt (by decide) (by decide))
    have hDstSlotK : memLoad k (mainBase entry + 384) 64 = dst := by
      refine (hWritesY.load_disj hWinInst.injective (by rw [hObj16Eq584]; omega) (fun u hu => ?_)).trans hSlotInInst
      unfold indexWritesAll at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      have hDstLim := allocLow_enc ex2.mainHeap.inv hDstOwned2
      have hW456 : ((mainBase entry + 968) - BitVec.ofNat 64 3448 - 8).toNat = (mainBase entry + 968).toNat - 3456 := by
        change ((mainBase entry + 968) - BitVec.ofNat 64 3448 - BitVec.ofNat 64 8).toNat = _
        rw [bv_sub_sub_enc]; exact p2.window.at_ (by decide)
      have hW5744 : ((mainBase entry + 968) - BitVec.ofNat 64 3448 - 8 - 2288).toNat = (mainBase entry + 968).toNat - 5744 := by
        change ((mainBase entry + 968) - BitVec.ofNat 64 3448 - BitVec.ofNat 64 8 - BitVec.ofNat 64 2288).toNat = _
        rw [bv_sub_sub_enc, bv_sub_sub_enc]; exact p2.window.at_ (by decide)
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨hDstLim, (allocApartStack_enc p2 ex2.mainHeap.inv hDstOwned2 (by dsimp only; rw [hObj16Eq584]; omega)
          (by dsimp only; rw [hObj16Eq584]; omega)).symm⟩
      · exact ⟨by dsimp only; omega, .inr (by dsimp only; rw [hObj16Eq584]; omega)⟩
      · exact ⟨by dsimp only; omega, .inr (by dsimp only; rw [hObj16Eq584]; omega)⟩
      · exact ⟨hDstLim, (allocApartStack_enc p2 ex2.mainHeap.inv hDstOwned2 (by dsimp only; rw [hObj16Eq584]; omega)
          (by dsimp only; rw [hObj16Eq584]; omega)).symm⟩
    have hPtrsO : ∀ i < 32000, memLoad k (SortTree.cell dst i) 64 = t2.ptr o.store (srcY i) :=
      fun i hi => (hPtrsY i hi).trans (hInstPtrEq (srcY i) (hSortedY.inside i hi))
    obtain ⟨pK, stdioK, inputK, hSpentK, taskK, exK⟩ :=
      encodeAfterInstallIndex p2 ex2 stdio2 input2 task2 ht21 ht22 ht2Rec hDstOwned2 hDstApart
        hDstSlotK hSortedY hPtrsO hAllFr
    have hSavedK : EncodeFrameSaved entry outer tokens bytes user k :=
      encodeFrameSaved_of_kept p2 hOuterRsp hUserFit hBytes.choose_spec.2 hSaved2 hAllFr (fun w hw => by
        have h436 := p2.window.at_ (by decide : 3436 ≤ 32712)
        have h408 := p2.window.at_ (by decide : 3408 ≤ 32712)
        have h256 := p2.window.at_ (by decide : 3256 ≤ 32712)
        have hDstLim := allocLow_enc ex2.mainHeap.inv hDstOwned2
        have hW456 : ((mainBase entry + 968) - BitVec.ofNat 64 3448 - 8).toNat = (mainBase entry + 968).toNat - 3456 := by
          change ((mainBase entry + 968) - BitVec.ofNat 64 3448 - BitVec.ofNat 64 8).toNat = _
          rw [bv_sub_sub_enc]; exact p2.window.at_ (by decide)
        have hW5744 : ((mainBase entry + 968) - BitVec.ofNat 64 3448 - 8 - 2288).toNat = (mainBase entry + 968).toNat - 5744 := by
          change ((mainBase entry + 968) - BitVec.ofNat 64 3448 - BitVec.ofNat 64 8 - BitVec.ofNat 64 2288).toNat = _
          rw [bv_sub_sub_enc, bv_sub_sub_enc]; exact p2.window.at_ (by decide)
        unfold indexWritesAll at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact ⟨by dsimp only; rw [hObj16Eq584]; omega,
            .inl (by dsimp only; rw [hObj16Eq584]; omega),
            .inl (by dsimp only; rw [hObj16Eq584]; omega),
            .inl (by dsimp only; rw [hObj16Eq584]; omega)⟩
        · exact ⟨hDstLim,
            (allocApartStack_enc p2 ex2.mainHeap.inv hDstOwned2 (by dsimp only; rw [h436]; omega) (by dsimp only; rw [h436]; omega)).symm,
            (allocApartStack_enc p2 ex2.mainHeap.inv hDstOwned2 (by dsimp only; rw [h408]; omega) (by dsimp only; rw [h408]; omega)).symm,
            (allocApartStack_enc p2 ex2.mainHeap.inv hDstOwned2 (by dsimp only; rw [h256]; omega) (by dsimp only; rw [h256]; omega)).symm⟩
        · exact ⟨by dsimp only; omega, .inr (by dsimp only; omega), .inr (by dsimp only; omega), .inr (by dsimp only; omega)⟩
        · exact ⟨by dsimp only; omega, .inr (by dsimp only; omega), .inr (by dsimp only; omega), .inr (by dsimp only; omega)⟩
        · exact ⟨hDstLim,
            (allocApartStack_enc p2 ex2.mainHeap.inv hDstOwned2 (by dsimp only; rw [h436]; omega) (by dsimp only; rw [h436]; omega)).symm,
            (allocApartStack_enc p2 ex2.mainHeap.inv hDstOwned2 (by dsimp only; rw [h408]; omega) (by dsimp only; rw [h408]; omega)).symm,
            (allocApartStack_enc p2 ex2.mainHeap.inv hDstOwned2 (by dsimp only; rw [h256]; omega) (by dsimp only; rw [h256]; omega)).symm⟩)
    have hCtrlX : savedControls x = savedControls (chatCaller entry).args :=
      (savedControls_of_eq (congrArg (Value.get 64) (hKeptX.get 53 (by decide) (by decide)))
        (congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32))
          (hKeptX.get 39 (by decide) (by decide)))).trans hCtrlO
    refine ⟨hSpY.trans hSpX,
      (hSavedY.1.trans ((congrArg (Value.get 64) (hKeptX.get 3 (by decide) (by decide))).trans hTextO)),
      (hSavedY.2.1.trans ((congrArg (Value.get 64) (hKeptX.get 5 (by decide) (by decide))).trans hArrO)),
      (hSavedY.2.2.2.1.trans ((congrArg (Value.get 64) (hKeptX.get 13 (by decide) (by decide))).trans hObjO)),
      (hSavedY.2.2.2.2.1.trans ((congrArg (Value.get 64) (hKeptX.get 14 (by decide) (by decide))).trans hNumO)),
      (by rw [hSavedY.2.2.2.2.2.1]; change (Value.get 64 x[15]).setWidth 8 = 1; rw [congrArg (Value.get 64) (hKeptX.get 15 (by decide) (by decide))]; exact hBosO),
      hSavedY.2.2.2.2.2.2.trans hCtrlX, hDfY, hDstSlotK.symm ▸ hDstNz,
      pK, exK, stdioK, inputK, taskK, by rw [hSpentK]; exact hSpentLe2, hSavedK⟩

private theorem v5IndexAt_of_state
    {l : Launch} {entry : KernelState} {H : HeapState} {m : KernelData}
    {pipePhase : ChatInputPhase} {need remNeed : Nat}
    {a : Public.Activation} {tokens : BitVec 64} {s : Prompt.Site} {pos : Nat}
    {vCaller : Regs} {mBefore : KernelData} {bytes user : List UInt8}
    {outer c : Call}
    (hAct : a.caller = chatCaller entry ∧ a.launch = l ∧ a.tid = l.tid ∧
      a.env = heapEnv l ∧ a.files = [] ∧ a.tp = 0x418078)
    (hOuterRsp : outer.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hOuterRetLow : outer.ret.toNat < Memory.userLimit)
    (hTokObjArg : word (chatCaller entry).args 6 = mainBase entry + 368)
    (hFsCaller : word (chatCaller entry).args 53 = 0x418078)
    (hMxcsrCaller : ((chatCaller entry).args[39].get 32).extractLsb' 7 6 = 63)
    (hOuterCtrl : savedControls outer.args = savedControls (chatCaller entry).args)
    (hUserFit : user.length < 512)
    (hBytes : ∃ bs, bytes = 91 :: bs ∧ bytes.length + 2 ≤ 1152)
    (hMemC : c.mem = m)
    (hSpC : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3448)
    (hTextC : word c.args 3 = Alloc.sp (chatCaller entry) + 1168)
    (hArrC : word c.args 5 = tokens)
    (hObjDiC : word c.args 7 = mainBase entry + 368)
    (hObjC : word c.args 13 = mainBase entry + 368)
    (hNumC : word c.args 14 = Alloc.sp (chatCaller entry) + 92)
    (hBosC : (word c.args 15).setWidth 8 = 1)
    (hCtrlC : savedControls c.args = savedControls (chatCaller entry).args)
    (hDfC : c.args[22].get 1 = 0)
    (hSortedZero : memLoad m (mainBase entry + 384) 64 = 0)
    (p : ChatPersistent l entry m)
    (ex : ChatEncodeExtras l entry m H need)
    (hNeedBoth : Budget.need 512000 + Budget.need 57 + remNeed ≤ need)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input : ChatInputAt l { l.initial with external := m } pipePhase)
    (task : CallsTaskEntry m l.tid)
    (hSpentLe : Loop.pipeSpent l m ≤ Loop.pipeSpent l outer.mem)
    (hSaved : EncodeFrameSaved entry outer tokens bytes user m)
    (hPersEq : a.persistent = ChatPersistent l entry)
    (hHeapFacts : ∀ m' H', MainHeapState l entry m' H' → SortedValid entry m' → a.heapFacts m' H') :
    let pc : ChatCall := ⟨l, a.loop tokens, outer, s, vCaller, mBefore, bytes, pos, Public.history, a.persistent, remNeed⟩
    IndexAt pc c := by
  apply (selectedIndexAt (s := s) (pos := pos) (vCaller := vCaller) (mBefore := mBefore)
    hAct hOuterRsp hFsCaller hUserFit hBytes hMemC hSpC hTextC hArrC hObjDiC hObjC hNumC
    hBosC hCtrlC hDfC hSortedZero p ex hNeedBoth stdio input task hSpentLe hSaved).forget
  rintro K out ⟨_, t, area⟩
  refine ⟨t,area.room,area.failure,fun x regs kept nz => ?_⟩
  obtain ⟨geom,next⟩ := area.sort x regs kept nz
  refine ⟨_,K,geom,fun y k src sorted ptrs saved sp df fr => ?_⟩
  have h := next y k src sorted ptrs saved sp df fr
  exact v5ScratchAt_of_state (c := ⟨y,k⟩) hAct hOuterRsp hOuterRetLow hTokObjArg hFsCaller
    hMxcsrCaller hOuterCtrl hUserFit hBytes rfl h.sp h.text h.array h.obj h.count h.bos h.controls
    h.df h.sorted h.persistent h.extras (Nat.le_refl _) h.stdio h.input h.task h.spent h.saved hPersEq hHeapFacts

/-! ### Top-level `Ready` and `encode` call continuation discharge -/

/-- Construct `Llama2c.BuildTokenizer.Encode.Ready` at any `encode` call site in chat
    from the concrete persistent state, handoff, stack saves, and
    `ChatEncodeExtras`. -/
theorem encodeReady
    {l : Launch} {entry : KernelState} {H : HeapState} {pipePhase : ChatInputPhase} {need remNeed : Nat}
    {a : Public.Activation} {tokens : BitVec 64} {s : Prompt.Site} {pos : Nat}
    {vCaller cArgs : Regs} {mBefore cMem : KernelData} {bytes user : List UInt8}
    (hAct : a.caller = chatCaller entry ∧ a.launch = l ∧ a.tid = l.tid ∧
      a.env = heapEnv l ∧ a.files = [] ∧ a.tp = 0x418078)
    (hTokObjArg : word (chatCaller entry).args 6 = mainBase entry + 368)
    (hFsCaller : word (chatCaller entry).args 53 = 0x418078)
    (hMxcsrCaller : ((chatCaller entry).args[39].get 32).extractLsb' 7 6 = 63)
    (hPersEq : a.persistent = ChatPersistent l entry)
    (hHeapFacts : ∀ m' H', MainHeapState l entry m' H' → SortedValid entry m' → a.heapFacts m' H')
    (handoff : Prompt.Encode.Handoff s vCaller mBefore cArgs cMem bytes)
    (hPos : (if Prompt.Encode.repeated s then ((word vCaller 5).setWidth 32).toNat else 0) = pos)
    (hStack : word vCaller 4 = Alloc.sp (chatCaller entry))
    (hSampler : word vCaller 13 = word (chatCaller entry).args 2)
    (hControls : savedControls vCaller = savedControls (chatCaller entry).args)
    (hDf : vCaller[22].get 1 = 0)
    (hArrBefore : memLoad mBefore (word vCaller 4 + 8) 64 = tokens)
    (hTokBefore : memLoad mBefore (word vCaller 4 + 32) 64 = word (chatCaller entry).args 6)
    (hSaves : Output.Epilogue.Saved (chatCaller entry) cMem)
    (hArrSlot : memLoad cMem (Alloc.sp (chatCaller entry) + 8) 64 = tokens)
    (hPrevUser : memLoad cMem (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656)
    (hTrSlot : memLoad cMem (Alloc.sp (chatCaller entry) + 24) 64 = word (chatCaller entry).args 7)
    (hTokSlot : memLoad cMem (Alloc.sp (chatCaller entry) + 32) 64 = word (chatCaller entry).args 6)
    (hSteps : memLoad cMem (Alloc.sp (chatCaller entry) + 44) 32 = 512)
    (hBytes : ∃ bs, bytes = 91 :: bs ∧ bytes.length + 2 ≤ 1152)
    (hUserFit : user.length < 512)
    (hUserStr : CString cMem (Alloc.sp (chatCaller entry) + 656) user)
    (p : ChatPersistent l entry cMem)
    (ex : ChatEncodeExtras l entry cMem H need)
    (hNeed : (if memLoad cMem (mainBase entry + 384) 64 = 0 then Budget.need 512000 else 0) + Budget.need 57 + remNeed ≤ need)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := cMem })
    (input : ChatInputAt l { l.initial with external := cMem } pipePhase)
    (task : CallsTaskEntry cMem l.tid) :
    Ready ⟨l, a.loop tokens, ⟨cArgs, cMem⟩, s, vCaller, mBefore, bytes, pos, Public.history, a.persistent, remNeed⟩ := by
  let outer : Call := ⟨cArgs, cMem⟩
  let pc : ChatCall := ⟨l, a.loop tokens, outer, s, vCaller, mBefore, bytes, pos, Public.history, a.persistent, remNeed⟩
  have hLow := p.window.low; have hHi := p.window.high
  have hOuterRsp : outer.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    change word cArgs 4 = _
    rw [handoff.rsp, hStack, chatCaller_sp_eq, bv_sub_sub_lit]; rfl
  have hOuterRetLow : outer.ret.toNat < Memory.userLimit := by
    have hR : outer.ret = Prompt.Encode.retPC (Prompt.Encode.repeated s) := handoff.returnWord
    rw [hR]; cases Prompt.Encode.repeated s <;> decide
  have hOuterCtrl : savedControls outer.args = savedControls (chatCaller entry).args :=
    handoff.controls.trans hControls
  have hOuterDf : outer.args[22].get 1 = 0 := by change cArgs[22].get 1 = 0; rw [handoff.df]; exact hDf
  have hLoopCaller : pc.loop.caller = chatCaller entry := hAct.1
  have hLoopTid : pc.loop.tid = l.tid := hAct.2.2.1
  have hEntry : ChatEntry pc :=
    ⟨handoff, hPos, hLoopCaller.symm ▸ hStack, hLoopCaller.symm ▸ hSampler, hLoopCaller.symm ▸ hControls, hArrBefore⟩
  have hStackRoom : StackWords.Room 10 outer := stackWordsRoom10_of_window p hOuterRsp (by decide) (by decide)
  have hEosWr : Writable Img.image.code cMem (outer.rsp - 76) 4 := by
    rw [hOuterRsp, bv_sub_sub_lit]; exact p.window.writeAt (by decide) (by decide)
  have hTextEq : word outer.args 6 = Alloc.sp (chatCaller entry) + 1168 :=
    handoff.text.trans (congrArg (· + 1168) hStack)
  have hTextNz : word outer.args 6 ≠ 0 := by
    rw [hTextEq, chatCaller_sp_eq, bv_sub_add_lit _ 3352 1168 (by decide)]
    simp only [BitVec.reduceToNat, Nat.reduceSub]
    intro hZ
    have hN := p.window.at_ (by decide : 2184 ≤ 32712)
    rw [hZ] at hN; change 0 = _ at hN; omega
  refine ⟨hEntry, hLoopTid.symm ▸ task.current, fun _ _ hTr => hTr.allowed, hStackRoom, hEosWr, hTextNz, ?_⟩
  intro v hV4 hKeptV
  let mS := setupMem outer
  have hFrS := setupFrame outer
  have hSetupBand : ∀ w ∈ StackWords.ranges outer (Llama2c.BuildTokenizer.Build.savedWords outer) ++ [(outer.rsp - 76, 4)],
      (mainBase entry + 968).toNat - 3436 ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3360 := by
    intro w hw
    simp only [StackWords.ranges, Llama2c.BuildTokenizer.Build.savedWords, StackWords.slot, List.map,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (dsimp only; rw [hOuterRsp, bv_sub_sub_enc, p.window.at_ (by decide)]; simp only [Nat.reduceAdd]; exact ⟨by omega, by omega⟩)
      | (dsimp only; rw [hOuterRsp, bv_sub_sub_lit]; simp only [BitVec.reduceToNat, Nat.reduceAdd]; rw [p.window.at_ (by decide)]; exact ⟨by omega, by omega⟩)
  have hSetupPure : ∀ w ∈ StackWords.ranges outer (Llama2c.BuildTokenizer.Build.savedWords outer) ++ [(outer.rsp - 76, 4)],
      EncodePureWrite entry tokens 0 w := fun w hw => .inl (by have := hSetupBand w hw; exact ⟨by omega, by omega⟩)
  obtain ⟨pS, stdioS, inputS, hSpentS, taskS, exS⟩ :=
    encodeAfterPureWrites (scratch := 0) p ex stdio input task hArrSlot (tokOwned_of_extras ex hArrSlot)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) hFrS hSetupPure
  have hLoadAbove {a : Ptr} {bits : Nat}
      (hLoA : (mainBase entry + 968).toNat - 3360 ≤ a.toNat)
      (hHiA : a.toNat + bits / 8 ≤ (mainBase entry + 968).toNat + 56) :
      memLoad mS a bits = memLoad cMem a bits := by
    apply hFrS.load_disj p.window.injective (by omega)
    intro w hw; have hB := hSetupBand w hw
    exact ⟨by omega, .inr (by dsimp only; omega)⟩
  have hSpLoadS {off bits : Nat} (hFit : off + bits / 8 ≤ 2384) :
      memLoad mS (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
      memLoad cMem (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
    have hNat : (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - (3352 - off) := by
      rw [chatCaller_sp_eq, bv_sub_add_enc _ 3352 off (by omega)]; exact p.window.at_ (by omega)
    exact hLoadAbove (by omega) (by omega)
  have hEosS : memLoad mS ((mainBase entry + 968) - BitVec.ofNat 64 3436) 8 = 0 := by
    have hEq : (mainBase entry + 968) - BitVec.ofNat 64 3436 = outer.rsp - 76 := by
      rw [hOuterRsp, bv_sub_sub_lit]; rfl
    have h32 : memLoad mS (outer.rsp - 76) 32 = 0 := by
      unfold mS setupMem
      have h0 : (word outer.args 1).setWidth 32 = 0 := by
        change (word cArgs 1).setWidth 32 = 0; rw [handoff.eos]; rfl
      rw [h0]
      exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _
        ((StackWords.save_kept outer (Llama2c.BuildTokenizer.Build.savedWords outer) outer.mem).writable hEosWr)
    rw [hEq]
    exact memLoad8_of_memLoad32_zero mS (outer.rsp - 76) h32
  have hSaveWord (idx : Fin 11) (reg : Nat) (hReg : reg < Reg.count)
      (hIdxLe6 : idx.val ≤ 6)
      (hVal : StackWords.readSaved idx (Llama2c.BuildTokenizer.Build.savedWords outer) (memLoad outer.mem (StackWords.slot outer idx) 64) =
        word outer.args reg hReg)
      (hOff : StackWords.slot outer idx = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * idx.val)) :
      memLoad mS ((mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * idx.val)) 64 = word outer.args reg hReg := by
    rw [← hOff]
    have hOk : ∀ pair ∈ Llama2c.BuildTokenizer.Build.savedWords outer, pair.1 ≠ 0 := by
      intro pair hp
      unfold Llama2c.BuildTokenizer.Build.savedWords at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
    have hBefore : memLoad (StackWords.save outer (Llama2c.BuildTokenizer.Build.savedWords outer) outer.mem) (StackWords.slot outer idx) 64 =
        word outer.args reg hReg :=
      (StackWords.save_load outer hStackRoom idx (Llama2c.BuildTokenizer.Build.savedWords outer) outer.mem rfl hOk).trans hVal
    have hEosStep : KeptBytes (StackWords.save outer (Llama2c.BuildTokenizer.Build.savedWords outer) outer.mem) mS [(outer.rsp - 76, 4)] :=
      KeptBytes.store _ _ _
    have hSlotNat : (StackWords.slot outer idx).toNat = (mainBase entry + 968).toNat - (3360 + 8 * idx.val) := by
      rw [hOff]; exact p.window.at_ (by have := idx.isLt; omega)
    have hEosNat : (outer.rsp - 76).toNat = (mainBase entry + 968).toNat - 3436 := by
      rw [hOuterRsp, bv_sub_sub_lit]; exact p.window.at_ (by decide)
    refine (hEosStep.load_disj (p.window.injective.of_space (StackWords.save_kept ..).space) (by omega) (fun u hu => ?_)).trans hBefore
    obtain rfl := List.mem_singleton.mp hu
    exact ⟨by dsimp only; omega, .inr (by dsimp only; omega)⟩
  have hSavedS : EncodeFrameSaved entry outer tokens bytes user mS := {
    eos := hEosS
    ret := hLoadAbove (by rw [hOuterRsp, p.window.at_ (by decide : 3360 ≤ 32712)]; omega)
      (by rw [hOuterRsp, p.window.at_ (by decide : 3360 ≤ 32712)]; omega)
    bx := hSaveWord 6 3 (by decide) (by decide) rfl (by unfold StackWords.slot; rw [hOuterRsp, bv_sub_sub_enc])
    bp := hSaveWord 5 5 (by decide) (by decide) rfl (by unfold StackWords.slot; rw [hOuterRsp, bv_sub_sub_enc])
    r12 := hSaveWord 4 12 (by decide) (by decide) rfl (by unfold StackWords.slot; rw [hOuterRsp, bv_sub_sub_enc])
    r13 := hSaveWord 3 13 (by decide) (by decide) rfl (by unfold StackWords.slot; rw [hOuterRsp, bv_sub_sub_enc])
    r14 := hSaveWord 2 14 (by decide) (by decide) rfl (by unfold StackWords.slot; rw [hOuterRsp, bv_sub_sub_enc])
    r15 := hSaveWord 1 15 (by decide) (by decide) rfl (by unfold StackWords.slot; rw [hOuterRsp, bv_sub_sub_enc])
    steps := (hSpLoadS (off := 44) (bits := 32) (by decide)).trans hSteps
    saves := ⟨fun i => (hSpLoadS (off := 2328 + 8 * i.val) (bits := 64) (by have := i.isLt; omega)).trans (hSaves.bank i),
      by
        have hRspEq : (chatCaller entry).rsp = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 2376 :=
          caller_rsp_eq_sp_2376 (chatCaller entry)
        rw [hRspEq]; exact (hSpLoadS (off := 2376) (bits := 64) (by decide)).trans (hRspEq ▸ hSaves.ret)⟩
    arr := (hSpLoadS (off := 8) (bits := 64) (by decide)).trans hArrSlot
    prevUser := (hSpLoadS (off := 16) (bits := 64) (by decide)).trans hPrevUser
    tr := (hSpLoadS (off := 24) (bits := 64) (by decide)).trans hTrSlot
    tok := (hSpLoadS (off := 32) (bits := 64) (by decide)).trans hTokSlot
    renderedPtr := (hSpLoadS (off := 48) (bits := 64) (by decide)).trans (hStack ▸ handoff.savedDst)
    formatPtr := (hSpLoadS (off := 56) (bits := 64) (by decide)).trans (hStack ▸ handoff.savedFmt)
    userText := by
      refine ⟨hUserStr.1, hFrS.readable hUserStr.2.1, fun i hi => ?_⟩
      have hILt : i < user.length + 1 := by simpa using hi
      have hAddr : Alloc.sp (chatCaller entry) + 656 + BitVec.ofNat 64 i = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 (656 + i) := by
        change Alloc.sp (chatCaller entry) + BitVec.ofNat 64 656 + BitVec.ofNat 64 i = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hAddr]; exact (hSpLoadS (off := 656 + i) (bits := 8) (by omega)).trans (by rw [← hAddr]; exact hUserStr.2.2 i hi)
    rendered := by
      have hR := hTextEq ▸ handoff.rendered
      refine ⟨hR.1, hFrS.readable hR.2.1, fun i hi => ?_⟩
      have hILt : i < bytes.length + 1 := by simpa using hi
      have hAddr : Alloc.sp (chatCaller entry) + 1168 + BitVec.ofNat 64 i = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 (1168 + i) := by
        change Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1168 + BitVec.ofNat 64 i = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hAddr]; exact (hSpLoadS (off := 1168 + i) (bits := 8) (by have := hBytes.choose_spec.2; omega)).trans
        (by rw [← hAddr]; exact hR.2.2 i hi)
  }
  have hV7 : word v 7 = mainBase entry + 368 :=
    (congrArg (Value.get 64) (hKeptV.get 7 (by decide) (by decide))).trans
      (handoff.tokenizer.trans (hTokBefore.trans hTokObjArg))
  have hV4Eq : word v 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := by
    change Value.get 64 v[4] = _; rw [hV4]
    change outer.rsp - 88 = _; rw [hOuterRsp, bv_sub_sub_lit]; rfl
  have hV16Eq : word v 7 + 16 = mainBase entry + 384 := by rw [hV7, bv_add_lit_add_lit]
  have hIdxEqS : memLoad mS (mainBase entry + 384) 64 = memLoad cMem (mainBase entry + 384) 64 := by
    have hEq584 : mainBase entry + 384 = (mainBase entry + 968) - BitVec.ofNat 64 584 := bv_add_lit_eq_sub968 _ 384 584 (by decide)
    exact hLoadAbove (by rw [hEq584, p.window.at_ (by decide : 584 ≤ 32712)]; omega)
      (by rw [hEq584, p.window.at_ (by decide : 584 ≤ 32712)]; omega)
  refine ⟨by rw [hV16Eq, bv_add_lit_eq_sub968 _ 384 584 (by decide)]
             exact pS.window.readAt (by decide) (by decide), ?_⟩
  intro w hIn
  have hWSp : word w 4 = (mainBase entry + 968) - BitVec.ofNat 64 3448 :=
    (congrArg (Value.get 64) (hIn.kept.get 4 (by decide) (by decide))).trans hV4Eq
  have hWText : word w 3 = Alloc.sp (chatCaller entry) + 1168 := by
    change Value.get 64 w[3] = _; rw [hIn.text]
    exact (congrArg (Value.get 64) (hKeptV.get 6 (by decide) (by decide))).trans hTextEq
  have hWArr : word w 5 = tokens := by
    change Value.get 64 w[5] = _; rw [hIn.ids]
    exact (congrArg (Value.get 64) (hKeptV.get 8 (by decide) (by decide))).trans (handoff.tokens.trans hArrBefore)
  have hWObjDi : word w 7 = mainBase entry + 368 :=
    (congrArg (Value.get 64) (hIn.kept.get 7 (by decide) (by decide))).trans hV7
  have hWObj : word w 13 = mainBase entry + 368 := by
    change Value.get 64 w[13] = _; rw [hIn.object]; exact hV7
  have hWNum : word w 14 = Alloc.sp (chatCaller entry) + 92 := by
    change Value.get 64 w[14] = _; rw [hIn.count]
    exact (congrArg (Value.get 64) (hKeptV.get 9 (by decide) (by decide))).trans
      (handoff.count.trans (congrArg (· + 92) hStack))
  have hWBos : (word w 15).setWidth 8 = 1 := by
    change (Value.get 64 w[15]).setWidth 8 = 1; rw [hIn.bos]
    have hV2 : word v 2 = 1 := (congrArg (Value.get 64) (hKeptV.get 2 (by decide) (by decide))).trans handoff.bos
    rw [hV2]; rfl
  have hWCtrl : savedControls w = savedControls (chatCaller entry).args := by
    have hVC : savedControls v = savedControls outer.args :=
      savedControls_of_eq (congrArg (Value.get 64) (hKeptV.get 53 (by decide) (by decide)))
        (congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32))
          (hKeptV.get 39 (by decide) (by decide)))
    have hWC : savedControls w = savedControls v :=
      savedControls_of_eq (congrArg (Value.get 64) (hIn.kept.get 53 (by decide) (by decide)))
        (congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32))
          (hIn.kept.get 39 (by decide) (by decide)))
    exact hWC.trans (hVC.trans hOuterCtrl)
  have hWDf : w[22].get 1 = 0 := by
    rw [hIn.kept.get 22 (by decide) (by decide), hKeptV.get 22 (by decide) (by decide)]; exact hOuterDf
  refine ⟨fun hZ => ?_, fun hNz => ?_⟩
  · rw [hV16Eq] at hZ
    have hNeedBoth : Budget.need 512000 + Budget.need 57 + remNeed ≤ need := by
      have hZ0 : memLoad cMem (mainBase entry + 384) 64 = 0 := hIdxEqS.symm.trans hZ
      simp only [hZ0, ↓reduceIte] at hNeed
      exact hNeed
    exact v5IndexAt_of_state (c := ⟨w, mS⟩) hAct hOuterRsp hOuterRetLow hTokObjArg hFsCaller hMxcsrCaller hOuterCtrl
      hUserFit hBytes rfl hWSp hWText hWArr hWObjDi hWObj hWNum hWBos hWCtrl hWDf hZ
      pS exS hNeedBoth stdioS inputS taskS (Nat.le_of_eq hSpentS) hSavedS hPersEq hHeapFacts
  · rw [hV16Eq] at hNz
    exact v5ScratchAt_of_state (c := ⟨w, mS⟩) hAct hOuterRsp hOuterRetLow hTokObjArg hFsCaller hMxcsrCaller hOuterCtrl
      hUserFit hBytes rfl hWSp hWText hWArr hWObj hWNum hWBos hWCtrl hWDf hNz
      pS exS (by omega) stdioS inputS taskS (Nat.le_of_eq hSpentS) hSavedS hPersEq hHeapFacts

/-- Complete `encode` call continuation from `Prompt.Encode.called` to
    `Assistant.guide` (and `CallsEnd` on certified null-store faults), threading
    dependent loop heap facts (`a.heapFacts`), an arbitrary post-encode `DataRoom`
    reserve `remNeed` (e.g., `(512 - (pos + 1)) * Budget.need 57`), and the
    non-null installed sorted-vocab pointer into `next`. -/
theorem encodeAtCallWithReserve
    {l : Launch} {entry : KernelState} {a : Public.Activation}
    {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    (tokens : BitVec 64) (s : Prompt.Site) (pos remNeed : Nat)
    {acc v m cArgs cMem H pipePhase need b} {bytes user : List UInt8}
    (hAct : a.caller = chatCaller entry ∧ a.launch = l ∧ a.tid = l.tid ∧
      a.env = heapEnv l ∧ a.files = [] ∧ a.tp = 0x418078)
    (hTokObjArg : word (chatCaller entry).args 6 = mainBase entry + 368)
    (hFsCaller : word (chatCaller entry).args 53 = 0x418078)
    (hMxcsrCaller : ((chatCaller entry).args[39].get 32).extractLsb' 7 6 = 63)
    (hPersEq : a.persistent = ChatPersistent l entry)
    (hHeapFacts : ∀ m' H', MainHeapState l entry m' H' → SortedValid entry m' → a.heapFacts m' H')
    (handoff : Prompt.Encode.Handoff s v m cArgs cMem bytes)
    (hPos : (if Prompt.Encode.repeated s then ((word v 5).setWidth 32).toNat else 0) = pos)
    (hStack : word v 4 = Alloc.sp (chatCaller entry))
    (hSampler : word v 13 = word (chatCaller entry).args 2)
    (hControls : savedControls v = savedControls (chatCaller entry).args)
    (hDf : v[22].get 1 = 0)
    (hArrBefore : memLoad m (word v 4 + 8) 64 = tokens)
    (hTokBefore : memLoad m (word v 4 + 32) 64 = word (chatCaller entry).args 6)
    (hSaves : Output.Epilogue.Saved (chatCaller entry) cMem)
    (hArrSlot : memLoad cMem (Alloc.sp (chatCaller entry) + 8) 64 = tokens)
    (hPrevUser : memLoad cMem (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656)
    (hTrSlot : memLoad cMem (Alloc.sp (chatCaller entry) + 24) 64 = word (chatCaller entry).args 7)
    (hTokSlot : memLoad cMem (Alloc.sp (chatCaller entry) + 32) 64 = word (chatCaller entry).args 6)
    (hSteps : memLoad cMem (Alloc.sp (chatCaller entry) + 44) 32 = 512)
    (hBytes : ∃ bs, bytes = 91 :: bs ∧ bytes.length + 2 ≤ 1152)
    (hUserFit : user.length < 512)
    (hUserStr : CString cMem (Alloc.sp (chatCaller entry) + 656) user)
    (p : ChatPersistent l entry cMem)
    (ex : ChatEncodeExtras l entry cMem H need)
    (hNeed : (if memLoad cMem (mainBase entry + 384) 64 = 0 then Budget.need 512000 else 0) + Budget.need 57 + remNeed ≤ need)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := cMem })
    (input : ChatInputAt l { l.initial with external := cMem } pipePhase)
    (task : CallsTaskEntry cMem l.tid)
    (logged : Public.Logged obs base acc)
    (onFault : ∀ u xs rs,
      Public.history.holds xs →
      Failed K ⟨a.launch, a.loop tokens, ⟨cArgs, cMem⟩, s, v, m, bytes, pos, Public.history, a.persistent, remNeed⟩
        a.tid u rs →
      a.fault K a.tid u (xs ++ rs))
    (next : ∀ o rs, (Call.mk cArgs cMem).Returns o → Public.history.holds rs →
      Loop.pipeSpent a.launch o.store ≤ Loop.pipeSpent a.launch cMem →
      Loop.CountEntry (a.loop tokens) (Prompt.Encode.repeated s) pos o.values o.store →
      Musl.Fmt.Region o.store (word o.values 4 - 232) 232 →
      Musl.Stdio.StackApart o.store a.files [(word o.values 4 - 8, 8)] →
      CallsTaskEntry o.store a.tid →
      (∃ H' pipePhase' epoch' user',
        Loop.PipeMemoryAt a.launch (a.loop tokens) o.store H' pipePhase' epoch' user' ∧
        a.persistent o.store ∧ a.heapFacts o.store H' ∧ Mallocng.DataRoom o.store H' remNeed ∧
        memLoad o.store (mainBase entry + 384) 64 ≠ 0) →
      CallsSegment L a.tid obs (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
        b (acc ++ callsObserved obs rs) (Assistant.guide (Prompt.Encode.repeated s) o.values o.store st)) :
    let t := Prompt.Encode.called (Prompt.Encode.repeated s) cArgs cMem
    CallsSegment L a.tid obs (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
      (encodeCost + b) acc (t.withStack (t.stack ++ st)) := by
  have hReady : Ready ⟨a.launch, a.loop tokens, ⟨cArgs, cMem⟩, s, v, m, bytes, pos, Public.history, a.persistent, remNeed⟩ :=
    hAct.2.1.symm ▸ encodeReady (remNeed := remNeed) hAct hTokObjArg hFsCaller hMxcsrCaller hPersEq hHeapFacts
      handoff hPos hStack hSampler hControls hDf hArrBefore hTokBefore
      hSaves hArrSlot hPrevUser hTrSlot hTokSlot hSteps hBytes hUserFit hUserStr
      p ex hNeed stdio input task
  exact encodeCallSegmentWithRoom (remNeed := remNeed) L st obs base handoff (hAct.2.2.1.symm ▸ task) logged hReady onFault b
    (fun o rs abi hLog fee count room apart task' ⟨H', ph', ep', u', pm', pers', facts', dr', sNz'⟩ =>
      next o rs abi hLog fee count room apart task' ⟨H', ph', ep', u', pm', pers', facts', dr',
        by rw [hAct.1, hTokObjArg, bv_add_lit_add_lit] at sNz'; exact sNz'⟩)

/-- Complete `encode` call continuation from `Prompt.Encode.called` to
    `Assistant.guide` (and `CallsEnd` on certified null-store faults), matching
    the non-reserve continuation interface against `ChatEncodeExtras`,
    caller MXCSR masks, and the activation's `fault` handler. -/
theorem encodeAtCall
    {l : Launch} {entry : KernelState} {a : Public.Activation}
    {K : Knows} (L : Lifting Img.image K) (st : Public.Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α)
    (tokens : BitVec 64) (s : Prompt.Site) (pos : Nat)
    {acc v m cArgs cMem H pipePhase need b} {bytes user : List UInt8}
    (hAct : a.caller = chatCaller entry ∧ a.launch = l ∧ a.tid = l.tid ∧
      a.env = heapEnv l ∧ a.files = [] ∧ a.tp = 0x418078)
    (hTokObjArg : word (chatCaller entry).args 6 = mainBase entry + 368)
    (hFsCaller : word (chatCaller entry).args 53 = 0x418078)
    (hMxcsrCaller : ((chatCaller entry).args[39].get 32).extractLsb' 7 6 = 63)
    (hPersEq : a.persistent = ChatPersistent l entry)
    (hHeapFacts : ∀ m' H', MainHeapState l entry m' H' → SortedValid entry m' → a.heapFacts m' H')
    (handoff : Prompt.Encode.Handoff s v m cArgs cMem bytes)
    (hPos : (if Prompt.Encode.repeated s then ((word v 5).setWidth 32).toNat else 0) = pos)
    (hStack : word v 4 = Alloc.sp (chatCaller entry))
    (hSampler : word v 13 = word (chatCaller entry).args 2)
    (hControls : savedControls v = savedControls (chatCaller entry).args)
    (hDf : v[22].get 1 = 0)
    (hArrBefore : memLoad m (word v 4 + 8) 64 = tokens)
    (hTokBefore : memLoad m (word v 4 + 32) 64 = word (chatCaller entry).args 6)
    (hSaves : Output.Epilogue.Saved (chatCaller entry) cMem)
    (hArrSlot : memLoad cMem (Alloc.sp (chatCaller entry) + 8) 64 = tokens)
    (hPrevUser : memLoad cMem (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656)
    (hTrSlot : memLoad cMem (Alloc.sp (chatCaller entry) + 24) 64 = word (chatCaller entry).args 7)
    (hTokSlot : memLoad cMem (Alloc.sp (chatCaller entry) + 32) 64 = word (chatCaller entry).args 6)
    (hSteps : memLoad cMem (Alloc.sp (chatCaller entry) + 44) 32 = 512)
    (hBytes : ∃ bs, bytes = 91 :: bs ∧ bytes.length + 2 ≤ 1152)
    (hUserFit : user.length < 512)
    (hUserStr : CString cMem (Alloc.sp (chatCaller entry) + 656) user)
    (p : ChatPersistent l entry cMem)
    (ex : ChatEncodeExtras l entry cMem H need)
    (hNeed : (if memLoad cMem (mainBase entry + 384) 64 = 0 then Budget.need 512000 else 0) + Budget.need 57 ≤ need)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := cMem })
    (input : ChatInputAt l { l.initial with external := cMem } pipePhase)
    (task : CallsTaskEntry cMem l.tid)
    (logged : Public.Logged obs base acc)
    (onFault : ∀ u xs rs,
      Public.history.holds xs →
      Failed K ⟨a.launch, a.loop tokens, ⟨cArgs, cMem⟩, s, v, m, bytes, pos, Public.history, a.persistent, 0⟩
        a.tid u rs →
      a.fault K a.tid u (xs ++ rs))
    (next : ∀ o rs, (Call.mk cArgs cMem).Returns o → Public.history.holds rs →
      Loop.pipeSpent a.launch o.store ≤ Loop.pipeSpent a.launch cMem →
      Loop.CountEntry (a.loop tokens) (Prompt.Encode.repeated s) pos o.values o.store →
      Musl.Fmt.Region o.store (word o.values 4 - 232) 232 →
      Musl.Stdio.StackApart o.store a.files [(word o.values 4 - 8, 8)] →
      CallsTaskEntry o.store a.tid →
      (∃ H' pipePhase' epoch' user',
        Loop.PipeMemoryAt a.launch (a.loop tokens) o.store H' pipePhase' epoch' user' ∧
        a.persistent o.store) →
      CallsSegment L a.tid obs (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
        b (acc ++ callsObserved obs rs) (Assistant.guide (Prompt.Encode.repeated s) o.values o.store st)) :
    let t := Prompt.Encode.called (Prompt.Encode.repeated s) cArgs cMem
    CallsSegment L a.tid obs (CallsEnd Img.image Public.outcomes a st a.tid obs base · · K)
      (encodeCost + b) acc (t.withStack (t.stack ++ st)) :=
  encodeAtCallWithReserve L st obs base tokens s pos 0
    hAct hTokObjArg hFsCaller hMxcsrCaller hPersEq hHeapFacts
    handoff hPos hStack hSampler hControls hDf hArrBefore hTokBefore
    hSaves hArrSlot hPrevUser hTrSlot hTokSlot hSteps hBytes hUserFit hUserStr
    p ex (by omega) stdio input task logged onFault
    (fun o rs abi hLog fee count room apart task' ⟨H', ph', ep', u', pm', pers', _, _, _⟩ =>
      next o rs abi hLog fee count room apart task' ⟨H', ph', ep', u', pm', pers'⟩)

private theorem chatHeapActivation_sortedSlot (l : Launch) (entry : KernelState) (H0 : HeapState)
    (pers : KernelData → Prop) (exit : Tid → Thread KernelData → Public.Replies → Prop)
    (fault : Knows → Tid → Thread KernelData → Public.Replies → Prop) (tokens : BitVec 64) :
    ((chatHeapActivation l entry H0 pers exit fault).loop tokens).sortedSlot = mainBase entry + 384 := by
  change (chatCaller entry).rsp + 8 + 384 = mainBase entry + 384
  rw [chatCaller_rsp]; rfl

/-- Upstream per-cut and per-call facts needed to instantiate `ChatEncodePremises`
    for `chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault`.
    The reached heap invariant (`MainHeapState`), sorted-table invariant (`SortedValid`),
    and per-visit `DataRoom` reserve (`encodeReserveAt`) are supplied directly by
    `ChatEncodePremises.atEncode` via `chatHeapActivation` and `encodeReserve.atCall` /
    `encodeReserve.ofRemainder`; the `tokens = 0` ENOMEM branch is discharged directly
    via `SeedAt.bosNull` into `FaultAt 0x404817 5 u`. -/
structure ChatEncodeSiteFacts (l : Launch) (ds : List Decision) (H0 : HeapState)
    (exit : Tid → Thread KernelData → Public.Replies → Prop)
    (fault : Knows → Tid → Thread KernelData → Public.Replies → Prop) : Prop where
  mxcsr : ((chatCaller (atPrefix l ds)).args[39].get 32).extractLsb' 7 6 = 63
  atCall : ∀ {K : Knows} (tokens : BitVec 64) (s : Prompt.Site) (pos : Nat)
    {v m cArgs cMem H pipePhase} {bytes : Musl.Stdio.Formats.Bytes},
    let a := chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault
    Prompt.Encode.Handoff s v m cArgs cMem bytes →
    PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := cMem } →
    ChatInputAt l { l.initial with external := cMem } pipePhase →
    CallsTaskEntry cMem l.tid →
    ChatPersistent l (atPrefix l ds) cMem →
    ChatVisitHeap l (atPrefix l ds) cMem H →
    encodeReserve (atPrefix l ds) pos cMem H →
    pos < 512 →
    memLoad cMem (Alloc.sp (chatCaller (atPrefix l ds)) + 8) 64 = tokens →
    (memLoad cMem (mainBase (atPrefix l ds) + 368 + 28) 32 = 27 ∧
      (Memory.space cMem).mappingAt? 0 = none ∧
      Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space cMem) ∧
      Llama2c.BuildTokenizer.FaultProcess cMem l.tid) ∧
    (∀ u xs rs, Public.history.holds xs →
      Failed K ⟨a.launch, a.loop tokens, ⟨cArgs, cMem⟩, s, v, m, bytes, pos, Public.history, a.persistent,
        (512 - (pos + 1)) * Budget.need 57⟩
        a.tid u rs →
      fault K a.tid u (xs ++ rs))

/-- Build the exact `EncodePremises.ChatEncodePremises` record for
    `chatHeapActivation` at any `.chat` cut, with `encodeCost = encodeCost`,
    splitting `encodeReserve` at call entry via `encodeReserve.atCall` and
    packaging post-encode `ReservedPipeMemoryAt ... (pos + 1)` via
    `encodeReserve.ofRemainder`. -/
noncomputable def chatEncodePremisesPipe {l ds H0 exit fault}
    (cut : CutState l .chat ds H0)
    (facts : ChatEncodeSiteFacts l ds H0 exit fault) :
    ChatEncodePremises (chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault) :=
  chatEncodePremises encodeCost (by
    intro K L st α obs base tokens s pos acc v m cArgs cMem H pipePhase b bytes
      _again _call handoff stdio input task logged pers hVisit hResAt hPosLt hPos hStack hSampler
      hControls hDf hArrBefore hTokBefore _hKept hSaves hArrSlot hPrevUser hTrSlot hTokSlot hSteps
      hBytes hUser next
    obtain ⟨user, hUserFit, hUserStr⟩ := hUser
    have hSlotEq := chatHeapActivation_sortedSlot l (atPrefix l ds) H0
      (ChatPersistent l (atPrefix l ds)) exit fault tokens
    have hRes : encodeReserve (atPrefix l ds) pos cMem H := by
      unfold encodeReserve; rwa [← hSlotEq]
    have hRoom := encodeReserve.atCall hRes hPosLt
    obtain ⟨⟨hMaxTok, hHole, hLow, hProc⟩, onFault⟩ :=
      facts.atCall (K := K) tokens s pos handoff stdio input task pers hVisit hRes hPosLt hArrSlot
    have hTokObjArg : word (chatCaller (atPrefix l ds)).args 6 = mainBase (atPrefix l ds) + 368 := by
      have h0 : word (chatCaller (atPrefix l ds)).args 6 = reg (atPrefix l ds) .rsi := by
        simp only [chatCaller, word, argsOf_get]; rfl
      exact h0.trans (chatEntryRegs cut).2.1
    have hFsCaller : word (chatCaller (atPrefix l ds)).args 53 = 0x418078 :=
      cut.extra.locals.fs
    let ex : ChatEncodeExtras l (atPrefix l ds) cMem H
        (((if memLoad cMem (mainBase (atPrefix l ds) + 384) 64 = 0 then Budget.need 512000 else 0) +
          Budget.need 57) + (512 - (pos + 1)) * Budget.need 57) :=
      ⟨hVisit.mainHeap, hMaxTok, hVisit.sortedValid, hHole, hLow, hProc, hRoom⟩
    exact encodeAtCallWithReserve (l := l) (entry := atPrefix l ds)
      (a := chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault)
      L st obs base tokens s pos ((512 - (pos + 1)) * Budget.need 57)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hTokObjArg hFsCaller facts.mxcsr rfl
      (fun _ _ mh sv => ⟨mh, sv⟩)
      handoff hPos hStack hSampler hControls hDf hArrBefore hTokBefore
      hSaves hArrSlot hPrevUser hTrSlot hTokSlot hSteps hBytes hUserFit hUserStr
      pers ex (Nat.le_refl _) stdio input task logged onFault
      (fun o rs abi hLog fee count room apart task' ⟨H', ph', ep', u', pm', pers', facts', dr', sNz'⟩ =>
        next o rs abi hLog fee count room apart task'
          ⟨H', ph', ep', u',
            ⟨pm', facts', by
              rw [hSlotEq]
              exact encodeReserve.ofRemainder (pos := pos) (next := pos + 1) dr' (Nat.lt_succ_self pos) sNz'⟩,
            pers'⟩))

/-- Concrete upstream per-cut and per-call facts needed to instantiate
    `ChatEncodePremises` for `chatHeapActivation l (atPrefix l ds) H0
    (ChatPersistent l (atPrefix l ds)) exit fault` at any `.chat` cut.
    Only the five upstream facts remain:
    - `mxcsr`: caller MXCSR exception masks = 63 at `.chat` entry;
    - `maxTokenLen`: `memLoad cMem (mainBase (atPrefix l ds) + 368 + 28) 32 = 27`;
    - `hole`: `(Memory.space cMem).mappingAt? 0 = none`;
    - `low`: `Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space cMem)`;
    - `process`: `Llama2c.BuildTokenizer.FaultProcess cMem l.tid`. -/
structure ChatEncodeConcreteFacts (l : Launch) (ds : List Decision) : Prop where
  mxcsr : ((chatCaller (atPrefix l ds)).args[39].get 32).extractLsb' 7 6 = 63
  atCall : ∀ {cMem : KernelData} {H : HeapState} {pipePhase : ChatInputPhase},
    PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := cMem } →
    ChatInputAt l { l.initial with external := cMem } pipePhase →
    CallsTaskEntry cMem l.tid →
    ChatPersistent l (atPrefix l ds) cMem →
    ChatVisitHeap l (atPrefix l ds) cMem H →
    memLoad cMem (mainBase (atPrefix l ds) + 368 + 28) 32 = 27 ∧
    (Memory.space cMem).mappingAt? 0 = none ∧
    Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space cMem) ∧
    Llama2c.BuildTokenizer.FaultProcess cMem l.tid

/-- Concrete `ChatEncodePremises` for `chatHeapActivation` at any `.chat` cut,
    accepting any activation `exit`/`fault` whose `fault` includes `encode`'s
    three certified null-store fault sites (`0x404a04`, `0x404817`, `0x4048fe`,
    covering `tokens = 0` ENOMEM via `0x404817`). -/
noncomputable def chatEncodePremisesAtCut {l ds H0}
    {exit : Tid → Thread KernelData → Public.Replies → Prop}
    {fault : Knows → Tid → Thread KernelData → Public.Replies → Prop}
    (cut : CutState l .chat ds H0)
    (facts : ChatEncodeConcreteFacts l ds)
    (onEncodeFault : ∀ {K tid u rs},
      tid = l.tid →
      Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u) →
      (Llama2c.BuildTokenizer.Encode.FaultAt 0x404a04 2 u ∨
       Llama2c.BuildTokenizer.Encode.FaultAt 0x404817 5 u ∨
       Llama2c.BuildTokenizer.Encode.FaultAt 0x4048fe 2 u) →
      Public.history.holds rs →
      fault K tid u rs) :
    ChatEncodePremises (chatHeapActivation l (atPrefix l ds) H0 (ChatPersistent l (atPrefix l ds)) exit fault) :=
  chatEncodePremisesPipe (exit := exit) (fault := fault) cut
    ⟨facts.mxcsr, by
      intro K tokens s pos v m cArgs cMem H pipePhase bytes a handoff stdio input task pers hVisit _ _ _
      exact ⟨facts.atCall stdio input task pers hVisit, fun u xs rs hXs hFail =>
        onEncodeFault hFail.1 hFail.2.1 hFail.2.2.1 (Public.history.append hXs hFail.2.2.2.1)⟩⟩

/-- Exact `encodeBound` discharge matching `ChatField.chatEncodeBudget`
    (`encodeCost = Llama2c.BuildTokenizer.Encode.cost + 1` definitionally). -/
theorem chatEncodeBoundAtCut {l ds H0}
    {exit : Tid → Thread KernelData → Public.Replies → Prop}
    {fault : Knows → Tid → Thread KernelData → Public.Replies → Prop}
    (cut : CutState l .chat ds H0)
    (facts : ChatEncodeConcreteFacts l ds)
    (onEncodeFault : ∀ {K tid u rs},
      tid = l.tid →
      Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u) →
      (Llama2c.BuildTokenizer.Encode.FaultAt 0x404a04 2 u ∨
       Llama2c.BuildTokenizer.Encode.FaultAt 0x404817 5 u ∨
       Llama2c.BuildTokenizer.Encode.FaultAt 0x4048fe 2 u) →
      Public.history.holds rs →
      fault K tid u rs) :
    (chatEncodePremisesAtCut (exit := exit) (fault := fault) cut facts onEncodeFault).encodeCost ≤
      Llama2c.BuildTokenizer.Encode.cost + 1 :=
  Nat.le_refl _

end ProvableZdr.Llama2c.ChatLoop
