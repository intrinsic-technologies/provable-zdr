import AesGcm.Proofs.Machine.Entry.InPlaceDecrypt.Memory
import AesGcm.Proofs.Machine.Runtime.Preservation
import AesGcm.Proofs.Machine.Runtime.Frame
import AesGcm.Proofs.Machine.Runtime.Root.Memory
import AesGcm.Proofs.AES16.KeySchedule
import AesGcm.Proofs.Machine.LIR.Aes128gcmDecryptInPlace.Frame
import AesGcm.Proofs.Machine.LIR.Aes256gcmDecryptInPlace.Frame

namespace AesGcm.Proofs.Machine.Entry.InPlaceDecrypt
open Prelude X86 X86.Machine X86.UserProcess _root_.AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift AesGcm.CFG.Refine _root_.X86Proofs
open AesGcm.Proofs.Machine.Runtime

theorem entry_key_call (use256 : Bool) (code : CodeMap)
    (hcode : ∀ x ∈ LIR.fnCode, x ∈ code) (args : Values Value Reg.count) (mem : Ram)
    (hTypes : GPRsTyped args)
    (hstack : Writable code mem (args[4].get 64 - (if use256 then 592 else 464))
      (if use256 then 592 else 464)) :
    ∃ callee continuation,
      LIR.program.runBlock (dialect code)
        ⟨(if use256 then .l101520 else .l101240), args, mem⟩ = .call callee continuation ∧
      callee.label = (if use256 then .l1057c0 else .l104370) ∧
      continuation.target = (if use256 then .l101550 else .l101270) ∧
      continuation.guard = some ⟨64, if use256 then 0x30001550 else 0x30001270⟩ ∧
      callee.store = entryMemory use256 args mem ∧
      callee.arguments[4]'(by change 4 < 53; decide) =
        ⟨64, args[4].get 64 - (if use256 then 592 else 464)⟩ ∧
      callee.arguments[7]'(by change 7 < 53; decide) =
        ⟨64, args[4].get 64 - (if use256 then 568 else 440)⟩ ∧
      callee.arguments[6]'(by change 6 < 53; decide) = ⟨64, args[7].get 64⟩ ∧
      callee.arguments[5]'(by change 5 < 53; decide) =
        ⟨64, args[4].get 64 - (if use256 then 568 else 440)⟩ ∧
      callee.arguments[3]'(by change 3 < 53; decide) = ⟨64, args[1].get 64⟩ ∧
      callee.arguments[12]'(by change 12 < 53; decide) = ⟨64, args[8].get 64⟩ ∧
      callee.arguments[13]'(by change 13 < 53; decide) = ⟨64, args[9].get 64⟩ ∧
      callee.arguments[14]'(by change 14 < 53; decide) = ⟨64, args[2].get 64⟩ ∧
      callee.arguments[15]'(by change 15 < 53; decide) = ⟨64, args[6].get 64⟩ ∧
      (∀ r : Fin 53, r.val ∈ [22,39,50,51] → callee.arguments[r] = args[r]) ∧
      GPRsTyped callee.arguments ∧ callee.store = entryMemory use256 args mem := by
  obtain ⟨callee, continuation, hrun, hl, ht, hg, h4, h7, h5, h6, h3, h12, h13, h14, h15, hk, hty, hm⟩ :=
    entry_runBlock use256 code hcode args mem hTypes hstack
  exact ⟨callee, continuation, hrun, hl, ht, hg, hm, h4, h7, h6, h5,
    h3, h12, h13, h14, h15, hk, hty, hm⟩

set_option maxHeartbeats 800000 in
theorem keySchedule_reaches (use256 : Bool) (code : CodeMap)
    (hcode : ∀ x ∈ LIR.fnCode, x ∈ code)
    (key : Vector UInt8 (AES16.variant use256).keyBytes)
    (fr : Activation) (args : Values Value Reg.count)
    (hentry : Atom.All code args fr.original
      ((if use256 then LIR.Aes256gcmDecryptInPlace.frameInfo
        else LIR.Aes128gcmDecryptInPlace.frameInfo).entryAtoms fr))
    (hTypes : GPRsTyped args)
    (hread : Readable fr.original fr.rdi (AES16.variant use256).keyBytes)
    (hkey : (span fr.rdi (AES16.variant use256).keyBytes).HasBytes
      fr.original ⟨key.toArray⟩)
    (hsep : (callStack fr).Disjoint (span fr.rdi (AES16.variant use256).keyBytes)) :
    ∃ next : LIR.lifted.Location,
      (LIR.program.sem (dialect code)).Reaches
        ⟨⟨(if use256 then .l101520 else .l101240), args, fr.original⟩, []⟩ ⟨next, []⟩ ∧
      next.label = (if use256 then .l101550 else .l101270) ∧
      Atom.All code next.arguments next.store
        (if use256 then LIR.Aes256gcmDecryptInPlace.frameAt .l101550 fr
          else LIR.Aes128gcmDecryptInPlace.frameAt .l101270 fr) ∧
      next.arguments[5]'(by change 5 < 53; decide) =
        ⟨64, fr.rsp - BitVec.ofNat 64 (frameBytes use256) + 16⟩ ∧
      GPRsTyped next.arguments ∧ RamWriteFrame fr.original next.store [fr.region] ∧
      AES16.ScheduleIn (AES16.variant use256) key
        (fr.rsp - BitVec.ofNat 64 (frameBytes use256) + 16) next.store := by
  let window : Nat := if use256 then 0xdb0 else 0xb20
  let keyWindow : Nat := if use256 then 0x260 else 0x200
  let depth : Nat := frameBytes use256 + 8
  let size : Nat := 16 * ((AES16.variant use256).Nr + 1)
  have hd : depth ≤ window := by cases use256 <;> decide
  have hks : depth + keyWindow ≤ window := by cases use256 <;> decide
  have he :
      args[4] = ⟨64, fr.rsp⟩ ∧ args[22] = ⟨1, 0⟩ ∧ args[1] = ⟨64, fr.rcx⟩ ∧
      args[2] = ⟨64, fr.rdx⟩ ∧ args[3] = ⟨64, fr.rbx⟩ ∧ args[5] = ⟨64, fr.rbp⟩ ∧
      args[6] = ⟨64, fr.rsi⟩ ∧ args[7] = ⟨64, fr.rdi⟩ ∧ args[8] = ⟨64, fr.r8⟩ ∧
      args[9] = ⟨64, fr.r9⟩ ∧ args[12] = ⟨64, fr.r12⟩ ∧ args[13] = ⟨64, fr.r13⟩ ∧
      args[14] = ⟨64, fr.r14⟩ ∧ args[15] = ⟨64, fr.r15⟩ ∧
      args[39] = ⟨32, fr.mxcsr⟩ ∧ args[50] = ⟨16, fr.ftw⟩ ∧ args[51] = ⟨16, fr.fcw⟩ ∧
      Readable fr.original fr.rsp 8 ∧ memLoad fr.original fr.rsp 64 = fr.ret ∧
      fr.ret.toNat < 2^32 ∧ Writable code fr.original (fr.rsp - BitVec.ofNat 64 window) window ∧
      fr.low.toNat + window ≤ fr.rsp.toNat ∧ fr.rsp.toNat % 16 = 8 ∧
      Readable fr.original 0x31001208 8 ∧ memLoad fr.original 0x31001208 64 = 0x30003f00 ∧
      Readable fr.original 0x31001210 8 ∧ memLoad fr.original 0x31001210 64 = 0x30003880 ∧
      Readable fr.original 0x31001228 8 ∧ memLoad fr.original 0x31001228 64 = 0x30003eb0 ∧
      Readable fr.original 0x31001230 8 ∧ memLoad fr.original 0x31001230 64 = 0x30001230 ∧
      (0x31001238 + window ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208) ∧ True := by
    cases use256 <;> exact hentry
  rcases he with ⟨h4, h22, h1, h2, h3, h5, h6, h7, h8, h9, h12, h13, h14, h15,
    h39, h50, h51, hr, hret, hretLow, hstack, hroom, halign,
    hs0r, hs0, hs1r, hs1, hs2r, hs2, hs3r, hs3, hslotSep, _⟩
  have hsp : args[4].get 64 = fr.rsp := by rw [h4]; rfl
  have hkeyPtr : args[7].get 64 = fr.rdi := by rw [h7]; rfl
  have hsub (n : Nat) (hn : n ≤ window) :
      (fr.rsp - BitVec.ofNat 64 n).toNat = fr.rsp.toNat - n := by
    have hn64 : n < 2^64 := by have := fr.rsp.isLt; omega
    have hle : BitVec.ofNat 64 n ≤ fr.rsp := by
      change n % 2^64 ≤ fr.rsp.toNat
      omega
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  let lower := fr.rsp - BitVec.ofNat 64 window
  let childSP := fr.rsp - BitVec.ofNat 64 depth
  let schedule := fr.rsp - BitVec.ofNat 64 (frameBytes use256) + 16
  have hlower : lower.toNat = fr.rsp.toNat - window := hsub window (Nat.le_refl _)
  have hchild : childSP.toNat = fr.rsp.toNat - depth := hsub depth hd
  have hschedEq : schedule = fr.rsp - BitVec.ofNat 64 (frameBytes use256 - 16) := by
    cases use256 <;> simp only [schedule, frameBytes, Bool.false_eq_true, ↓reduceIte]
    all_goals bv_omega
  have hsched : schedule.toNat = fr.rsp.toNat - (frameBytes use256 - 16) := by
    rw [hschedEq]
    exact hsub _ (by cases use256 <;> decide)
  have hentryWrite : Writable code fr.original childSP depth :=
    hstack.sub (by rw [hchild, hsub window (Nat.le_refl _)]; omega)
      (by rw [hchild, hsub window (Nat.le_refl _)]; omega)
  obtain ⟨callee, continuation, hcall, hcLabel, htarget, hguard, hmem,
      hc4, hc7, hc6, hc5, hc3, hc12, hc13, hc14, hc15, hkeep, hcTypes, _⟩ :=
    entry_key_call use256 code hcode args fr.original hTypes (by
      cases use256 <;> simpa only [hsp, childSP, depth, frameBytes,
        Bool.false_eq_true, ↓reduceIte, BitVec.ofNat_eq_ofNat] using hentryWrite)
  have hfEntry : RamWriteFrame fr.original callee.store [span childSP depth] := by
    rw [hmem]
    have hf := entryMemory_frame use256 args fr.original (by
      have hh : depth ≤ fr.rsp.toNat := by omega
      cases use256 <;> simpa only [hsp, depth, frameBytes, Bool.false_eq_true, ↓reduceIte] using hh)
    cases use256 <;> simpa only [hsp, childSP, depth, frameBytes,
      Bool.false_eq_true, ↓reduceIte, BitVec.ofNat_eq_ofNat] using hf
  have entryWithin : RegionsWithin [span childSP depth] [span lower window] := by
    intro r hin
    obtain rfl := List.mem_singleton.mp hin
    refine ⟨span lower window, by simp, ?_, ?_⟩ <;>
      simp only [span, hlower, hchild] <;> omega
  have hfWindow : RamWriteFrame fr.original callee.store [span lower window] :=
    (RamWriteFrame.refl _ _).trans hfEntry entryWithin
  have hsrcBounds := disjoint_bounds fr.low.toNat (fr.rsp.toNat + 8 - fr.low.toNat)
    fr.rdi.toNat (AES16.variant use256).keyBytes (by omega)
    (by cases use256 <;> decide) hsep
  have sourceOutside : Outside [span lower window] fr.rdi (AES16.variant use256).keyBytes := by
    refine ⟨by have := hread.low; omega, ?_⟩
    intro r hin
    obtain rfl := List.mem_singleton.mp hin
    simp only [span, hlower]
    omega
  have hkeyAfter := hasBytes_of_frame hfWindow hkey sourceOutside.1
    (outside_disjoint_span sourceOutside)
  have hbytes : ∀ i : Fin (AES16.variant use256).keyBytes,
      callee.store[fr.rdi + BitVec.ofNat 64 i.val]? = some key[i.val] := by
    intro i
    have hi : i.val < (⟨key.toArray⟩ : ByteArray).size := by
      change i.val < key.toArray.size
      rw [key.size_toArray]
      exact i.isLt
    have hh := hkeyAfter.2 ⟨i.val, hi⟩
    simpa only [span, ofNat_toNat_add, ByteArray.getElem_eq_getElem_data,
      Vector.getElem_toArray] using hh
  have c4 : (callee.arguments[4]'(by change 4 < 53; decide)).get 64 = childSP := by
    rw [hc4, hsp]
    cases use256 <;> rfl
  have c7 : (callee.arguments[7]'(by change 7 < 53; decide)).get 64 = schedule := by
    rw [hc7, hsp, hschedEq]
    cases use256 <;> rfl
  have c6 : (callee.arguments[6]'(by change 6 < 53; decide)).get 64 = fr.rdi := by
    rw [hc6, hkeyPtr]
    rfl
  let af := activationOfValues callee.store callee.arguments
    (if use256 then 0x30001550 else 0x30001270) lower
  have asp : af.rsp = childSP := c4
  have alow : af.low = lower := rfl
  have adst : af.rdi = schedule := c7
  have asrc : af.rsi = fr.rdi := c6
  have childWrite : Writable code callee.store
      ((callee.arguments[4]'(by change 4 < 53; decide)).get 64 - BitVec.ofNat 64 keyWindow)
      keyWindow := by
    rw [c4]
    have heq : childSP - BitVec.ofNat 64 keyWindow =
        fr.rsp - BitVec.ofNat 64 (depth + keyWindow) := by
      simp only [childSP, BitVec.ofNat_add]
      bv_omega
    rw [heq]
    exact (hstack.of_frame hfWindow).sub
      (by rw [hsub _ hks, hsub window (Nat.le_refl _)]; omega)
      (by rw [hsub _ hks, hsub window (Nat.le_refl _)]; omega)
  have destWrite : Writable code callee.store schedule size := by
    apply (hstack.of_frame hfWindow).sub
    · rw [hsched, hsub window (Nat.le_refl _)]
      have hh : frameBytes use256 - 16 ≤ window := by cases use256 <;> decide
      omega
    · rw [hsched, hsub window (Nat.le_refl _)]
      have hh : size ≤ frameBytes use256 - 16 := by cases use256 <;> decide
      omega
  have slotOutside (addr : BitVec 64) (hlo : 0x31001208 ≤ addr.toNat)
      (hhi : addr.toNat + 8 ≤ 0x31001238) : Outside [span lower window] addr 8 := by
    refine ⟨by omega, ?_⟩
    intro r hin
    obtain rfl := List.mem_singleton.mp hin
    simp only [span, hlower]
    omega
  have hslots : Atom.All code callee.arguments callee.store
      ((if use256 then LIR.Fn1057c0.frameInfo else LIR.Fn104370.frameInfo).callSlotAtoms
        (if use256 then LIR.Fn1057c0.frameInfo else LIR.Fn104370.frameInfo).callSlots af) := by
    have s0 := (hfWindow.memLoad_eq (slotOutside 0x31001208 (by decide) (by decide))).trans hs0
    have s1 := (hfWindow.memLoad_eq (slotOutside 0x31001210 (by decide) (by decide))).trans hs1
    have s2 := (hfWindow.memLoad_eq (slotOutside 0x31001228 (by decide) (by decide))).trans hs2
    have s3 := (hfWindow.memLoad_eq (slotOutside 0x31001230 (by decide) (by decide))).trans hs3
    have apart : 0x31001238 + keyWindow ≤ childSP.toNat ∨ childSP.toNat ≤ 0x31001208 := by
      rw [hchild]
      omega
    cases use256 <;> refine ⟨hs0r.of_frame hfWindow, s0, hs1r.of_frame hfWindow, s1,
      hs2r.of_frame hfWindow, s2, hs3r.of_frame hfWindow, s3, ?_, trivial⟩
    all_goals change _ ≤ af.rsp.toNat ∨ af.rsp.toNat ≤ 0x31001208
    all_goals rw [asp]; exact apart
  have hpre : Readable callee.store af.rsi (AES16.variant use256).keyBytes ∧
      (∀ i : Fin (AES16.variant use256).keyBytes,
        callee.store[af.rsi + BitVec.ofNat 64 i.val]? = some key[i.val]) ∧
      Writable code callee.store af.rdi size ∧
      (callStack af).Disjoint (span af.rsi (AES16.variant use256).keyBytes) ∧
      (callStack af).Disjoint (span af.rdi size) ∧
      (span af.rdi size).Disjoint (span af.rsi (AES16.variant use256).keyBytes) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [asrc]
      exact hread.of_frame hfWindow
    · rw [asrc]
      exact hbytes
    · rw [adst]
      exact destWrite
    · intro x hx hy
      apply hsep x ?_ (by simpa only [asrc] using hy)
      simp only [MemoryRegion.Contains, callStack, asp, alow, hlower, hchild] at hx ⊢
      omega
    · intro x hx hy
      simp only [MemoryRegion.Contains, callStack, span, asp, alow, adst,
        hlower, hchild, hsched] at hx hy
      have hh : depth = frameBytes use256 + 8 := rfl
      have hh' : 16 ≤ frameBytes use256 := by cases use256 <;> decide
      omega
    · intro x hx hy
      apply hsep x ?_ (by simpa only [asrc] using hy)
      simp only [MemoryRegion.Contains, callStack, span, adst, hsched] at hx ⊢
      have hh : size ≤ frameBytes use256 - 16 := by cases use256 <;> decide
      have hh' : frameBytes use256 ≤ window := by cases use256 <;> decide
      omega
  have c39 : (callee.arguments[39]'(by change 39 < 53; decide)) = ⟨32, fr.mxcsr⟩ := (hkeep 39 (by decide)).trans h39
  have c50 : (callee.arguments[50]'(by change 50 < 53; decide)) = ⟨16, fr.ftw⟩ := (hkeep 50 (by decide)).trans h50
  have c51 : (callee.arguments[51]'(by change 51 < 53; decide)) = ⟨16, fr.fcw⟩ := (hkeep 51 (by decide)).trans h51
  have hkw : (if use256 then LIR.Fn1057c0.frameInfo else LIR.Fn104370.frameInfo).window =
      keyWindow := by cases use256 <;> rfl
  obtain ⟨output, hexec, htag, hdone, ht, hf, hp⟩ :=
    callContract_exec_values LIR.lifted code (if use256 then .l1057c0 else .l104370)
      (if use256 then LIR.Fn1057c0.frameInfo else LIR.Fn104370.frameInfo)
      (fun fr ↦ [span fr.rdi size]) _ _
      (AES16.initializer_callContract use256 code hcode key)
      callee.store callee.arguments (if use256 then 0x30001550 else 0x30001270) lower
      hcTypes (by rw [c39]; rfl) (by rw [c50]; rfl) (by rw [c51]; rfl)
      ((hkeep 22 (by decide)).trans h22)
      (by rw [c4]; exact (hentryWrite.readable.of_frame hfWindow).sub (Nat.le_refl _) (by
        have hh : 8 ≤ depth := by cases use256 <;> decide
        omega))
      (by rw [c4, hmem]
          have h := (entryMemory_saved use256 args fr.original).2.2.2.2.2.2
          rw [hsp] at h
          cases use256 <;> exact h)
      (by cases use256 <;> decide)
      (by intro _; rw [hkw]; exact childWrite)
      (by rw [hkw, c4, hlower, hchild]; omega)
      (by rw [c4, hchild]
          cases use256 <;> simp only [depth, frameBytes, Bool.false_eq_true, ↓reduceIte] at hd ⊢ <;> omega)
      hslots hpre

  change Atom.All code output.values output.store
    ((if use256 then LIR.Fn1057c0.frameInfo else LIR.Fn104370.frameInfo).doneAtoms af) at hdone
  change RamWriteFrame callee.store output.store [af.region, span af.rdi size] at hf
  change AES16.ScheduleIn (AES16.variant use256) key af.rdi output.store at hp
  have hdone' : output.values[4] = ⟨64, af.rsp + 8⟩ ∧ output.values[22] = ⟨1, 0⟩ ∧
      output.values[3] = ⟨64, af.rbx⟩ ∧ output.values[5] = ⟨64, af.rbp⟩ ∧
      output.values[12] = ⟨64, af.r12⟩ ∧ output.values[13] = ⟨64, af.r13⟩ ∧
      output.values[14] = ⟨64, af.r14⟩ ∧ output.values[15] = ⟨64, af.r15⟩ ∧
      output.values[39] = ⟨32, af.mxcsr⟩ ∧ output.values[50] = ⟨16, af.ftw⟩ ∧
      output.values[51] = ⟨16, af.fcw⟩ ∧ True := by cases use256 <;> exact hdone
  rcases hdone' with ⟨ho4, ho22, ho3, ho5, ho12, ho13, ho14, ho15, ho39, ho50, ho51, _⟩
  have childWithin : RegionsWithin [af.region, span af.rdi size] [span lower window] := by
    intro r hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hin with rfl | rfl
    · refine ⟨span lower window, by simp, ?_, ?_⟩ <;>
        simp only [Activation.region, span, alow, asp, hlower, hchild] <;> omega
    · refine ⟨span lower window, by simp, ?_, ?_⟩ <;>
        simp only [span, adst, hlower, hsched]
      · have hh : frameBytes use256 ≤ window := by cases use256 <;> decide
        omega
      · have hh : size ≤ frameBytes use256 - 16 := by cases use256 <;> decide
        omega
  have hfOut : RamWriteFrame fr.original output.store [span lower window] :=
    hfWindow.trans hf childWithin
  have fullWithin : RegionsWithin [span lower window] [fr.region] := by
    intro r hin
    obtain rfl := List.mem_singleton.mp hin
    refine ⟨fr.region, by simp, ?_, ?_⟩ <;>
      simp only [span, Activation.region, hlower] <;> omega
  have hfFull : RamWriteFrame fr.original output.store [fr.region] :=
    (RamWriteFrame.refl _ _).trans hfOut fullWithin
  have hs48 : (fr.rsp - (48 : BitVec 64)).toNat = fr.rsp.toNat - 48 :=
    hsub 48 (by cases use256 <;> decide)
  have protectSaved : Outside [af.region, span af.rdi size] (fr.rsp - 48) 56 := by
    refine ⟨by rw [hs48]; have := hr.low; omega, ?_⟩
    intro r hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hin with rfl | rfl
    · right
      simp only [Activation.region, alow, asp, hlower, hchild, hs48]
      have hh : 48 ≤ depth := by cases use256 <;> decide
      omega
    · right
      simp only [span, adst, hsched, hs48]
      have hh : size + 48 ≤ frameBytes use256 - 16 := by cases use256 <;> decide
      omega
  have hfSaved : RamWriteFrame (entryMemory use256 args fr.original) output.store
      [af.region, span af.rdi size] := by rw [← hmem]; exact hf
  obtain ⟨saved5, saved15, saved14, saved13, saved12, saved3, _⟩ :=
    entryMemory_saved use256 args fr.original
  have hload (k : Nat) (hk : k ≤ 48) :
      memLoad output.store (fr.rsp - BitVec.ofNat 64 k) 64 =
      memLoad (entryMemory use256 args fr.original) (fr.rsp - BitVec.ofNat 64 k) 64 := by
    apply hfSaved.memLoad_eq
    have hout := outside_subregion (offset := 48 - k) (count := 8)
      protectSaved (by omega) (by omega)
    have he : fr.rsp - (48 : BitVec 64) + BitVec.ofNat 64 (48 - k) =
        fr.rsp - BitVec.ofNat 64 k := by
      rw [← BitVec.ofNat_sub_ofNat_of_le 48 k (by omega) (by omega)]
      bv_omega
    rwa [he] at hout
  rw [hsp, h3] at saved3
  rw [hsp, h12] at saved12
  rw [hsp, h13] at saved13
  rw [hsp, h14] at saved14
  rw [hsp, h15] at saved15
  rw [hsp, h5] at saved5
  have savedReturn : memLoad output.store fr.rsp 64 = fr.ret := by
    apply Eq.trans (hfOut.memLoad_eq (show Outside [span lower window] fr.rsp 8 from ?_)) hret
    refine ⟨Nat.le_trans hr.low (by decide), ?_⟩
    intro r hin
    obtain rfl := List.mem_singleton.mp hin
    right
    simp only [span, hlower]
    omega
  have abx : af.rbx = fr.rcx := by
    change (callee.arguments[3]'(by change 3 < 53; decide)).get 64 = fr.rcx
    rw [hc3, h1]
    rfl
  have abp : af.rbp = schedule :=
    (congrArg (fun v ↦ v.get 64) (hc5.trans hc7.symm)).trans c7
  have a12 : af.r12 = fr.r8 := by
    change (callee.arguments[12]'(by change 12 < 53; decide)).get 64 = fr.r8
    rw [hc12, h8]
    rfl
  have a13 : af.r13 = fr.r9 := by
    change (callee.arguments[13]'(by change 13 < 53; decide)).get 64 = fr.r9
    rw [hc13, h9]
    rfl
  have a14 : af.r14 = fr.rdx := by
    change (callee.arguments[14]'(by change 14 < 53; decide)).get 64 = fr.rdx
    rw [hc14, h2]
    rfl
  have a15 : af.r15 = fr.rsi := by
    change (callee.arguments[15]'(by change 15 < 53; decide)).get 64 = fr.rsi
    rw [hc15, h6]
    rfl
  have a39 : af.mxcsr = fr.mxcsr := congrArg (fun v ↦ v.get 32) c39
  have a50 : af.ftw = fr.ftw := congrArg (fun v ↦ v.get 16) c50
  have a51 : af.fcw = fr.fcw := congrArg (fun v ↦ v.get 16) c51
  have outSP : output.values[4] = ⟨64, fr.rsp - BitVec.ofNat 64 (frameBytes use256)⟩ := by
    rw [ho4, asp]
    congr 1
    simp only [childSP, depth, BitVec.ofNat_add]
    bv_omega
  have slot0 := (hfOut.memLoad_eq (slotOutside 0x31001208 (by decide) (by decide))).trans hs0
  have slot1 := (hfOut.memLoad_eq (slotOutside 0x31001210 (by decide) (by decide))).trans hs1
  have slot2 := (hfOut.memLoad_eq (slotOutside 0x31001228 (by decide) (by decide))).trans hs2
  have slot3 := (hfOut.memLoad_eq (slotOutside 0x31001230 (by decide) (by decide))).trans hs3
  let next := continuation.resume output
  have nextArgs : next.arguments = output.values := CFGCall.resume_arguments continuation output
  have nextStore : next.store = output.store := rfl
  have nextLabel : next.label = (if use256 then .l101550 else .l101270) := htarget
  have working : Atom.All code next.arguments next.store
      (if use256 then LIR.Aes256gcmDecryptInPlace.frameAt .l101550 fr
        else LIR.Aes128gcmDecryptInPlace.frameAt .l101270 fr) := by
    rw [nextArgs, nextStore]
    cases use256 <;> exact ⟨outSP, ho22, ho3.trans (congrArg (Value.mk 64) abx),
      ho12.trans (congrArg (Value.mk 64) a12), ho13.trans (congrArg (Value.mk 64) a13),
      ho14.trans (congrArg (Value.mk 64) a14), ho15.trans (congrArg (Value.mk 64) a15),
      ho39.trans (congrArg (Value.mk 32) a39), ho50.trans (congrArg (Value.mk 16) a50),
      ho51.trans (congrArg (Value.mk 16) a51), (hload 48 (by decide)).trans saved3,
      (hload 40 (by decide)).trans saved12, (hload 32 (by decide)).trans saved13,
      (hload 24 (by decide)).trans saved14, (hload 16 (by decide)).trans saved15,
      (hload 8 (by decide)).trans saved5, hr.of_frame hfFull, savedReturn, hretLow,
      hstack.of_frame hfFull, hroom, halign, hs0r.of_frame hfFull, slot0,
      hs1r.of_frame hfFull, slot1, hs2r.of_frame hfFull, slot2,
      hs3r.of_frame hfFull, slot3, hslotSep, trivial⟩
  have hexecc : LIR.program.Exec (dialect code) ⟨callee, []⟩ output := by
    change LIR.program.Exec (dialect code)
      ⟨⟨callee.label, callee.arguments, callee.store⟩, []⟩ output
    rw [hcLabel]
    exact hexec
  have ha : continuation.Accepts (dialect code) output.tag = true := by
    simp only [StackFrame.Accepts, hguard, htag]
    cases use256 <;> rfl
  have hresume := CFGCall.exec_reaches_resume hexecc continuation [] ha
  have hstep : LIR.program.step (dialect code)
      ⟨⟨(if use256 then .l101520 else .l101240), args, fr.original⟩, []⟩ =
      .next ⟨callee, [continuation]⟩ := by rw [Program.step, hcall]; rfl
  refine ⟨next, (Semantics.Reaches.single hstep).trans hresume,
    nextLabel, working, ?_, ?_, hfFull, ?_⟩
  · rw [nextArgs, ho5, abp]
  · simpa only [nextArgs] using ht
  · simpa only [nextStore, adst] using hp

end AesGcm.Proofs.Machine.Entry.InPlaceDecrypt
