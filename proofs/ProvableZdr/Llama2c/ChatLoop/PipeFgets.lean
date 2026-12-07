import ProvableZdr.Llama2c.ChatLoop.ChatPersistent
import ProvableZdr.Llama2c.ChatLoop.PipeReadCalls
import ProvableZdr.Llama2c.ChatLoop.Public.PipeVisit
import ProvableZdr.Llama2c.ChatLoop.Public.UflowEntry
import ProvableZdr.Llama2c.ChatLoop.Public.ScalarSite
import ProvableZdr.Llama2c.ChatLoop.Public.ScalarByte
import ProvableZdr.Llama2c.ChatLoop.Public.ScalarFailure
import ProvableZdr.Llama2c.ChatLoop.Prompt.BufferedReturn
import ProvableZdr.Llama2c.ChatLoop.Prompt.UflowScalar
import ProvableZdr.Llama2c.ChatLoop.Prompt.PipeGuide
import ProvableZdr.Llama2c.ChatLoop.Prompt.PipeReturn
import ProvableZdr.Llama2c.Musl.Stdio.FgetsPipeCopy
import ProvableZdr.Llama2c.Musl.Stdio.FgetsPipeMiss
import ProvableZdr.Llama2c.Musl.Stdio.FgetsString
import ProvableZdr.Llama2c.Musl.Stdio.FgetsMarker
import ProvableZdr.Llama2c.Musl.Stdio.ToreadState
import ProvableZdr.Llama2c.Musl.Stdio.Direction
import ProvableZdr.Llama2c.Basic.Direction.Frozen
import ProvableZdr.Llama2c.Calls.ErrorRoom

/-! Complete pipe-backed `fgets` loop (`pipeReadAtGateway`) from
    `Fgets.block 17` through arbitrary buffered hits, buffered misses,
    single-byte `__uflow` / `__stdio_read` refills, and EOF/error NULL returns.

    Key properties:
    - Uniform budget `fgetsPipeBudget := 127660` (`250 * 510 + 160`) covering
      every reachable `ChatInputPhase` (`system`, `user`, `endOfInput`,
      `readFailed n`) and every kernel copy split.
    - Preserves `ChatPersistent`, `PipeStdioInv`, `CallsTaskEntry`,
      `Loop.pipeSpent`, `Prompt.Sentinel`, direction flag, and `FgetsBytesKept`
      (every byte outside `[base - 32712, sp)`, `(dst, 512)`, `(stdin, 232)`,
      `(0x4177e0, 1032)`, `(0x4180ac, 4)`). -/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls

attribute [local irreducible] X86Proofs.memStore

/-! ###Pure bitvector / byte-load helpers and `FgetsBytesKept` -/

private theorem bv_sub_sub_f (x : Ptr) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv_sub_add_f (x : Ptr) (a b : Nat) (h : b ≤ a) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  have h1 : BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b = BitVec.ofNat 64 a := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  bv_omega

private theorem bv_add_add_f (x : Ptr) (a b : Nat) :
    (x + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv_sub32_zero_ext (a b : Nat) (ha : a ≤ 511) (hb : b ≤ a) :
    ((BitVec.ofNat 64 a).setWidth 32 - (BitVec.ofNat 64 b).setWidth 32).setWidth 64 =
      BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have h1 : a % 2^64 = a := Nat.mod_eq_of_lt (by omega)
  have h2 : b % 2^64 = b := Nat.mod_eq_of_lt (by omega)
  have h3 : a % 2^32 = a := Nat.mod_eq_of_lt (by omega)
  have h4 : b % 2^32 = b := Nat.mod_eq_of_lt (by omega)
  have h5 : (a - b) % 2^64 = a - b := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3, h4, h5]
  have h6 : (2^32 - b + a) % 2^32 = a - b := by
    have : 2^32 - b + a = 2^32 + (a - b) := by omega
    rw [this, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h6]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv_sub32_ne_zero (a b : Nat) (ha : a ≤ 511) (hb : b < a) :
    (BitVec.ofNat 64 a).setWidth 32 - (BitVec.ofNat 64 b).setWidth 32 ≠ 0 := by
  intro hz
  have h64 := congrArg (BitVec.setWidth 64) hz
  rw [bv_sub32_zero_ext a b ha (by omega)] at h64
  have hnat := congrArg BitVec.toNat h64
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth] at hnat
  have h0 : (0 : BitVec 32).toNat = 0 := rfl
  rw [h0] at hnat
  have h1 : (a - b) % 2^64 = a - b := Nat.mod_eq_of_lt (by omega)
  omega

private theorem bv_sub32_one_ne_zero (a : Nat) (ha1 : 1 < a) (ha2 : a ≤ 511) :
    (BitVec.ofNat 64 a).setWidth 32 - 1 ≠ 0 :=
  bv_sub32_ne_zero a 1 ha2 ha1

private theorem bv_add_ne_self (p : Ptr) (k : Nat) (hk1 : 0 < k) (hk2 : k ≤ 511) :
    p + BitVec.ofNat 64 k ≠ p := by
  intro h
  have h0 : BitVec.ofNat 64 k = 0 := by bv_omega
  have hn := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_ofNat] at hn
  have hz : (0 : BitVec 64).toNat = 0 := rfl
  rw [hz] at hn
  have hm : k % 2^64 = k := Nat.mod_eq_of_lt (by omega)
  omega

private theorem flags_or_clear48 (f : BitVec 32) (err : Bool) (h : f &&& ~~~(48 : BitVec 32) = 9) :
    (f ||| (if err then (32 : BitVec 32) else 16)) &&& ~~~(48 : BitVec 32) = 9 := by
  cases err <;> rw [BitVec.and_or_distrib_right, h]
  · change (9 : BitVec 32) ||| (16 &&& ~~~48) = 9; decide
  · change (9 : BitVec 32) ||| (32 &&& ~~~48) = 9; decide

private theorem flags_or32_and16_zero (f : BitVec 32) (h : f &&& (16 : BitVec 32) = 0) :
    (f ||| (32 : BitVec 32)) &&& (16 : BitVec 32) = 0 := by
  rw [BitVec.and_or_distrib_right, h]
  decide

private theorem memLoad_8_eq_setWidth_32 (m : KernelData) (a : Ptr) :
    memLoad m a 8 = (memLoad m a 32).setWidth 8 := by
  unfold memLoad
  change (0 : BitVec 8) ||| (BitVec.ofNat 8 (memByte m (a + BitVec.ofNat 64 0)).toNat <<< 0) =
    ((((0 : BitVec 32) ||| (BitVec.ofNat 32 (memByte m (a + BitVec.ofNat 64 0)).toNat <<< 0)) |||
      (BitVec.ofNat 32 (memByte m (a + BitVec.ofNat 64 1)).toNat <<< 8)) |||
      (BitVec.ofNat 32 (memByte m (a + BitVec.ofNat 64 2)).toNat <<< 16) |||
      (BitVec.ofNat 32 (memByte m (a + BitVec.ofNat 64 3)).toNat <<< 24)).setWidth 8
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    Nat.sub_zero, hi, decide_true, Bool.true_and]
  have h16 : i < 16 := by omega
  have h24 : i < 24 := by omega
  have h32 : i < 32 := by omega
  have hlt : (memByte m a).toNat < 2^32 := Nat.lt_trans (memByte m a).toBitVec.isLt (by decide)
  simp [h16, h24, h32, hi, BitVec.getElem_eq_testBit_toNat, Nat.mod_eq_of_lt hlt]

private theorem test_byte_16_eq_zero {m : KernelData} {a : Ptr}
    (h : memLoad m a 32 &&& (16 : BitVec 32) = 0) :
    memLoad m a 8 &&& (16 : BitVec 8) = 0 := by
  rw [memLoad_8_eq_setWidth_32]
  have h8 := congrArg (BitVec.setWidth 8) h
  simpa using h8

private theorem idxOf_eq_length_of_not_mem {α : Type} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {xs : List α}, a ∉ xs → xs.idxOf a = xs.length
  | [], _ => rfl
  | x :: xs, h => by
    have hne : (x == a) = false := beq_eq_false_iff_ne.mpr (fun he => h (he ▸ List.mem_cons_self))
    simp [List.idxOf_cons, hne, idxOf_eq_length_of_not_mem (fun hm => h (List.mem_cons_of_mem x hm))]

private theorem taskEntry_of_kept_f {m k : KernelData} {W : List Range} {tid : Tid}
    (fr : KeptBytes m k W) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid := by
  obtain ⟨_, eq⟩ := fr.eq
  exact ⟨by rw [eq]; exact h.current, fun t' tk ht' => h.alone t' tk (by rw [eq] at ht'; exact ht')⟩

private theorem readable_of_space_f {m k : KernelData} {a : Ptr} {n : Nat}
    (h : Memory.space k = Memory.space m) (r : Readable m a n) : Readable k a n :=
  ⟨r.1, Accessible.of_space' h r.2⟩

private theorem writable_of_space_f {m k : KernelData} {cm : UserProcess.CodeMap} {a : Ptr} {n : Nat}
    (h : Memory.space k = Memory.space m) (w : Writable cm m a n) : Writable cm k a n :=
  ⟨w.1, Accessible.of_space' h w.2.1, fun x hx => Apart.of_space' h (w.2.2 x hx)⟩

private theorem toNat_add_ofNat_small {a : Ptr} {n i : Nat}
    (h : a.toNat + n ≤ Memory.userLimit) (hi : i < n) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i :=
  toNat_add_ofNat h hi

private theorem pipeSpent_eq_of_static_f {l : Launch} {m k : KernelData}
    (hSink : k.pipe? l.ports.sink = m.pipe? l.ports.sink)
    (o40 : field k stdout 40 64 = field m stdout 40 64)
    (o56 : field k stdout 56 64 = field m stdout 56 64)
    (e40 : field k stderr 40 64 = field m stderr 40 64)
    (e56 : field k stderr 56 64 = field m stderr 56 64) :
    Loop.pipeSpent l k = Loop.pipeSpent l m := by
  unfold Loop.pipeSpent pipeWritten stdoutPending stderrPending filePending
  change (Spec.Llama2c.pipeBytes { l.initial with external := k } l.ports.sink).length +
    ((field k stdout 40 64).toNat - (field k stdout 56 64).toNat) +
    ((field k stderr 40 64).toNat - (field k stderr 56 64).toNat) =
    (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
    ((field m stdout 40 64).toNat - (field m stdout 56 64).toNat) +
    ((field m stderr 40 64).toNat - (field m stderr 56 64).toNat)
  have pb : Spec.Llama2c.pipeBytes { l.initial with external := k } l.ports.sink =
      Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink := by
    simp only [Spec.Llama2c.pipeBytes, hSink]
  rw [pb, o40, o56, e40, e56]

private theorem pipeInputWindow_of_ext {l s1 s2 suffix} (h : s2.external = s1.external)
    (w : PipeInputWindow l s1 suffix) : PipeInputWindow l s2 suffix := by
  obtain ⟨buf, hb, hp⟩ := w
  exact ⟨buf, h ▸ hb, by simpa only [Spec.Llama2c.pipeBytes, h] using hp⟩

/-- Byte-preservation footprint of `fgets` (from loop block 17 onward):
    every byte below `Memory.userLimit` outside `[base - 32712, sp)`,
    `(dst, 512)`, `(stdin, Musl.Stdio.fileBytes)`, `(0x4177e0, 1032)`, and
    `(0x4180ac, 4)` is unchanged. -/
def FgetsBytesKept (entry : KernelState) (sp dst : Ptr) (m m' : KernelData) : Prop :=
  ∀ x : Ptr, x.toNat < Memory.userLimit →
    (x.toNat < (mainBase entry + 968).toNat - 32712 ∨ sp.toNat ≤ x.toNat) →
    (x.toNat < dst.toNat ∨ dst.toNat + 512 ≤ x.toNat) →
    (x.toNat < stdin.toNat ∨ stdin.toNat + Musl.Stdio.fileBytes ≤ x.toNat) →
    (x.toNat < 0x4177e0 ∨ 0x4177e0 + 1032 ≤ x.toNat) →
    (x.toNat < 0x4180ac ∨ 0x4180ac + 4 ≤ x.toNat) →
    memByte m' x = memByte m x

theorem FgetsBytesKept.refl (entry : KernelState) (sp dst : Ptr) (m : KernelData) :
    FgetsBytesKept entry sp dst m m :=
  fun _ _ _ _ _ _ _ => rfl

theorem FgetsBytesKept.trans {entry sp dst m1 m2 m3}
    (h1 : FgetsBytesKept entry sp dst m1 m2) (h2 : FgetsBytesKept entry sp dst m2 m3) :
    FgetsBytesKept entry sp dst m1 m3 :=
  fun x hx hs hd hi hb he => (h2 x hx hs hd hi hb he).trans (h1 x hx hs hd hi hb he)

theorem FgetsBytesKept.mono {entry sp1 sp2 dst m m'}
    (h : FgetsBytesKept entry sp1 dst m m') (hle : sp1.toNat ≤ sp2.toNat) :
    FgetsBytesKept entry sp2 dst m m' :=
  fun x hx hs hd hi hb he => h x hx (hs.imp_right (Nat.le_trans hle)) hd hi hb he

theorem FgetsBytesKept.of_bytes {l entry sp dst m m'} {W : List Range}
    (p : ChatPersistent l entry m)
    (hOut : ∀ x : Ptr, x.toNat < Memory.userLimit →
      (∀ w ∈ W, Apart m x 1 w.1 w.2) → memByte m' x = memByte m x)
    (hW : ∀ w ∈ W,
      ((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ sp.toNat) ∨
      Within w (dst, 512) ∨
      Within w (stdin, Musl.Stdio.fileBytes) ∨
      Within w (0x4177e0, 1032) ∨
      Within w (0x4180ac, 4))
    (hSpHi : sp.toNat ≤ Memory.userLimit)
    (hDstHi : dst.toNat + 512 ≤ Memory.userLimit) :
    FgetsBytesKept entry sp dst m m' := by
  have limIn : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by decide
  have limBuf : (0x4177e0 : Ptr).toNat + 1032 ≤ Memory.userLimit := by decide
  have limErr : (0x4180ac : Ptr).toNat + 4 ≤ Memory.userLimit := by decide
  have hB0 : (0x4177e0 : Ptr).toNat = 0x4177e0 := rfl
  have hE0 : (0x4180ac : Ptr).toNat = 0x4180ac := rfl
  intro x hx hs hd hi hb he
  apply hOut x hx
  intro w hw
  rcases hW w hw with h1 | h2 | h3 | h4 | h5
  · exact p.window.injective.apart (by omega) (by omega)
      (by rcases hs with hL | hR
          · exact .inl (by change x.toNat + 1 ≤ w.1.toNat; omega)
          · exact .inr (by change w.1.toNat + w.2 ≤ x.toNat; omega))
  · exact p.window.injective.apart (by omega) (Nat.le_trans h2.2 hDstHi)
      (by dsimp only [Within] at h2; rcases hd with hL | hR
          · exact .inl (by change x.toNat + 1 ≤ w.1.toNat; omega)
          · exact .inr (by change w.1.toNat + w.2 ≤ x.toNat; omega))
  · exact p.window.injective.apart (by omega) (Nat.le_trans h3.2 limIn)
      (by dsimp only [Within] at h3; rcases hi with hL | hR
          · exact .inl (by change x.toNat + 1 ≤ w.1.toNat; omega)
          · exact .inr (by change w.1.toNat + w.2 ≤ x.toNat; omega))
  · exact p.window.injective.apart (by omega) (Nat.le_trans h4.2 limBuf)
      (by dsimp only [Within] at h4; rcases hb with hL | hR
          · exact .inl (by change x.toNat + 1 ≤ w.1.toNat; omega)
          · exact .inr (by change w.1.toNat + w.2 ≤ x.toNat; omega))
  · exact p.window.injective.apart (by omega) (Nat.le_trans h5.2 limErr)
      (by dsimp only [Within] at h5; rcases he with hL | hR
          · exact .inl (by change x.toNat + 1 ≤ w.1.toNat; omega)
          · exact .inr (by change w.1.toNat + w.2 ≤ x.toNat; omega))

/-- Every byte in the 512-byte destination buffer `(dst, 512)` is unchanged. -/
def DestBytesKept (dst : Ptr) (m m' : KernelData) : Prop :=
  ∀ i : Nat, i < 512 → memByte m' (dst + BitVec.ofNat 64 i) = memByte m (dst + BitVec.ofNat 64 i)

theorem DestBytesKept.refl (dst : Ptr) (m : KernelData) : DestBytesKept dst m m :=
  fun _ _ => rfl

theorem DestBytesKept.trans {dst m1 m2 m3}
    (h1 : DestBytesKept dst m1 m2) (h2 : DestBytesKept dst m2 m3) :
    DestBytesKept dst m1 m3 :=
  fun i hi => (h2 i hi).trans (h1 i hi)

theorem DestBytesKept.load8 {dst m m'} (h : DestBytesKept dst m m')
    {i : Nat} (hi : i < 512) :
    memLoad m' (dst + BitVec.ofNat 64 i) 8 = memLoad m (dst + BitVec.ofNat 64 i) 8 := by
  apply memLoad_congr; intro j hj
  have h0 : j = 0 := by omega
  subst h0
  simpa using h i hi

theorem DestBytesKept.sentinel {dst m m'} (h : DestBytesKept dst m m')
    (hSent : Prompt.Sentinel m dst) : Prompt.Sentinel m' dst :=
  (h.load8 (by decide : 511 < 512)).trans hSent

theorem FgetsBytesKept.of_kept {l entry sp dst m m'} {W : List Range}
    (p : ChatPersistent l entry m) (fr : KeptBytes m m' W)
    (hW : ∀ w ∈ W,
      ((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ sp.toNat) ∨
      Within w (dst, 512) ∨
      Within w (stdin, Musl.Stdio.fileBytes) ∨
      Within w (0x4177e0, 1032) ∨
      Within w (0x4180ac, 4))
    (hSpHi : sp.toNat ≤ Memory.userLimit)
    (hDstHi : dst.toNat + 512 ≤ Memory.userLimit) :
    FgetsBytesKept entry sp dst m m' :=
  FgetsBytesKept.of_bytes p (fun x hx hap => fr.bytes x hx hap) hW hSpHi hDstHi

/-- Any byte at `x ≥ sp` outside `(dst, 512)` is unchanged by `FgetsBytesKept`. -/
theorem FgetsBytesKept.aboveOutsideDest {l entry sp dst m m'}
    (h : FgetsBytesKept entry sp dst m m')
    (_ : ChatPersistent l entry m)
    (hSpLo : 0x419000 ≤ sp.toNat)
    {x : Ptr} (hx1 : sp.toNat ≤ x.toNat) (hx2 : x.toNat < Memory.userLimit)
    (hOutDst : x.toNat < dst.toNat ∨ dst.toNat + 512 ≤ x.toNat) :
    memByte m' x = memByte m x := by
  have hIn : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  have hBuf : 0x4177e0 + 1032 ≤ 0x419000 := by decide
  have hErr : 0x4180ac + 4 ≤ 0x419000 := by decide
  exact h x hx2 (.inr hx1) hOutDst (.inr (by omega)) (.inr (by omega)) (.inr (by omega))

/-- Any byte below `0x419000` outside `(stdin, 232)`, `(0x4177e0, 1032)`, `(0x4180ac, 4)`
    is unchanged by `FgetsBytesKept`. -/
theorem FgetsBytesKept.staticOutside {l entry sp dst m m'}
    (h : FgetsBytesKept entry sp dst m m')
    (p : ChatPersistent l entry m)
    (hDstLo : 0x419000 ≤ dst.toNat)
    {x : Ptr} (hx : x.toNat < 0x419000)
    (hIn : x.toNat < stdin.toNat ∨ stdin.toNat + Musl.Stdio.fileBytes ≤ x.toNat)
    (hBuf : x.toNat < 0x4177e0 ∨ 0x4177e0 + 1032 ≤ x.toNat)
    (hErr : x.toNat < 0x4180ac ∨ 0x4180ac + 4 ≤ x.toNat) :
    memByte m' x = memByte m x := by
  have hSb := p.layout.stackBase
  have hLim : 0x419000 ≤ Memory.userLimit := by decide
  exact h x (by omega) (.inl (by omega)) (.inl (by omega)) hIn hBuf hErr

theorem FgetsBytesKept.loadAboveOutsideDest {l entry sp dst m m'}
    (h : FgetsBytesKept entry sp dst m m')
    (p : ChatPersistent l entry m)
    (hSpLo : 0x419000 ≤ sp.toNat)
    {a : Ptr} {bits : Nat} (ha1 : sp.toNat ≤ a.toNat)
    (ha2 : a.toNat + bits / 8 ≤ Memory.userLimit)
    (hOutDst : a.toNat + bits / 8 ≤ dst.toNat ∨ dst.toNat + 512 ≤ a.toNat) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr
  intro i hi
  have addr := toNat_add_ofNat ha2 hi
  exact h.aboveOutsideDest p hSpLo (by rw [addr]; omega) (by rw [addr]; omega)
    (by rcases hOutDst with hL | hR
        · left; rw [addr]; omega
        · right; rw [addr]; omega)

theorem FgetsBytesKept.loadStaticOutside {l entry sp dst m m'}
    (h : FgetsBytesKept entry sp dst m m')
    (p : ChatPersistent l entry m)
    (hDstLo : 0x419000 ≤ dst.toNat)
    {a : Ptr} {bits : Nat} (ha : a.toNat + bits / 8 ≤ 0x419000)
    (hIn : NumDisjoint (a, bits / 8) (stdin, Musl.Stdio.fileBytes))
    (hBuf : NumDisjoint (a, bits / 8) (0x4177e0, 1032))
    (hErr : NumDisjoint (a, bits / 8) (0x4180ac, 4)) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr
  intro i hi
  have hLim : a.toNat + bits / 8 ≤ Memory.userLimit := Nat.le_trans ha (by decide)
  have hB0 : (0x4177e0 : Ptr).toNat = 0x4177e0 := rfl
  have hE0 : (0x4180ac : Ptr).toNat = 0x4180ac := rfl
  have addr := toNat_add_ofNat hLim hi
  exact h.staticOutside p hDstLo (by rw [addr]; omega)
    (by rcases hIn with hL | hR
        · left; rw [addr]; dsimp only at hL; omega
        · right; rw [addr]; dsimp only at hR; omega)
    (by rcases hBuf with hL | hR
        · left; rw [addr]; dsimp only at hL; omega
        · right; rw [addr]; dsimp only at hR; omega)
    (by rcases hErr with hL | hR
        · left; rw [addr]; dsimp only at hL; omega
        · right; rw [addr]; dsimp only at hR; omega)

/-- Transport `HeapInv` and preserve every live allocation byte across `FgetsBytesKept`. -/
theorem FgetsBytesKept.heapInv {l entry H sp dst m m'}
    (p : ChatPersistent l entry m)
    (inv : HeapInv (heapEnv l) m H)
    (hSp : m'.currentSpace? = m.currentSpace?)
    (hFs : m'.fileSystem = m.fileSystem)
    (hKept : FgetsBytesKept entry sp dst m m')
    (hSpHi : sp.toNat ≤ (mainBase entry + 968).toNat + 56)
    (hDstIn : (mainBase entry + 968).toNat - 32712 ≤ dst.toNat ∧
      dst.toNat + 512 ≤ (mainBase entry + 968).toNat + 56) :
    HeapInv (heapEnv l) m' H ∧ BytesKept m m' H.allocs := by
  have view : Memory.space m' = Memory.space m := by simp [Memory.space, hSp]
  have baseWin := p.window.base
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
  rw [baseWin] at fxLo fxHi
  have self (x : Range) : Within x x := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have offStack : OffHeapRange H ((mainBase entry + 968) - BitVec.ofNat 64 32712, 32768) := by
    refine ⟨by rw [baseWin]; omega, fun r hr => ?_, ?_, ?_⟩
    · exact NumDisjoint.within (self r.range) (by unfold Within; dsimp only; rw [baseWin]; omega)
        (inv.1.regionsForeign r hr fx hfx)
    · unfold NumDisjoint; rw [baseWin]; left; change 0x417400 + 0x3a0 ≤ _; omega
    · intro f hf
      have all : ∀ f ∈ rodataFields ++ globalFields, f.addr.toNat + f.width ≤ 0x419000 := by decide +kernel
      have := all f hf
      exact .inl (by change f.addr.toNat + f.width ≤ _; rw [baseWin]; omega)
  have offData : ∀ u : Range, Within u (0x416fa0, 0x1220) →
      NumDisjoint u (ctxAddr, ctxSize) →
      (∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range u) → OffHeapRange H u := by
    intro u hu hctx hfields
    refine ⟨Nat.le_trans hu.2 (by decide), fun r hr => ?_, hctx.symm, hfields⟩
    exact NumDisjoint.within (self r.range) hu (inv.1.regionsForeign r hr _ p.layout.dataSeg)
  have offIn : OffHeapRange H (stdin, Musl.Stdio.fileBytes) :=
    offData (stdin, Musl.Stdio.fileBytes) (by unfold Within; decide) (by unfold NumDisjoint; decide)
      (by intro f hf; have all : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range (stdin, Musl.Stdio.fileBytes) := by unfold NumDisjoint; decide +kernel
          exact all f hf)
  have offBuf : OffHeapRange H (0x4177e0, 1032) :=
    offData (0x4177e0, 1032) (by unfold Within; decide) (by unfold NumDisjoint; decide)
      (by intro f hf; have all : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range (0x4177e0, 1032) := by unfold NumDisjoint; decide +kernel
          exact all f hf)
  have offErr : OffHeapRange H (0x4180ac, 4) :=
    offData (0x4180ac, 4) (by unfold Within; decide) (by unfold NumDisjoint; decide)
      (by intro f hf; have all : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range (0x4180ac, 4) := by unfold NumDisjoint; decide +kernel
          exact all f hf)
  have byteEq {a : Ptr} {n : Nat} (hLowA : a.toNat + n ≤ Memory.userLimit)
      (hSt : NumDisjoint (a, n) ((mainBase entry + 968) - BitVec.ofNat 64 32712, 32768))
      (hIn : NumDisjoint (a, n) (stdin, Musl.Stdio.fileBytes))
      (hBuf : NumDisjoint (a, n) (0x4177e0, 1032))
      (hErr : NumDisjoint (a, n) (0x4180ac, 4)) :
      ∀ i < n, memByte m' (a + BitVec.ofNat 64 i) = memByte m (a + BitVec.ofNat 64 i) := by
    intro i hi
    have addr := toNat_add_ofNat hLowA hi
    have subW : Within (a + BitVec.ofNat 64 i, 1) (a, n) := by unfold Within; dsimp only; rw [addr]; omega
    apply hKept (a + BitVec.ofNat 64 i) (by omega)
    · rcases hSt with hL | hR
      · left; dsimp only at hL; rw [baseWin] at hL; omega
      · right; dsimp only at hR; rw [baseWin] at hR; omega
    · rcases hSt with hL | hR
      · left; dsimp only at hL; rw [baseWin] at hL; omega
      · right; dsimp only at hR; rw [baseWin] at hR; omega
    · exact NumDisjoint.within subW (self _) hIn
    · exact NumDisjoint.within subW (self _) hBuf
    · exact NumDisjoint.within subW (self _) hErr
  have rdOf {a n} (h : Readable m a n) : Readable m' a n := ⟨h.1, Accessible.of_space' view h.2⟩
  have wrOf {a n} (h : Writable (heapEnv l).code m a n) : Writable (heapEnv l).code m' a n :=
    ⟨h.1, Accessible.of_space' view h.2.1, fun x hx => Apart.of_space' view (h.2.2 x hx)⟩
  have inv' : HeapInv (heapEnv l) m' H := by
    refine ⟨inv.1, ⟨?_, fun r hr hk => ⟨rdOf (inv.2.1.rw r hr hk).1, wrOf (inv.2.1.rw r hr hk).2⟩,
      ⟨rdOf inv.2.1.ctxRW.1, wrOf inv.2.1.ctxRW.2⟩⟩,
      ⟨by rw [view]; exact inv.2.2.budget,
       fun r hr x hx1 hx2 bp off hloc => by rw [hFs]; rw [view] at hloc; exact inv.2.2.noFile r hr x hx1 hx2 bp off hloc,
       fun r hr x hx1 hx2 => by rw [view]; exact inv.2.2.regionsAnon r hr x hx1 hx2,
       fun x hx => by obtain ⟨hp, hm⟩ := inv.2.2.foreignMapped x hx; exact ⟨hp, fun i hi => by rw [view]; exact hm i hi⟩,
       fun s hs => inv.2.2.brk s (hSp ▸ hs)⟩⟩
    intro f hf
    obtain ⟨hrd, hval⟩ := inv.2.1.fields f hf
    refine ⟨rdOf hrd, ?_⟩
    have heq : memLoad m' f.addr (8 * f.width) = memLoad m f.addr (8 * f.width) :=
      memLoad_congr fun i hi => byteEq hrd.1
        (Llama2c.Calls.fieldApart inv.1.layout offStack hf)
        (Llama2c.Calls.fieldApart inv.1.layout offIn hf)
        (Llama2c.Calls.fieldApart inv.1.layout offBuf hf)
        (Llama2c.Calls.fieldApart inv.1.layout offErr hf) i (by omega)
    rw [heq]; exact hval
  have keptAllocs : BytesKept m m' H.allocs := by
    intro a ha i hi
    obtain ⟨r, hr, _, hlo, hhi⟩ := inv.1.allocsGroup a ha
    have aLim : a.1.toNat + a.2 ≤ Memory.userLimit :=
      Nat.le_trans hhi (inv.1.regionsLow r hr)
    have aSub : Within a r.range := ⟨hlo, hhi⟩
    have dSt := NumDisjoint.within aSub
      (show Within ((mainBase entry + 968) - BitVec.ofNat 64 32712, 32768) fx by
        unfold Within; dsimp only; rw [baseWin]; omega)
      (inv.1.regionsForeign r hr fx hfx)
    have dData := NumDisjoint.within aSub (self _) (inv.1.regionsForeign r hr _ p.layout.dataSeg)
    exact byteEq aLim dSt
      (NumDisjoint.within (self a) (show Within (stdin, Musl.Stdio.fileBytes) (0x416fa0, 0x1220) by unfold Within; decide) dData)
      (NumDisjoint.within (self a) (show Within (0x4177e0, 1032) (0x416fa0, 0x1220) by unfold Within; decide) dData)
      (NumDisjoint.within (self a) (show Within (0x4180ac, 4) (0x416fa0, 0x1220) by unfold Within; decide) dData) i hi
  exact ⟨inv', keptAllocs⟩

/-- Transport `PipeStdioInv` and `Loop.pipeSpent` across any `FgetsBytesKept` update. -/
theorem stdioInv_of_fgetsKept {l entry H sp dst m m'}
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (fbk : FgetsBytesKept entry sp dst m m')
    (hDstLo : 0x419000 ≤ dst.toNat)
    (view : Memory.space m' = Memory.space m)
    (pipes : PipeFrame l { l.initial with external := m' })
    (sinkEq : m'.pipe? l.ports.sink = m.pipe? l.ports.sink)
    (staticIn' : FileRep m' stdin .stdin)
    (input' : StdinWindow l { l.initial with external := m' }) :
    PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m' } ∧
      Loop.pipeSpent l m' = Loop.pipeSpent l m := by
  have loadOut {off bits : Nat} (hmem : (off, bits) ∈ repWords) :
      field m' stdout off bits = field m stdout off bits := by
    have fit := repWordsFit (off, bits) hmem
    have addr := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
    have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    have dIn : NumDisjoint (stdout, Musl.Stdio.fileBytes) (stdin, Musl.Stdio.fileBytes) := by unfold NumDisjoint; decide
    have dBuf : NumDisjoint (stdout, Musl.Stdio.fileBytes) (0x4177e0, 1032) := by unfold NumDisjoint; decide
    have dErr : NumDisjoint (stdout, Musl.Stdio.fileBytes) (0x4180ac, 4) := by unfold NumDisjoint; decide
    have subW : Within (stdout + BitVec.ofNat 64 off, bits / 8) (stdout, Musl.Stdio.fileBytes) := by
      unfold Within; dsimp only; rw [addr]; omega
    exact fbk.loadStaticOutside p hDstLo (by rw [addr]; omega)
      (NumDisjoint.within subW ⟨Nat.le_refl _, Nat.le_refl _⟩ dIn)
      (NumDisjoint.within subW ⟨Nat.le_refl _, Nat.le_refl _⟩ dBuf)
      (NumDisjoint.within subW ⟨Nat.le_refl _, Nat.le_refl _⟩ dErr)
  have loadErr {off bits : Nat} (hmem : (off, bits) ∈ repWords) :
      field m' stderr off bits = field m stderr off bits := by
    have fit := repWordsFit (off, bits) hmem
    have addr := toNat_add_ofNat (a := stderr) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
    have hErrHi : stderr.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    have dIn : NumDisjoint (stderr, Musl.Stdio.fileBytes) (stdin, Musl.Stdio.fileBytes) := by unfold NumDisjoint; decide
    have dBuf : NumDisjoint (stderr, Musl.Stdio.fileBytes) (0x4177e0, 1032) := by unfold NumDisjoint; decide
    have dErr : NumDisjoint (stderr, Musl.Stdio.fileBytes) (0x4180ac, 4) := by unfold NumDisjoint; decide
    have subW : Within (stderr + BitVec.ofNat 64 off, bits / 8) (stderr, Musl.Stdio.fileBytes) := by
      unfold Within; dsimp only; rw [addr]; omega
    exact fbk.loadStaticOutside p hDstLo (by rw [addr]; omega)
      (NumDisjoint.within subW ⟨Nat.le_refl _, Nat.le_refl _⟩ dIn)
      (NumDisjoint.within subW ⟨Nat.le_refl _, Nat.le_refl _⟩ dBuf)
      (NumDisjoint.within subW ⟨Nat.le_refl _, Nat.le_refl _⟩ dErr)
  have staticOut' : FileRep m' stdout .stdout :=
    stdio.staticOut.words (readable_of_space_f view stdio.staticOut.readable)
      (writable_of_space_f view stdio.staticOut.writable)
      (readable_of_space_f view stdio.staticOut.bufRead)
      (writable_of_space_f view stdio.staticOut.bufWrite) (fun _ _ h => loadOut h)
  have staticErr' : FileRep m' stderr .stderr :=
    stdio.staticErr.words (readable_of_space_f view stdio.staticErr.readable)
      (writable_of_space_f view stdio.staticErr.writable)
      (readable_of_space_f view stdio.staticErr.bufRead)
      (writable_of_space_f view stdio.staticErr.bufWrite) (fun _ _ h => loadErr h)
  have spentEq : Loop.pipeSpent l m' = Loop.pipeSpent l m :=
    pipeSpent_eq_of_static_f sinkEq
      (loadOut (by decide)) (loadOut (by decide)) (loadErr (by decide)) (loadErr (by decide))
  have loadCell {a : Ptr} {bits : Nat} (ha : (a, bits) ∈ Refill.globalWords) :
      memLoad m' a bits = memLoad m a bits := by
    have hAll : ∀ r ∈ Refill.globalWords,
        r.1.toNat + r.2 / 8 ≤ 0x419000 ∧
        NumDisjoint (r.1, r.2 / 8) (stdin, Musl.Stdio.fileBytes) ∧
        NumDisjoint (r.1, r.2 / 8) (0x4177e0, 1032) ∧
        NumDisjoint (r.1, r.2 / 8) (0x4180ac, 4) := by
      unfold NumDisjoint; decide +kernel
    obtain ⟨h1, h2, h3, h4⟩ := hAll (a, bits) ha
    exact fbk.loadStaticOutside p hDstLo h1 h2 h3 h4
  have errLbf : field m' stderr 144 32 = field m stderr 144 32 :=
    fbk.loadStaticOutside p hDstLo (by decide)
      (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)
  refine ⟨{
    staticIn := staticIn'
    staticOut := staticOut'
    staticErr := staticErr'
    references := fun pair hp => by
      obtain ⟨hrd, hval⟩ := stdio.references pair hp
      refine ⟨readable_of_space_f view hrd, (loadCell ?_).trans hval⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    pipes := pipes
    stderrLbf := errLbf.trans stdio.stderrLbf
    noThreads := ⟨readable_of_space_f view stdio.noThreads.1, (loadCell (by decide)).trans stdio.noThreads.2⟩
    needLocks := ⟨readable_of_space_f view stdio.needLocks.1, (loadCell (by decide)).trans stdio.needLocks.2⟩
    listLock := ⟨readable_of_space_f view stdio.listLock.1, (loadCell (by decide)).trans stdio.listLock.2⟩
    listHead := ⟨readable_of_space_f view stdio.listHead.1, writable_of_space_f view stdio.listHead.2⟩
    links := (loadCell (by decide)).trans stdio.links
    distinct := .nil
    kinds := .nil
    two := by decide
    heapFiles := by simp
    slotsApart := by simp
    staticApart := by simp
    input := input'
    budget := by
      change Loop.pipeSpent l m' ≤ Spec.Llama2c.outMax
      rw [spentEq]
      exact stdio.budget
  }, spentEq⟩

/-- Every suffix of a `ChatInputPhase` yields a `StdinWindow`. -/
theorem stdinWindow_of_suffix {l s} {phase : ChatInputPhase} {lost suffix : List UInt8}
    (hSplit : phase.remaining l = lost ++ suffix)
    (hWin : PipeInputWindow l s suffix) : StdinWindow l s := by
  have same : ∃ n, (Spec.Llama2c.stdin l.sys l.user).drop n = phase.remaining l := by
    cases phase with
    | system => exact ⟨0, rfl⟩
    | user =>
      refine ⟨(l.sys ++ [10]).length, ?_⟩
      simp [ChatInputPhase.remaining, Spec.Llama2c.stdin, List.append_assoc]
    | endOfInput => exact ⟨(Spec.Llama2c.stdin l.sys l.user).length, List.drop_length⟩
    | readFailed n => exact ⟨n, rfl⟩
  obtain ⟨n, hn⟩ := same
  refine ⟨n + lost.length, ?_⟩
  have hdrop : (Spec.Llama2c.stdin l.sys l.user).drop (n + lost.length) = suffix := by
    rw [← List.drop_drop, hn, hSplit, List.drop_left]
  rwa [hdrop]

/-- Every `ChatInputPhase` is either empty (`[]`) or starts with a valid
    LF-terminated line `body ++ [10]` (`body.length ≤ 510`, `0 ∉ body`, `10 ∉ body`)
    followed by the next `ChatInputPhase`. -/
theorem phaseRemaining_decomp (l : Launch) (phase : ChatInputPhase) :
    phase.remaining l = [] ∨
    ∃ (body : List UInt8) (nextPhase : ChatInputPhase),
      phase.remaining l = (body ++ [10]) ++ nextPhase.remaining l ∧
      body.length ≤ 510 ∧ (0 : UInt8) ∉ body ∧ (10 : UInt8) ∉ body := by
  obtain ⟨⟨hSysLen, hSys0, hSys10⟩, ⟨hUsrLen, hUsr0, hUsr10⟩⟩ := l.ok.prompts
  change l.sys.length ≤ 510 at hSysLen
  change l.user.length ≤ 510 at hUsrLen
  cases phase with
  | system =>
    right
    refine ⟨l.sys, .user, ?_, hSysLen, hSys0, hSys10⟩
    simp [ChatInputPhase.remaining, Spec.Llama2c.stdin, List.append_assoc]
  | user =>
    right
    refine ⟨l.user, .endOfInput, ?_, hUsrLen, hUsr0, hUsr10⟩
    simp [ChatInputPhase.remaining]
  | endOfInput => left; rfl
  | readFailed n =>
    change (l.sys ++ [10] ++ l.user ++ [10]).drop n = [] ∨ _
    by_cases h1 : n ≤ l.sys.length
    · right
      refine ⟨l.sys.drop n, .user, ?_, by simp; omega,
        fun h => hSys0 (List.mem_of_mem_drop h), fun h => hSys10 (List.mem_of_mem_drop h)⟩
      simp only [ChatInputPhase.remaining, Spec.Llama2c.stdin, List.append_assoc, List.drop_append]
      have hSub : n - l.sys.length = 0 := by omega
      simp [hSub]
    · by_cases h2 : n ≤ l.sys.length + 1 + l.user.length
      · right
        let k := n - (l.sys.length + 1)
        refine ⟨l.user.drop k, .endOfInput, ?_, by simp; omega,
          fun h => hUsr0 (List.mem_of_mem_drop h), fun h => hUsr10 (List.mem_of_mem_drop h)⟩
        change (l.sys ++ [10] ++ l.user ++ [10]).drop n = (l.user.drop k ++ [10]) ++ []
        have hEq1 : l.sys ++ [10] ++ l.user ++ [10] = (l.sys ++ [10]) ++ (l.user ++ [10]) := by
          simp [List.append_assoc]
        rw [hEq1, List.drop_append]
        have hDrop1 : (l.sys ++ [10]).drop n = [] := List.drop_eq_nil_of_le (by simp; omega)
        have hLen1 : (l.sys ++ [10]).length = l.sys.length + 1 := by simp
        rw [hDrop1, List.nil_append, hLen1]
        change (l.user ++ [10]).drop k = (l.user.drop k ++ [10]) ++ []
        rw [List.append_nil, List.drop_append]
        have hSub : k - l.user.length = 0 := by dsimp [k]; omega
        simp [hSub]
      · left
        apply List.drop_eq_nil_of_le
        simp; omega

/-! ###`fgets` CFG helpers at arbitrary `filled ≤ 510` -/

/-- Generalization of `Fgets.Child` to an arbitrary offset `filled ≤ 510`
    inside the destination buffer. -/
structure ChildAt (c inner : Call) (m : KernelData) (filled : Nat) : Prop where
  file : word inner.args 7 = stdin
  sp : inner.rsp = StackWords.slot c (10 : Fgets.Slot)
  bx : word inner.args 3 = stdin
  pos : word inner.args 12 = Fgets.dest c + BitVec.ofNat 64 filled
  dest : word inner.args 13 = Fgets.dest c
  lock : word inner.args 14 = 0
  left : word inner.args 15 = BitVec.ofNat 64 (511 - filled)
  ctrl : savedControls inner.args = savedControls c.args
  mem : inner.mem = memStore m (StackWords.slot c (10 : Fgets.Slot)) (0x408786 : Ptr)
  ret : inner.ret = 0x408786

/-- Rebuild `ExitFrame` and loop registers after `__uflow` returns at arbitrary `filled`. -/
theorem ChildAt.restore {c inner m filled} {o : Uflow.Out}
    (child : ChildAt c inner m filled)
    (frame : Fgets.ExitFrame c m) (abi : inner.Returns o)
    (view : Memory.space o.store = Memory.space inner.mem)
    (load : ∀ i : Fgets.Slot, i.val ≤ 6 →
      memLoad o.store (StackWords.slot c i) 64 = memLoad m (StackWords.slot c i) 64) :
    Fgets.ExitFrame c o.store ∧ Fgets.Registers c o.values ∧
      word o.values 12 = Fgets.dest c + BitVec.ofNat 64 filled ∧
      word o.values 15 = BitVec.ofNat 64 (511 - filled) := by
  have viewM : Memory.space o.store = Memory.space m :=
    view.trans (child.mem ▸ (KeptBytes.store m (StackWords.slot c (10 : Fgets.Slot)) (0x408786 : Ptr)).space)
  obtain ⟨_, sp, bx, _, r12, r13, r14, r15, control⟩ := abi
  refine ⟨⟨fun i hi => readable_of_space_f viewM (frame.read i hi),
    fun i hi => (load i hi).trans (frame.saved i hi), frame.low⟩,
    ⟨bx.trans child.bx, ?_, r13.trans child.dest, r14.trans child.lock, control.trans child.ctrl⟩,
    r12.trans child.pos, r15.trans child.left⟩
  rw [sp, child.sp]; unfold StackWords.slot; dsimp; bv_omega

/-- From `block 17` with `rpos = rend`, jump directly to `block 28` (`__uflow` call). -/
theorem fgetsEmptyToB28 {c v m s filled}
    (r8 : Readable m (stdin + 8) 8) (r16 : Readable m (stdin + 16) 8)
    (drained : field m stdin 8 64 = field m stdin 16 64)
    (regs : Fgets.Registers c v)
    (pos : word v 12 = Fgets.dest c + BitVec.ofNat 64 filled)
    (left : word v 15 = BitVec.ofNat 64 (511 - filled)) :
    ∃ w, StepsLe Img.image 4
        (Fgets.block 17 Img.Fn.fgets.b17 v m s) (Fgets.block 28 Img.Fn.fgets.b28 w m s) ∧
      Fgets.Registers c w ∧
      word w 12 = Fgets.dest c + BitVec.ofNat 64 filled ∧
      word w 15 = BitVec.ofNat 64 (511 - filled) ∧
      w[22] = v[22] := by
  have step : ∃ w, (Fgets.block 17 Img.Fn.fgets.b17 v m s).blockStep Img.image =
      .next (Fgets.block 28 Img.Fn.fgets.b28 w m s) ∧
      Fgets.Registers c w ∧ word w 12 = Fgets.dest c + BitVec.ofNat 64 filled ∧
      word w 15 = BitVec.ofNat 64 (511 - filled) ∧ w[22] = v[22] := by
    rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b17_eval]
    have bx : Value.get 64 v[3] = stdin := regs.file
    rw [bx]
    erw [ite_eq_left r8, ite_eq_left r16]
    have dr : memLoad m (stdin + 8) 64 = memLoad m (stdin + 16) 64 := drained
    simp only [dr, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte, Thread.transfer_jump_local,
      Thread.enter_of_func Fgets.lookup, Img.Fn.fgets.ir, Table.reduceGet?, Option.map_some,
      Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨regs.file, regs.sp, regs.dest, regs.lock, regs.ctrl⟩, pos, left, rfl⟩
  obtain ⟨w, go, rest⟩ := step
  exact ⟨w, StepsLe.blockAt Fgets.lookup go (by decide : max 1 (Img.Fn.fgets.counts 17).length ≤ 4), rest⟩

/-- After `Fgets.copyMiss` lands at `block 12` (having copied `d` bytes with `filled + d ≤ 510`
    and `rpos + d = rend`), advance `rpos := rend`, decrement `r15` by `d`, advance `r12` by `d`,
    and reach `block 28` in `≤ 10` steps. -/
theorem fgetsMissToB28 {c v m s filled d}
    (r8 : Readable m (stdin + 8) 8) (w8 : Writable Img.code m (stdin + 8) 8)
    (r16 : Readable m (stdin + 16) 8)
    (apart16 : Apart m (stdin + 16) 8 (stdin + 8) 8)
    (drainedEnd : field m stdin 8 64 + BitVec.ofNat 64 d = field m stdin 16 64)
    (hFit : filled + d ≤ 510)
    (regs : Fgets.Registers c v)
    (pos : word v 12 = Fgets.dest c + BitVec.ofNat 64 filled)
    (left : word v 15 = BitVec.ofNat 64 (511 - filled))
    (cnt : word v 5 = BitVec.ofNat 64 d) :
    let k := memStore m (stdin + 8) (field m stdin 16 64)
    ∃ w, StepsLe Img.image 10
        (Fgets.block 12 Img.Fn.fgets.b12 v m s) (Fgets.block 28 Img.Fn.fgets.b28 w k s) ∧
      Fgets.Registers c w ∧
      word w 12 = Fgets.dest c + BitVec.ofNat 64 (filled + d) ∧
      word w 15 = BitVec.ofNat 64 (511 - (filled + d)) ∧
      w[22] = v[22] ∧
      KeptBytes m k [(stdin + 8, 8)] ∧
      field k stdin 8 64 = field m stdin 16 64 ∧
      field k stdin 16 64 = field m stdin 16 64 := by
  dsimp only
  let k := memStore m (stdin + 8) (field m stdin 16 64)
  have fr : KeptBytes m k [(stdin + 8, 8)] := KeptBytes.store ..
  have eq8 : field k stdin 8 64 = field m stdin 16 64 :=
    memLoad_memStore_kernel Img.code m (stdin + 8) (by decide) (by decide) _ w8
  have eq16 : field k stdin 16 64 = field m stdin 16 64 :=
    fr.load r16.1 (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact apart16)
  have r16k : Readable k (stdin + 16) 8 := fr.readable r16
  have hSubNe : (BitVec.ofNat 64 (511 - filled)).setWidth 32 - (BitVec.ofNat 64 d).setWidth 32 ≠ 0 :=
    bv_sub32_ne_zero (511 - filled) d (by omega) (by omega)
  have hSubVal : ((BitVec.ofNat 64 (511 - filled)).setWidth 32 - (BitVec.ofNat 64 d).setWidth 32).setWidth 64 =
      BitVec.ofNat 64 (511 - (filled + d)) := by
    rw [bv_sub32_zero_ext (511 - filled) d (by omega) (by omega)]
    congr 1; omega
  have s1 : ∃ u, (Fgets.block 12 Img.Fn.fgets.b12 v m s).blockStep Img.image =
      .next (Fgets.block 13 Img.Fn.fgets.b13 u k s) ∧
      Fgets.Registers c u ∧ word u 0 = field m stdin 16 64 ∧
      word u 2 = Fgets.dest c + BitVec.ofNat 64 (filled + d) ∧
      word u 15 = BitVec.ofNat 64 (511 - (filled + d)) ∧ u[22] = v[22] := by
    rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b12_eval]
    have bx : Value.get 64 v[3] = stdin := regs.file
    have bp : Value.get 64 v[5] = BitVec.ofNat 64 d := cnt
    have r12v : Value.get 64 v[12] = Fgets.dest c + BitVec.ofNat 64 filled := pos
    have r15v : Value.get 64 v[15] = BitVec.ofNat 64 (511 - filled) := left
    have hWr : Writable Img.image.code m (stdin + 8) 8 := w8
    dsimp only
    rw [bx, ite_eq_left r8, ite_eq_left hWr, bp]
    have hSum : memLoad m (stdin + 8) 64 + BitVec.ofNat 64 d = field m stdin 16 64 := drainedEnd
    have hSubNe' : (BitVec.ofNat 64 (511 - filled)).setWidth 32 ≠ (BitVec.ofNat 64 d).setWidth 32 := by
      intro h; exact hSubNe (by rw [h, BitVec.sub_self]; rfl)
    rw [hSum, r15v]
    simp only [Refine.subSpec_ZF, beq_eq_false_iff_ne.mpr hSubNe', Bool.false_eq_true, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func Fgets.lookup, Img.Fn.fgets.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    refine ⟨_, rfl, ⟨regs.file, regs.sp, regs.dest, regs.lock, regs.ctrl⟩, rfl, ?_, ?_, rfl⟩
    · change Value.get 64 v[12] + BitVec.ofNat 64 d = _
      rw [r12v, bv_add_add_f]
    · exact hSubVal
  obtain ⟨u, step1, uf, uax, udx, u15, udf⟩ := s1
  have s2 : ∃ x, (Fgets.block 13 Img.Fn.fgets.b13 u k s).blockStep Img.image =
      .next (Fgets.block 27 Img.Fn.fgets.b27 x k s) ∧
      Fgets.Registers c x ∧ word x 2 = Fgets.dest c + BitVec.ofNat 64 (filled + d) ∧
      word x 15 = BitVec.ofNat 64 (511 - (filled + d)) ∧ x[22] = v[22] := by
    rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b13_eval]
    have bx : Value.get 64 u[3] = stdin := uf.file
    have ax : Value.get 64 u[0] = field m stdin 16 64 := uax
    rw [bx, ite_eq_left r16k, ax]
    have h16k : memLoad k (stdin + 16) 64 = field m stdin 16 64 := eq16
    simp only [h16k, cmpSpec_ZF, beq_self_eq_true, ↓reduceIte, Thread.transfer_jump_local,
      Thread.enter_of_func Fgets.lookup, Img.Fn.fgets.ir, Table.reduceGet?, Option.map_some,
      Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨uf.file, uf.sp, uf.dest, uf.lock, uf.ctrl⟩, udx, u15, udf⟩
  obtain ⟨x, step2, xf, xdx, x15, xdf⟩ := s2
  have s3 : ∃ w, (Fgets.block 27 Img.Fn.fgets.b27 x k s).blockStep Img.image =
      .next (Fgets.block 28 Img.Fn.fgets.b28 w k s) ∧
      Fgets.Registers c w ∧ word w 12 = Fgets.dest c + BitVec.ofNat 64 (filled + d) ∧
      word w 15 = BitVec.ofNat 64 (511 - (filled + d)) ∧ w[22] = v[22] := by
    rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b27_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func Fgets.lookup, Img.Fn.fgets.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨xf.file, xf.sp, xf.dest, xf.lock, xf.ctrl⟩, xdx, x15, xdf⟩
  obtain ⟨w, step3, wf, w12, w15, wdf⟩ := s3
  have path := ((StepsLe.blockAt Fgets.lookup step1 (by decide : max 1 (Img.Fn.fgets.counts 12).length ≤ 6)).trans
    (StepsLe.blockAt Fgets.lookup step2 (by decide : max 1 (Img.Fn.fgets.counts 13).length ≤ 2))).trans
    (StepsLe.blockAt Fgets.lookup step3 (by decide : max 1 (Img.Fn.fgets.counts 27).length ≤ 2))
  exact ⟨w, path, wf, w12, w15, wdf, fr, eq8, eq16⟩

/-- From `block 28`, push the return PC `0x408786` to `slot c 10` and enter `__uflow`. -/
theorem fgetsCallUflow {c v m s filled}
    (w10 : Writable Img.code m (StackWords.slot c (10 : Fgets.Slot)) 8)
    (regs : Fgets.Registers c v)
    (pos : word v 12 = Fgets.dest c + BitVec.ofNat 64 filled)
    (left : word v 15 = BitVec.ofNat 64 (511 - filled)) :
    ∃ inner u, ChildAt c inner m filled ∧
      Thread.enterFn Img.image "__uflow" inner.args inner.mem (Fgets.frames s) = some u ∧
      StepsLe Img.image 2 (Fgets.block 28 Img.Fn.fgets.b28 v m s) u ∧
      inner.args[22] = v[22] := by
  let k := memStore m (StackWords.slot c (10 : Fgets.Slot)) (0x408786 : Ptr)
  have hRet : memLoad k (StackWords.slot c (10 : Fgets.Slot)) 64 = 0x408786 :=
    memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ w10
  have step : ∃ args, (Fgets.block 28 Img.Fn.fgets.b28 v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "__uflow" args k (Fgets.frames s)) ∧
      ChildAt c ⟨args, k⟩ m filled ∧ args[22] = v[22] := by
    rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b28_eval]
    dsimp only
    have addr : Value.get 64 v[4] - 8 = StackWords.slot c (10 : Fgets.Slot) := by
      change word v 4 - 8 = _; rw [regs.sp]; unfold StackWords.slot; dsimp; bv_omega
    have hWr : Writable Img.image.code m (StackWords.slot c (10 : Fgets.Slot)) 8 := w10
    rw [addr, ite_eq_left hWr, Thread.transfer_call_fn]
    refine ⟨_, rfl, ⟨regs.file, rfl, regs.file, pos, regs.dest, regs.lock, left, regs.ctrl, rfl, ?_⟩, rfl⟩
    change memLoad k (StackWords.slot c (10 : Fgets.Slot)) 64 = 0x408786
    exact hRet
  obtain ⟨args, go, child, df⟩ := step
  obtain ⟨u, ent⟩ : ∃ u, Thread.enterFn Img.image "__uflow" args k (Fgets.frames s) = some u := by
    rw [Thread.enterFn_of_func Uflow.lookup___uflow]; exact ⟨_, rfl⟩
  rw [ent] at go
  exact ⟨⟨args, k⟩, u, child, ent,
    StepsLe.blockAt Fgets.lookup go (by decide : max 1 (Img.Fn.fgets.counts 28).length ≤ 2), df⟩

/-- Generalization of `Fgets.head` to any offset `filled ≤ 510`. -/
theorem fgetsHeadAt {c v m s filled} {byte : UInt8}
    (regs : Fgets.Registers c v)
    (pos : word v 12 = Fgets.dest c + BitVec.ofNat 64 filled)
    (left : word v 15 = BitVec.ofNat 64 (511 - filled))
    (hFit : filled ≤ 510)
    (hNonLf : byte ≠ 10 → filled ≤ 509)
    (value : word v 0 = byte.toBitVec.setWidth 64)
    (write : Writable Img.code m (Fgets.dest c + BitVec.ofNat 64 filled) 1) :
    let newStore := memStore m (Fgets.dest c + BitVec.ofNat 64 filled) byte.toBitVec
    ∃ w, StepsLe Img.image (if byte = 10 then 9 else 11)
        (Fgets.block 29 Img.Fn.fgets.b29 v m s)
        (if byte = 10 then Fgets.block 22 Img.Fn.fgets.b22 w newStore s
         else Fgets.block 17 Img.Fn.fgets.b17 w newStore s) ∧
      Fgets.Registers c w ∧
      word w 12 = Fgets.dest c + BitVec.ofNat 64 (filled + 1) ∧
      word w 15 = BitVec.ofNat 64 (511 - (filled + 1)) ∧
      w[22] = v[22] := by
  dsimp only
  let k := memStore m (Fgets.dest c + BitVec.ofNat 64 filled) byte.toBitVec
  have hSubVal : ((BitVec.ofNat 64 (511 - filled)).setWidth 32 - 1).setWidth 64 =
      BitVec.ofNat 64 (511 - (filled + 1)) := by
    have h := bv_sub32_zero_ext (511 - filled) 1 (by omega) (by omega)
    simpa [show 511 - filled - 1 = 511 - (filled + 1) by omega] using h
  have s1 : ∃ x, (Fgets.block 29 Img.Fn.fgets.b29 v m s).blockStep Img.image =
      .next (Fgets.block 30 Img.Fn.fgets.b30 x m s) ∧
      Fgets.Registers c x ∧ word x 0 = word v 0 ∧
      word x 12 = Fgets.dest c + BitVec.ofNat 64 filled ∧
      word x 15 = BitVec.ofNat 64 (511 - filled) ∧ x[22] = v[22] := by
    rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b29_eval]
    have bit : ((Value.get 64 v[0]).setWidth 32).msb = false := by
      change ((word v 0).setWidth 32).msb = false
      rw [value]; simp [BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.and_self, testFlags, Option.getD_some, bit, Bool.false_eq_true, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func Fgets.lookup, Img.Fn.fgets.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨regs.file, regs.sp, regs.dest, regs.lock, regs.ctrl⟩, rfl, pos, left, rfl⟩
  obtain ⟨x, step1, xf, xax, x12, x15, xdf⟩ := s1
  have s2 : ∃ y, (Fgets.block 30 Img.Fn.fgets.b30 x m s).blockStep Img.image =
      .next (Fgets.block 15 Img.Fn.fgets.b15 y m s) ∧
      Fgets.Registers c y ∧ word y 0 = word v 0 ∧
      word y 2 = Fgets.dest c + BitVec.ofNat 64 filled ∧
      word y 15 = BitVec.ofNat 64 (511 - filled) ∧ y[22] = v[22] := by
    rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b30_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func Fgets.lookup, Img.Fn.fgets.ir,
      Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_, rfl, ⟨xf.file, xf.sp, xf.dest, xf.lock, xf.ctrl⟩, xax, x12, x15, xdf⟩
  obtain ⟨y, step2, yf, yax, y2, y15, ydf⟩ := s2
  have s3 : ∃ z, (Fgets.block 15 Img.Fn.fgets.b15 y m s).blockStep Img.image =
      .next (if byte = 10 then Fgets.block 22 Img.Fn.fgets.b22 z k s
             else Fgets.block 16 Img.Fn.fgets.b16 z k s) ∧
      Fgets.Registers c z ∧ word z 12 = Fgets.dest c + BitVec.ofNat 64 (filled + 1) ∧
      word z 15 = BitVec.ofNat 64 (511 - (filled + 1)) ∧ z[22] = v[22] := by
    rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b15_eval]
    have bits : (Value.get 64 y[0]).setWidth 8 = byte.toBitVec := by
      change (word y 0).setWidth 8 = _; rw [yax, value]; simp
    have yp : Value.get 64 y[2] = Fgets.dest c + BitVec.ofNat 64 filled := y2
    have yn : Value.get 64 y[15] = BitVec.ofNat 64 (511 - filled) := y15
    have hWr : Writable Img.image.code m (Fgets.dest c + BitVec.ofNat 64 filled) 1 := write
    dsimp only
    rw [yp, ite_eq_left hWr, bits, yn]
    have iff : (byte.toBitVec == (10 : BitVec 8)) = decide (byte = 10) := rfl
    simp only [cmpSpec_ZF, iff, decide_eq_true_eq]
    by_cases lf : byte = 10
    · simp only [ite_eq_left lf, Thread.transfer_jump_local, Thread.enter_of_func Fgets.lookup,
        Img.Fn.fgets.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      exact ⟨_, rfl, ⟨yf.file, yf.sp, yf.dest, yf.lock, yf.ctrl⟩,
        by change (Fgets.dest c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 1 = _; rw [bv_add_add_f],
        hSubVal, ydf⟩
    · simp only [ite_eq_right lf, Thread.transfer_jump_local, Thread.enter_of_func Fgets.lookup,
        Img.Fn.fgets.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      exact ⟨_, rfl, ⟨yf.file, yf.sp, yf.dest, yf.lock, yf.ctrl⟩,
        by change (Fgets.dest c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 1 = _; rw [bv_add_add_f],
        hSubVal, ydf⟩
  obtain ⟨z, step3, zf, z12, z15, zdf⟩ := s3
  have route := ((StepsLe.blockAt Fgets.lookup step1 (by decide : max 1 (Img.Fn.fgets.counts 29).length ≤ 2)).trans
    (StepsLe.blockAt Fgets.lookup step2 (by decide : max 1 (Img.Fn.fgets.counts 30).length ≤ 2))).trans
    (StepsLe.blockAt Fgets.lookup step3 (by decide : max 1 (Img.Fn.fgets.counts 15).length ≤ 5))
  by_cases lf : byte = 10
  · simp only [ite_eq_left lf] at route ⊢
    exact ⟨z, route, zf, z12, z15, zdf⟩
  · simp only [ite_eq_right lf] at route ⊢
    have hSmall : filled ≤ 509 := hNonLf lf
    have hNZ : (BitVec.ofNat 64 (511 - (filled + 1))).setWidth 32 ≠ 0 := by
      intro hz
      have hnat := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hnat
      have h0 : (0 : BitVec 32).toNat = 0 := rfl
      rw [h0] at hnat
      have h1 : (511 - (filled + 1)) % 2^64 = 511 - (filled + 1) := Nat.mod_eq_of_lt (by omega)
      have h2 : (511 - (filled + 1)) % 2^32 = 511 - (filled + 1) := Nat.mod_eq_of_lt (by omega)
      omega
    have s4 : ∃ u, (Fgets.block 16 Img.Fn.fgets.b16 z k s).blockStep Img.image =
        .next (Fgets.block 17 Img.Fn.fgets.b17 u k s) ∧
        Fgets.Registers c u ∧ word u 12 = Fgets.dest c + BitVec.ofNat 64 (filled + 1) ∧
        word u 15 = BitVec.ofNat 64 (511 - (filled + 1)) ∧ u[22] = v[22] := by
      rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b16_eval]
      have z15' : Value.get 64 z[15] = BitVec.ofNat 64 (511 - (filled + 1)) := z15
      rw [z15']
      simp only [BitVec.and_self, testFlags, Option.getD_some, beq_eq_false_iff_ne.mpr hNZ,
        Bool.false_eq_true, ↓reduceIte, Thread.transfer_jump_local,
        Thread.enter_of_func Fgets.lookup, Img.Fn.fgets.ir, Table.reduceGet?, Option.map_some,
        Thread.Outcome.ofOption_some]
      exact ⟨_, rfl, ⟨zf.file, zf.sp, zf.dest, zf.lock, zf.ctrl⟩, z12, z15, zdf⟩
    obtain ⟨u, step4, rest⟩ := s4
    exact ⟨u, route.trans (StepsLe.blockAt Fgets.lookup step4 (by decide : max 1 (Img.Fn.fgets.counts 16).length ≤ 2)), rest⟩

/-- Return `NULL` from `block 29` when `__uflow` returned `-1` (`0xffffffff`):
    - If `filled = 0`, `b31` jumps directly to `b25 → b26` (`Fgets.markerReturn`).
    - If `0 < filled ≤ 510` and `F_EOF` is clear (`field m stdin 0 32 &&& 16 = 0`),
      `b31 → b32 → b25 → b26` returns `0` (`NULL`) with `o.store = m`. -/
theorem fgetsNullAt {c v m filled}
    (frame : Fgets.ExitFrame c m) (saved : Fgets.Registers c v)
    (pos : word v 12 = Fgets.dest c + BitVec.ofNat 64 filled)
    (hFit : filled ≤ 510)
    (rc : word v 0 = 0xffffffff)
    (r0 : Readable m stdin 1)
    (hNoEof : 0 < filled → field m stdin 0 32 &&& (16 : BitVec 32) = 0) :
    ∃ o, ExecWithin Img.image 18 (Fgets.block 29 Img.Fn.fgets.b29 v m) o ∧
      c.Returns o ∧ word o.values 0 = 0 ∧ o.store = m := by
  by_cases h0 : filled = 0
  · subst h0
    have pos0 : word v 12 = Fgets.dest c := by simpa using pos
    obtain ⟨o, path, abi, val, st⟩ := Fgets.markerReturn frame saved pos0 rc
    exact ⟨o, path.mono (by decide), abi, val, st⟩
  · have hpos : 0 < filled := Nat.pos_of_ne_zero h0
    have hNe : Fgets.dest c ≠ Fgets.dest c + BitVec.ofNat 64 filled :=
      (bv_add_ne_self (Fgets.dest c) filled hpos (by omega)).symm
    have hByte0 : memLoad m stdin 8 &&& (16 : BitVec 8) = 0 := by
      have h32 : memLoad m stdin 32 &&& (16 : BitVec 32) = 0 := by
        simpa [field] using hNoEof hpos
      exact test_byte_16_eq_zero h32
    have s1 : ∃ w, (Fgets.block 29 Img.Fn.fgets.b29 v m).blockStep Img.image =
        .next (Fgets.block 31 Img.Fn.fgets.b31 w m) ∧
        Fgets.Registers c w ∧ word w 12 = Fgets.dest c + BitVec.ofNat 64 filled := by
      rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b29_eval]
      have ax : Value.get 64 v[0] = 0xffffffff := rc
      rw [ax]
      change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
      simp only [Thread.transfer_jump_local, Thread.enter_of_func Fgets.lookup, Img.Fn.fgets.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      exact ⟨_, rfl, ⟨saved.file, saved.sp, saved.dest, saved.lock, saved.ctrl⟩, pos⟩
    obtain ⟨w, step1, wf, wp⟩ := s1
    have s2 : ∃ u, (Fgets.block 31 Img.Fn.fgets.b31 w m).blockStep Img.image =
        .next (Fgets.block 32 Img.Fn.fgets.b32 u m) ∧
        Fgets.Registers c u ∧ word u 0 = 0 := by
      rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b31_eval]
      have r13w : Value.get 64 w[13] = Fgets.dest c := wf.dest
      have r12w : Value.get 64 w[12] = Fgets.dest c + BitVec.ofNat 64 filled := wp
      rw [r13w, r12w]
      simp only [cmpSpec_ZF, beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte,
        Thread.transfer_jump_local, Thread.enter_of_func Fgets.lookup, Img.Fn.fgets.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      exact ⟨_, rfl, ⟨wf.file, wf.sp, wf.dest, wf.lock, wf.ctrl⟩, rfl⟩
    obtain ⟨u, step2, uf, uax⟩ := s2
    have s3 : ∃ x, (Fgets.block 32 Img.Fn.fgets.b32 u m).blockStep Img.image =
        .next (Fgets.block 25 Img.Fn.fgets.b25 x m) ∧
        word x 4 = c.rsp - 72 ∧ word x 14 = 0 ∧ savedControls x = savedControls c.args ∧
        word x 0 = 0 := by
      rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b32_eval]
      have bx : Value.get 64 u[3] = stdin := uf.file
      rw [bx, ite_eq_left r0]
      simp only [testFlags, Option.getD_some, hByte0, beq_self_eq_true, ↓reduceIte,
        Thread.transfer_jump_local, Thread.enter_of_func Fgets.lookup, Img.Fn.fgets.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      exact ⟨_, rfl, uf.sp, uf.lock, uf.ctrl, uax⟩
    obtain ⟨x, step3, xsp, xlk, xct, xax⟩ := s3
    have s4 : ∃ y, (Fgets.block 25 Img.Fn.fgets.b25 x m).blockStep Img.image =
        .next (Fgets.block 26 Img.Fn.fgets.b26 y m) ∧
        word y 4 = c.rsp - 72 ∧ savedControls y = savedControls c.args ∧ word y 0 = 0 := by
      rw [Thread.blockStep_enter Fgets.lookup, Img.Fn.fgets.b25_eval]
      have lk : Value.get 64 x[14] = 0 := xlk
      rw [lk]
      change ∃ y, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
      simp only [Thread.transfer_jump_local, Thread.enter_of_func Fgets.lookup, Img.Fn.fgets.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      exact ⟨_, rfl, xsp, xct, xax⟩
    obtain ⟨y, step4, ysp, yct, yax⟩ := s4
    obtain ⟨o, path, abi, val, st⟩ := Fgets.epilogue frame ysp yct
    exact ⟨o, (ExecWithin.step Fgets.lookup (N := 2) (by decide) (by decide) step1
      (ExecWithin.step Fgets.lookup (N := 3) (by decide) (by decide) step2
      (ExecWithin.step Fgets.lookup (N := 2) (by decide) (by decide) step3
      (ExecWithin.step Fgets.lookup (N := 2) (by decide) (by decide) step4 path)))).mono (by decide),
      abi, val.trans yax, st⟩

/-- Live `__uflow` entry (when `F_EOF = 0`): runs `__toread` and dispatches
    directly into `__stdio_read` in `≤ 37` steps. -/
theorem uflowLiveSegment {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {c : Call} {tid acc b} (stack : List (Frame KernelData)) (ret : c.Returnable)
    (room : Uflow.Room c stdin) (ptr : word c.args 7 = stdin) (file : FileRep c.mem stdin .stdin)
    (live : memLoad c.mem stdin 32 &&& (16 : BitVec 32) = 0)
    (read : ∀ w m, Uflow.AfterToread c w m → word w 0 = 0 → ∀ inner u, Uflow.Reader c m inner →
      inner.args[22] = c.args[22] →
      Thread.enterFn Img.image "__stdio_read" inner.args inner.mem (Uflow.frames stack) = some u →
      CallsSegment L tid obs Q b acc u) :
    ∃ t, Thread.enterFn Img.image "__uflow" c.args c.mem stack = some t ∧
      CallsSegment L tid obs Q (37 + b) acc t := by
  have rep : FileRep c.mem (word c.args 7) .stdin := ptr ▸ file
  have flag : memLoad c.mem (word c.args 7) 32 &&& ~~~(48 : BitVec 32) = 9 := by
    simpa [field, FileKind.baseFlags] using rep.flags
  obtain ⟨t, w, m, entry, ⟨j1, hj1, path1⟩, after⟩ := Uflow.toTest c ret (ptr ▸ room)
    (rep.noPendingWrite (by decide) (by decide)) (Toread.permitsRead _ flag) stack
  have zero : word w 0 = 0 := by
    rw [after.result, ptr, Toread.eofBit, ite_eq_left live]
  obtain ⟨inner, u, child, entered, ⟨j2, hj2, path2⟩⟩ := Uflow.dispatch after (ptr ▸ room) zero
    (after.target room ptr file) stack
  have df1 : w[22] = c.args[22] := by
    obtain ⟨F, body, hF, hB, rfl⟩ := Thread.enterFn_eq_some entry
    exact ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen hF hB ⟨j1, hj1, path1⟩
  have df2 : inner.args[22] = w[22] := by
    obtain ⟨F, body, hF, hB, rfl⟩ := Thread.enterFn_eq_some entered
    exact ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen Uflow.lookup___uflow rfl ⟨j2, hj2, path2⟩
  refine ⟨t, entry, ?_⟩
  have s2 : CallsSegment L tid obs Q (6 + b) acc (Uflow.block 1 Img.Fn.__uflow.b1 w m stack) :=
    (CallsInvariant.steps (fun h => h "__uflow" _ 1 _ Uflow.lookup___uflow rfl) path2
      (read w m after zero inner u child (df2.trans df1) entered)).mono (by omega)
  exact (CallsInvariant.steps (fun loc => loc.enterFn entry) path1 s2).mono (by omega)

/-- Sticky-EOF `__uflow` entry (when `F_EOF ≠ 0`): runs `__toread` and returns
    `0xffffffff` directly on the caller's stack in `≤ 39` steps. -/
theorem uflowStickySegment {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {c : Call} {tid acc b} (stack : List (Frame KernelData)) (ret : c.Returnable)
    (room : Uflow.Room c stdin) (ptr : word c.args 7 = stdin) (file : FileRep c.mem stdin .stdin)
    (sticky : memLoad c.mem stdin 32 &&& (16 : BitVec 32) ≠ 0)
    (eof : ∀ w m, Uflow.AfterToread c w m → ∀ o, c.Returns o → word o.values 0 = 0xffffffff →
      o.values[22] = c.args[22] → o.store = m →
      ∃ z, Thread.ret Img.image stack o = .next z ∧ CallsSegment L tid obs Q b acc z) :
    ∃ t, Thread.enterFn Img.image "__uflow" c.args c.mem stack = some t ∧
      CallsSegment L tid obs Q (39 + b) acc t := by
  have rep : FileRep c.mem (word c.args 7) .stdin := ptr ▸ file
  have flag : memLoad c.mem (word c.args 7) 32 &&& ~~~(48 : BitVec 32) = 9 := by
    simpa [field, FileKind.baseFlags] using rep.flags
  obtain ⟨t, w, m, entry, ⟨j1, hj1, path1⟩, after⟩ := Uflow.toTest c ret (ptr ▸ room)
    (rep.noPendingWrite (by decide) (by decide)) (Toread.permitsRead _ flag) stack
  have rc : word w 0 = 0xffffffff := by
    rw [after.result, ptr, Toread.eofBit, ite_eq_right sticky]
  obtain ⟨o, run, abi, value, store⟩ := Uflow.stickyReturn w m after.saved rc
    (after.frame.readable (room.read 8 (by decide))) (after.frame.readable ret.1)
    after.savedRbx after.returnWord ret.2
  have df1 : w[22] = c.args[22] := by
    obtain ⟨F, body, hF, hB, rfl⟩ := Thread.enterFn_eq_some entry
    exact ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen hF hB ⟨j1, hj1, path1⟩
  have df2 : o.values[22] = w[22] :=
    Musl.Stdio.Direction.within (f := "__uflow") (b := 1) (by decide)
      (by rw [Thread.enter_of_func Uflow.lookup___uflow]; rfl) run
  obtain ⟨z, pop, rest⟩ := eof w m after o abi value (df2.trans df1) store
  obtain ⟨k, u, bound, steps, last⟩ := run.under rfl stack
  refine ⟨t, entry, ?_⟩
  have s2 : CallsSegment L tid obs Q (8 + b) acc (Uflow.block 1 Img.Fn.__uflow.b1 w m stack) :=
    (CallsInvariant.steps (fun h => h "__uflow" _ 1 _ Uflow.lookup___uflow rfl)
      (steps.trans (.succ (last.trans pop) (.zero _))) rest).mono (by omega)
  exact (CallsInvariant.steps (fun loc => loc.enterFn entry) path1 s2).mono (by omega)

/-! ###Geometry, room builders, and state transports for `fgets` -/

/-- Fixed stack geometry for a chat `fgets` call (`c.rsp = base - 3360`,
    `dest c = base - dstOff` with `dstOff ∈ [2696, 3208]`, `fs = 0x418078`). -/
structure FgetsGeom (entry : KernelState) (c : Call) (dstOff : Nat) : Prop where
  hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360
  hDst : Fgets.dest c = (mainBase entry + 968) - BitVec.ofNat 64 dstOff
  hDstLo : 2696 ≤ dstOff
  hDstHi : dstOff ≤ 3208
  hFs : word c.args 53 = 0x418078

theorem FgetsGeom.sp48_eq {entry c dstOff} (g : FgetsGeom entry c dstOff) :
    c.rsp - 48 = (mainBase entry + 968) - BitVec.ofNat 64 3408 := by
  change c.rsp - BitVec.ofNat 64 48 = _; rw [g.hRsp, bv_sub_sub_f]

theorem FgetsGeom.slot_eq {entry c dstOff} (g : FgetsGeom entry c dstOff) {n : Nat} (i : Fin (n + 1)) :
    StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
  unfold StackWords.slot; rw [g.hRsp, bv_sub_sub_f]

theorem FgetsGeom.dest_ne_zero {l entry c dstOff m} (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry m) : Fgets.dest c ≠ 0 := by
  have hSb := p.layout.stackBase
  have hDstHi := g.hDstHi
  have hNat : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
    rw [g.hDst]; exact p.window.at_ (by omega)
  intro hz; rw [hz] at hNat; change 0 = _ at hNat; omega

theorem FgetsGeom.dest_region {l entry c dstOff m} (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry m) : Musl.Fmt.Region m (Fgets.dest c) 512 := by
  rw [g.hDst]; exact p.regionAt (off := dstOff) (len := 512) (by have := g.hDstHi; omega) (by have := g.hDstLo; omega)

theorem FgetsGeom.dest_bounds {l entry c dstOff m} (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry m) :
    0x419000 ≤ (Fgets.dest c).toNat ∧
      (Fgets.dest c).toNat + 512 ≤ (mainBase entry + 968).toNat - 2184 ∧
      (Fgets.dest c).toNat + 512 ≤ Memory.userLimit := by
  have hSb := p.layout.stackBase; have hHi := p.window.high
  have hNat : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
    rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
  have := g.hDstLo; have := g.hDstHi
  omega

theorem FgetsGeom.sp48_bounds {l entry c dstOff m} (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry m) :
    (c.rsp - 48).toNat = (mainBase entry + 968).toNat - 3408 ∧
      0x419000 ≤ (c.rsp - 48).toNat ∧ (c.rsp - 48).toNat ≤ Memory.userLimit := by
  have hSb := p.layout.stackBase; have hHi := p.window.high
  have hNat : (c.rsp - 48).toNat = (mainBase entry + 968).toNat - 3408 := by
    rw [g.sp48_eq]; exact p.window.at_ (by decide : 3408 ≤ 32712)
  omega

theorem FgetsGeom.destSub_localWrite {l entry c dstOff m} (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry m) {off len : Nat} (hFit : off + len ≤ 512) :
    ChatLocalWrite entry (Fgets.dest c + BitVec.ofNat 64 off, len) := by
  have hSb := p.layout.stackBase; have hLow := p.window.low
  have hDstNat : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
    rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
  have hTokNat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 := by
    have eq : Alloc.sp (chatCaller entry) + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3344 := by
      rw [chatCaller_sp_eq]; exact bv_sub_add_f _ 3352 8 (by decide)
    rw [eq]; exact p.window.at_ (by decide : 3344 ≤ 32712)
  have hOffEq : Fgets.dest c + BitVec.ofNat 64 off = (mainBase entry + 968) - BitVec.ofNat 64 (dstOff - off) := by
    rw [g.hDst]; exact bv_sub_add_f _ dstOff off (by have := g.hDstLo; omega)
  have hOffNat : (Fgets.dest c + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - (dstOff - off) := by
    rw [hOffEq]; exact p.window.at_ (by have := g.hDstHi; omega)
  have := g.hDstLo; have := g.hDstHi
  exact ChatLocalWrite.inStack p.window (k := dstOff - off) (by omega) (by dsimp only; omega) hOffEq
    (.inr (by change (Alloc.sp (chatCaller entry) + 8).toNat + 8 ≤ (Fgets.dest c + BitVec.ofNat 64 off).toNat; omega))

set_option maxHeartbeats 1200000 in
/-- Build `Fgets.LineRoom c m` directly from `ChatPersistent` and `FileRep m stdin .stdin`. -/
theorem fgetsLineRoom {l entry c dstOff m} (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry m) (rep : FileRep m stdin .stdin) :
    Fgets.LineRoom c m := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have hDstB := g.dest_bounds p
  have hDstNat : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
    rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
  have hSlotNat (i : Fin 12) : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
    rw [g.slot_eq i]; exact p.window.at_ (by have := i.isLt; omega)
  have hFirstRd : Readable m Fgets.first 510 :=
    rep.bufRead.sub (by unfold Fgets.first FileKind.buffer; decide)
      (by unfold Fgets.first FileKind.buffer FileKind.capacity; decide)
  have hFirstWr : Writable Img.code m Fgets.first 510 :=
    rep.bufWrite.sub (by unfold Fgets.first FileKind.buffer; decide)
      (by unfold Fgets.first FileKind.buffer FileKind.capacity; decide)
  refine ⟨g.dest_ne_zero p, p.window.injective, ?_, ?_, ?_⟩
  · intro a
    cases a with
    | dst => exact (g.dest_region p).read
    | source => exact hFirstRd
    | file => exact rep.readable
    | saved i =>
      dsimp only [Fgets.Area.base, Fgets.Area.size]
      rw [g.slot_eq i]; exact p.window.readAt (by have := i.isLt; omega) (by omega)
  · intro a
    cases a with
    | dst => exact (g.dest_region p).write
    | source => exact hFirstWr
    | file => exact rep.writable
    | saved i =>
      dsimp only [Fgets.Area.base, Fgets.Area.size]
      rw [g.slot_eq i]; exact p.window.writeAt (by have := i.isLt; omega) (by omega)
  · intro a b hab
    have hSrcHi : Fgets.first.toNat + 510 ≤ 0x419000 := by unfold Fgets.first FileKind.buffer; decide
    have hFileHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    have hFileSrc : stdin.toNat + Musl.Stdio.fileBytes ≤ Fgets.first.toNat := by unfold Fgets.first FileKind.buffer; decide
    have hDstLo := g.hDstLo; have hDstHi := g.hDstHi
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact .inr (Nat.le_trans hSrcHi hDstB.1)
    · exact .inr (Nat.le_trans hFileHi hDstB.1)
    · rename_i j; have hj := j.isLt; have sj := hSlotNat j
      exact .inr (by dsimp only [Fgets.Area.base, Fgets.Area.size]; omega)
    · exact .inl (Nat.le_trans hSrcHi hDstB.1)
    · exact (hab rfl).elim
    · exact .inr (by dsimp only [Fgets.Area.base, Fgets.Area.size]; exact hFileSrc)
    · rename_i j; have hj := j.isLt; have sj := hSlotNat j
      exact .inl (Nat.le_trans hSrcHi (by dsimp only [Fgets.Area.base, Fgets.Area.size]; omega))
    · exact .inl (Nat.le_trans hFileHi hDstB.1)
    · exact .inl (by dsimp only [Fgets.Area.base, Fgets.Area.size]; exact hFileSrc)
    · exact (hab rfl).elim
    · rename_i j; have hj := j.isLt; have sj := hSlotNat j
      exact .inl (Nat.le_trans hFileHi (by dsimp only [Fgets.Area.base, Fgets.Area.size]; omega))
    · rename_i i; have hi := i.isLt; have si := hSlotNat i
      exact .inl (by dsimp only [Fgets.Area.base, Fgets.Area.size]; omega)
    · rename_i i; have hi := i.isLt; have si := hSlotNat i
      exact .inr (Nat.le_trans hSrcHi (by dsimp only [Fgets.Area.base, Fgets.Area.size]; omega))
    · rename_i i; have hi := i.isLt; have si := hSlotNat i
      exact .inr (Nat.le_trans hFileHi (by dsimp only [Fgets.Area.base, Fgets.Area.size]; omega))
    · rename_i i j
      have hne : i.val ≠ j.val := fun he => hab (by cases Fin.ext he; rfl)
      have hi := i.isLt; have hj := j.isLt; have si := hSlotNat i; have sj := hSlotNat j
      by_cases hlt : i.val < j.val
      · exact .inr (by dsimp only [Fgets.Area.base, Fgets.Area.size]; omega)
      · exact .inl (by dsimp only [Fgets.Area.base, Fgets.Area.size]; omega)

set_option maxHeartbeats 400000 in
/-- Build `Fgets.ScanRoom` at the current buffered stdin window. -/
theorem fgetsScanRoom {l entry c dstOff m xs} (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry m) (rep : FileRep m stdin .stdin)
    (view : BufferedBytes m xs) :
    Fgets.ScanRoom c m xs.length (field m stdin 8 64) := by
  have hSb := p.layout.stackBase; have hHi := p.window.high
  have hScrEq : Fgets.scratch c = (mainBase entry + 968) - BitVec.ofNat 64 3440 := by
    unfold Fgets.scratch; rw [g.hRsp]; change _ - BitVec.ofNat 64 80 = _; rw [bv_sub_sub_f]
  have hScr8Eq : Fgets.scratch c - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := by
    rw [hScrEq]; change _ - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_f]
  have hScrNat : (Fgets.scratch c).toNat = (mainBase entry + 968).toNat - 3440 := by
    rw [hScrEq]; exact p.window.at_ (by decide : 3440 ≤ 32712)
  have hScr8Nat : (Fgets.scratch c - 8).toNat = (mainBase entry + 968).toNat - 3448 := by
    rw [hScr8Eq]; exact p.window.at_ (by decide : 3448 ≤ 32712)
  have hScrB : 0x419000 ≤ (Fgets.scratch c).toNat ∧ (Fgets.scratch c).toNat + 8 ≤ Memory.userLimit := by omega
  have hScr8B : 0x419000 ≤ (Fgets.scratch c - 8).toNat ∧ (Fgets.scratch c - 8).toNat + 8 ≤ Memory.userLimit := by omega
  refine ⟨rep.readable.sub (by decide) (by decide), rep.readable.sub (by decide) (by decide),
    by rw [hScrEq]; exact p.window.readAt (by decide) (by decide),
    by rw [hScrEq]; exact p.window.writeAt (by decide) (by decide),
    by rw [hScr8Eq]; exact p.window.readAt (by decide) (by decide),
    by rw [hScr8Eq]; exact p.window.writeAt (by decide) (by decide),
    p.window.injective.apart hScrB.2 hScr8B.2 (.inr (by dsimp only; omega)), ?_⟩
  intro i hi
  have hLive := ChatPersistent.stdinLiveByteBound rep (i := i) (by have := view.extent; omega)
  exact ⟨p.apartFromStatic (w := (Fgets.scratch c, 8)) hLive hScrB,
    p.apartFromStatic (w := (Fgets.scratch c - 8, 8)) hLive hScr8B⟩

/-- Build `Fgets.CopyRoom` for copying `n` buffered bytes into `dest c + filled`. -/
theorem fgetsCopyRoom {l entry c dstOff m xs filled n} (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry m) (rep : FileRep m stdin .stdin)
    (view : BufferedBytes m xs) (hPos : 0 < n) (hLe : n ≤ xs.length) (hFit : filled + n ≤ 511) :
    Fgets.CopyRoom c m n (field m stdin 8 64) (Fgets.dest c + BitVec.ofNat 64 filled) := by
  have hSb := p.layout.stackBase; have hHi := p.window.high
  have hScrEq : Fgets.scratch c = (mainBase entry + 968) - BitVec.ofNat 64 3440 := by
    unfold Fgets.scratch; rw [g.hRsp]; change _ - BitVec.ofNat 64 80 = _; rw [bv_sub_sub_f]
  have hScrNat : (Fgets.scratch c).toNat = (mainBase entry + 968).toNat - 3440 := by
    rw [hScrEq]; exact p.window.at_ (by decide : 3440 ≤ 32712)
  have hDstNat : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
    rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
  have hDstB := g.dest_bounds p
  have hTgtEq : Fgets.dest c + BitVec.ofNat 64 filled = (mainBase entry + 968) - BitVec.ofNat 64 (dstOff - filled) := by
    rw [g.hDst]; exact bv_sub_add_f _ dstOff filled (by have := g.hDstLo; omega)
  have hTgtNat : (Fgets.dest c + BitVec.ofNat 64 filled).toNat = (mainBase entry + 968).toNat - (dstOff - filled) := by
    rw [hTgtEq]; exact p.window.at_ (by have := g.hDstHi; omega)
  have hNe : xs ≠ [] := by intro he; rw [he] at hLe; simp at hLe; omega
  have hSrcRd : Readable m (field m stdin 8 64) n := (view.readable hNe).sub (Nat.le_refl _) (by omega)
  have hSrcTop : (field m stdin 8 64).toNat + n ≤ 0x419000 := by
    rcases rep.readBounds with ⟨h0, h1⟩ | ⟨_, _, r3⟩
    · have := view.extent; rw [h0, h1] at this; simp at this; omega
    · have hTop : (Musl.Stdio.FileKind.buffer stdin .stdin).toNat + Musl.Stdio.FileKind.stdin.capacity ≤ 0x419000 := by
        unfold Musl.Stdio.FileKind.buffer Musl.Stdio.FileKind.capacity; decide
      have := view.extent; omega
  have := g.hDstLo; have := g.hDstHi
  refine ⟨p.window.injective, rep.readable.sub (by decide) (by decide),
    by rw [hScrEq]; exact p.window.readAt (by decide) (by decide),
    by rw [hScrEq]; exact p.window.writeAt (by decide) (by decide),
    hSrcRd,
    (g.dest_region p).writeAt filled n (by omega) (by omega),
    .inl (by dsimp only; omega),
    .inl (by dsimp only; omega),
    .inl (by dsimp only; omega)⟩

/-- Build `Uflow.Room inner stdin` when `inner.rsp = slot c 10 = base - 3440`. -/
theorem fgetsUflowRoom {l entry c dstOff inner} (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry inner.mem) (rep : FileRep inner.mem stdin .stdin)
    (hSp : inner.rsp = StackWords.slot c (10 : Fgets.Slot)) :
    Uflow.Room inner stdin := by
  have hSb := p.layout.stackBase; have hHi := p.window.high
  have hRspEq : inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3440 :=
    hSp.trans (g.slot_eq (10 : Fgets.Slot))
  have hSlotEq (d : Nat) : Uflow.slot inner d = (mainBase entry + 968) - BitVec.ofNat 64 (3440 + d) := by
    unfold Uflow.slot; rw [hRspEq, bv_sub_sub_f]
  have hDepths : ∀ d ∈ Uflow.depths, d ≤ 40 := by decide
  have hSlotNat {d : Nat} (hd : d ∈ Uflow.depths) :
      (Uflow.slot inner d).toNat = (mainBase entry + 968).toNat - (3440 + d) := by
    rw [hSlotEq d]; exact p.window.at_ (by have := hDepths d hd; omega)
  have hInHi : stdin.toNat + 232 ≤ 0x419000 := by decide
  refine ⟨⟨rep.readable, rep.writable, fun x y _ _ => p.window.injective x y trivial trivial⟩,
    fun d hd => by rw [hSlotEq d]; exact p.window.readAt (by have := hDepths d hd; omega) (by omega),
    fun d hd _ => by rw [hSlotEq d]; exact p.window.writeAt (by have := hDepths d hd; omega) (by omega),
    fun d hd e he hne => ?_,
    fun d hd => ?_⟩
  · have hGap : d + 8 ≤ e ∨ e + 8 ≤ d := by
      simp only [Uflow.depths, List.mem_cons, List.not_mem_nil, or_false] at hd he
      rcases hd with rfl | rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | omega
    have sd := hSlotNat hd; have se := hSlotNat he
    have := hDepths d hd; have := hDepths e he
    exact p.window.injective.apart (by omega) (by omega)
      (by rcases hGap with h1 | h2
          · exact .inr (by dsimp only; omega)
          · exact .inl (by dsimp only; omega))
  · have sd := hSlotNat hd; have := hDepths d hd
    exact p.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))

/-- Build `ReadRequest.Input`, `ReadFile.Layout`, and `ReadFile.Scratch` for the
    scalar `__stdio_read` call inside `__uflow` (`reader.rsp = base - 3472`). -/
theorem fgetsReadRooms {l entry c dstOff inner reader} (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry reader.mem) (rep : FileRep reader.mem stdin .stdin)
    (hInnerSp : inner.rsp = StackWords.slot c (10 : Fgets.Slot))
    (hFile : word reader.args 7 = stdin)
    (hDst : word reader.args 6 = inner.rsp - 9)
    (hCnt : word reader.args 2 = 1)
    (hSp : reader.rsp = Uflow.slot inner 32)
    (hFs : word reader.args 53 = 0x418078) :
    ReadRequest.Input reader 0x4177e8 0 ∧
      ReadFile.Layout reader 0x4177e8 ∧
      ReadFile.Scratch reader 0x4177e8 := by
  have hSb := p.layout.stackBase; have hLow := p.window.low; have hHi := p.window.high
  have hInnerEq : inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3440 :=
    hInnerSp.trans (g.slot_eq (10 : Fgets.Slot))
  have hRspEq : reader.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3472 := by
    rw [hSp]; unfold Uflow.slot; rw [hInnerEq, bv_sub_sub_f]
  have hRspNat : reader.rsp.toNat = (mainBase entry + 968).toNat - 3472 := by
    rw [hRspEq]; exact p.window.at_ (by decide : 3472 ≤ 32712)
  have hLastEq : ReadReply.lastByte reader = (mainBase entry + 968) - BitVec.ofNat 64 3449 := by
    have h1 : ReadReply.lastByte reader = inner.rsp - BitVec.ofNat 64 9 := by
      unfold ReadReply.lastByte; rw [hDst, hCnt]; bv_omega
    rw [h1, hInnerEq, bv_sub_sub_f]
  have hLastNat : (ReadReply.lastByte reader).toNat = (mainBase entry + 968).toNat - 3449 := by
    rw [hLastEq]; exact p.window.at_ (by decide : 3449 ≤ 32712)
  have hSlotEq {n : Nat} (i : Fin (n + 1)) :
      StackWords.slot reader i = (mainBase entry + 968) - BitVec.ofNat 64 (3472 + 8 * i.val) := by
    unfold StackWords.slot; rw [hRspEq, bv_sub_sub_f]
  have hSlotNat {n : Nat} (hn : n ≤ 11) (i : Fin (n + 1)) :
      (StackWords.slot reader i).toNat = (mainBase entry + 968).toNat - (3472 + 8 * i.val) := by
    rw [hSlotEq i]; exact p.window.at_ (by have := i.isLt; omega)
  have mkRoom {k : Nat} (hk : k ≤ 11) : StackWords.Room k reader := by
    refine ⟨fun i => by rw [hSlotEq i]; exact p.window.readAt (by have := i.isLt; omega) (by omega),
      fun i _ => by rw [hSlotEq i]; exact p.window.writeAt (by have := i.isLt; omega) (by omega),
      fun i j hij => ?_⟩
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    have hi := i.isLt; have hj := j.isLt
    have si := hSlotNat (by omega) i; have sj := hSlotNat (by omega) j
    exact p.window.injective.apart (by omega) (by omega)
      (by by_cases hlt : i.val < j.val
          · exact .inr (by dsimp only; omega)
          · exact .inl (by dsimp only; omega))
  have hInHi : stdin.toNat + 232 ≤ 0x419000 := by decide
  have hBufHi : (0x4177e8 : Ptr).toNat + 1024 ≤ 0x419000 := by decide
  have hInBufDisj : NumDisjoint (0x4177e8, 1024) (stdin, 232) := by unfold NumDisjoint; decide
  have hAcc : FileAccess reader.mem (word reader.args 7) := by
    rw [hFile]; exact ⟨rep.readable, rep.writable, fun x y _ _ => p.window.injective x y trivial trivial⟩
  have hInput : ReadRequest.Input reader 0x4177e8 0 := by
    have hOf := ReadRequest.Input.of_file (c := reader) (kind := .stdin) (hFile.symm ▸ rep) hAcc
      (mkRoom (by decide)) (fun i => by
        rw [hFile]; have hi := i.isLt; have si := hSlotNat (by decide) i
        exact p.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hInHi (by dsimp only; omega))))
      (.inl rfl) (by rw [hCnt]; decide)
    simpa [FileKind.buffer, FileKind.fd] using hOf
  have hKwBound : ∀ r ∈ ReadFile.kernelWrites reader 0x4177e8,
      r = (0x4177e8, 1024) ∨ (r.1 = word reader.args 6 ∧ r.2 = 0) := by
    intro r hr
    unfold ReadFile.kernelWrites ReadRequest.directLength at hr
    rw [hCnt] at hr
    simp only [BitVec.sub_self, BitVec.toNat_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl rfl
  have hLayout : ReadFile.Layout reader 0x4177e8 := by
    refine ⟨mkRoom (by decide), ?_, ?_, ?_, ?_, ?_,
      rep.bufRead.sub (Nat.le_refl _) (by decide),
      by rw [hLastEq]; exact p.window.writeAt (by decide) (by decide)⟩
    · intro i r hr
      have hi := i.isLt; have si := hSlotNat (by decide) i
      rcases hKwBound r hr with rfl | ⟨_, h0⟩
      · exact p.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hBufHi (by dsimp only; omega)))
      · intro _ _ j hj; omega
    · intro r hr
      rw [hFile]
      rcases hKwBound r hr with rfl | ⟨_, h0⟩
      · exact p.window.injective.apart (by decide) (by decide) hInBufDisj
      · intro i hi; omega
    · intro i
      rw [hFile]; have hi := i.isLt; have si := hSlotNat (by decide) i
      exact p.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hInHi (by dsimp only; omega)))
    · intro i
      have hi := i.isLt; have si := hSlotNat (by decide) i
      exact p.window.injective.apart (by omega) (by omega) (.inl (by dsimp only; omega))
    · rw [hFile]
      exact p.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hInHi (by dsimp only; omega)))
  -- Build `ReadFile.Scratch reader 0x4177e8` via `Llama2c.Calls.Window` + `Llama2c.Calls.Tls`
  have hScratch : ReadFile.Scratch reader 0x4177e8 := by
    have w : Llama2c.Calls.Window reader.mem reader.rsp 128 8 := by
      have sub : Llama2c.Calls.Window reader.mem ((mainBase entry + 968) - BitVec.ofNat 64 3472) 128 8 := by
        refine ⟨by rw [p.window.at_ (by decide : 3472 ≤ 32712)]; omega,
          by rw [p.window.at_ (by decide : 3472 ≤ 32712)]; omega,
          ?_, ?_, p.window.injective⟩
        · rw [bv_sub_sub_f]; exact p.window.readAt (by decide) (by decide)
        · rw [bv_sub_sub_f]; exact p.window.writeAt (by decide) (by decide)
      rwa [← hRspEq] at sub
    have hErrEq : Musl.errnoSlot reader.mem (word reader.args 53) = 0x4180ac := by
      unfold Musl.errnoSlot; rw [hFs, p.errno.2.1]; decide
    have hFsHi : (0x418078 : Ptr).toNat + 8 ≤ 0x419000 := by decide
    have hErrHi : (0x4180ac : Ptr).toNat + 4 ≤ 0x419000 := by decide
    have t : Llama2c.Calls.Tls reader.mem (word reader.args 53) reader.rsp 128 8 :=
      ⟨hFs ▸ p.errno.1, ⟨by rw [hFs]; decide, .inl (by rw [hFs]; exact Nat.le_trans hFsHi (by omega))⟩,
       by rw [hErrEq]; exact p.errno.2.2.2, ⟨by rw [hErrEq]; decide, .inl (by rw [hErrEq]; exact Nat.le_trans hErrHi (by omega))⟩⟩
    have fr := ReadRequest.frame reader 0x4177e8
    have w' := w.of_space fr.space
    have t' := t.kept w fr (Llama2c.Calls.slotsIn reader rfl (by decide) (by decide) _)
    have hLink : ReadFile.linkSlot reader = reader.rsp - 64 := by
      unfold ReadFile.linkSlot StackWords.slot; dsimp; bv_omega
    have hLinkEq : ReadFile.linkSlot reader = (mainBase entry + 968) - BitVec.ofNat 64 3536 := by
      rw [hLink, hRspEq]; change _ - BitVec.ofNat 64 64 = _; exact bv_sub_sub_f _ 3472 64
    have hLink16Eq : ReadFile.linkSlot reader - 16 = (mainBase entry + 968) - BitVec.ofNat 64 3552 := by
      rw [hLinkEq]; change _ - BitVec.ofNat 64 16 = _; exact bv_sub_sub_f _ 3536 16
    have hLink32Eq : ReadFile.linkSlot reader - 32 = (mainBase entry + 968) - BitVec.ofNat 64 3568 := by
      rw [hLinkEq]; change _ - BitVec.ofNat 64 32 = _; exact bv_sub_sub_f _ 3536 32
    have hErrPrep : Musl.errnoSlot (ReadRequest.prepared reader 0x4177e8) (word reader.args 53) = 0x4180ac := by
      have hSame : memLoad (ReadRequest.prepared reader 0x4177e8) 0x418078 64 = memLoad reader.mem 0x418078 64 := by
        apply fr.load (by decide)
        intro r hr
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
        have hq := q.1.isLt; have sq := hSlotNat (by decide) q.1
        exact p.window.injective.apart (by decide) (by dsimp only; omega) (.inl (Nat.le_trans hFsHi (by dsimp only; omega)))
      unfold Musl.errnoSlot; rw [hFs, hSame, p.errno.2.1]; decide
    have hLinkNat : (ReadFile.linkSlot reader).toNat = (mainBase entry + 968).toNat - 3536 := by
      rw [hLinkEq]; exact p.window.at_ (by decide : 3536 ≤ 32712)
    have hLink16Nat : (ReadFile.linkSlot reader - 16).toNat = (mainBase entry + 968).toNat - 3552 := by
      rw [hLink16Eq]; exact p.window.at_ (by decide : 3552 ≤ 32712)
    have hLink32Nat : (ReadFile.linkSlot reader - 32).toNat = (mainBase entry + 968).toNat - 3568 := by
      rw [hLink32Eq]; exact p.window.at_ (by decide : 3568 ≤ 32712)
    have hFsBuf : NumDisjoint (0x418078, 8) (0x4177e8, 1024) := by unfold NumDisjoint; decide
    have hInErr : NumDisjoint (stdin, 4) (0x4180ac, 4) := by unfold NumDisjoint; decide
    have hIn4Hi : stdin.toNat + 4 ≤ 0x419000 := by decide
    refine ⟨fun u sp fs => Llama2c.Calls.syscallRetOk w' t' (k := 64) (by decide) (by decide) u (sp.trans hLink) fs,
      hFs ▸ p.errno.1, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rw [hFs]
      rcases hKwBound r hr with rfl | ⟨_, h0⟩
      · exact p.window.injective.apart (by decide) (by decide) hFsBuf
      · intro _ _ j hj; omega
    · rw [hFs]
      exact p.window.injective.apart (by decide) (by omega) (.inl (Nat.le_trans hFsHi (by dsimp only; omega)))
    · intro off hoff r hr
      have hOffBound : off ≤ 24 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; omega
      have hSubEq : reader.rsp - BitVec.ofNat 64 off = (mainBase entry + 968) - BitVec.ofNat 64 (3472 + off) := by
        rw [hRspEq, bv_sub_sub_f]
      have hSubNat : (reader.rsp - BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - (3472 + off) := by
        rw [hSubEq]; exact p.window.at_ (by omega)
      simp only [ReadFile.scratchRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      · exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      · exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      · rw [hErrPrep]
        exact p.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hErrHi (by dsimp only; omega)))
    · intro r hr
      rw [hFile]
      simp only [ReadFile.scratchRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact p.window.injective.apart (by decide) (by dsimp only; omega) (.inl (Nat.le_trans hIn4Hi (by dsimp only; omega)))
      · exact p.window.injective.apart (by decide) (by dsimp only; omega) (.inl (Nat.le_trans hIn4Hi (by dsimp only; omega)))
      · exact p.window.injective.apart (by decide) (by dsimp only; omega) (.inl (Nat.le_trans hIn4Hi (by dsimp only; omega)))
      · rw [hErrPrep]
        exact p.window.injective.apart (by decide) (by decide) hInErr
  exact ⟨hInput, hLayout, hScratch⟩

/-- Transport `FileRep stdin .stdin` across `Uflow.AfterToread`. -/
theorem fileRep_afterToread {inner w m} (after : Uflow.AfterToread inner w m)
    (ptr : word inner.args 7 = stdin) (room : Uflow.Room inner stdin)
    (rep : FileRep inner.mem stdin .stdin) :
    FileRep m stdin .stdin ∧
      field m stdin 8 64 = 0x417be8 ∧
      field m stdin 16 64 = 0x417be8 ∧
      field m stdin 0 32 = field inner.mem stdin 0 32 := by
  obtain ⟨tCall, o, hMem, hSp, hFile, hRoom, hPost, rfl⟩ := after.nested
  rw [ptr] at hFile hRoom
  have kPush : KeptBytes inner.mem tCall.mem [(Uflow.slot inner 8, 8), (Uflow.slot inner 32, 8)] := by
    rw [hMem, Uflow.pushed]; exact (KeptBytes.store ..).trans (KeptBytes.store ..)
  have view1 : Memory.space tCall.mem = Memory.space inner.mem := kPush.space
  have viewAll : Memory.space o.store = Memory.space inner.mem := after.frame.space
  have apartPush {off len : Nat} (hpos : 0 < len) (hfit : off + len ≤ 232) :
      ∀ r ∈ ([(Uflow.slot inner 8, 8), (Uflow.slot inner 32, 8)] : List Range),
        Apart inner.mem (stdin + BitVec.ofNat 64 off) len r.1 r.2 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (room.file.apartFrame (room.fileApart 8 (by decide)) off len hfit hpos).symm
    · exact (room.file.apartFrame (room.fileApart 32 (by decide)) off len hfit hpos).symm
  have loadTCall {off bits : Nat} (hpos : 0 < bits / 8) (hfit : off + bits / 8 ≤ 232) :
      field tCall.mem stdin off bits = field inner.mem stdin off bits :=
    kPush.load (room.file.readAt off (bits / 8) hfit hpos).1 (apartPush hpos hfit)
  have hPostStore : o.store = Toread.resetInput (Toread.clearOutput (Toread.setMode tCall stdin) stdin) stdin := by
    simpa [hFile] using hPost.2.1
  have repTCall : FileRep tCall.mem stdin .stdin :=
    rep.words (kPush.readable rep.readable) (kPush.writable rep.writable)
      (kPush.readable rep.bufRead) (kPush.writable rep.bufWrite)
      (fun _ _ hmem => loadTCall (repWordsFit _ hmem).1 (repWordsFit _ hmem).2)
  obtain ⟨rep', hFlags', h8, h16⟩ := Toread.streamState hRoom repTCall
  rw [← hPostStore] at rep' hFlags' h8 h16
  have hLim : FileKind.stdin.buffer stdin + BitVec.ofNat 64 FileKind.stdin.capacity = 0x417be8 := by
    unfold FileKind.buffer FileKind.capacity; decide
  rw [hLim] at h8 h16
  exact ⟨rep', h8, h16, hFlags'.trans (loadTCall (by decide) (by decide))⟩

/-- Transport `ChatPersistent`, `PipeStdioInv`, `CallsTaskEntry`, `FgetsBytesKept`,
    `Prompt.Sentinel`, and `PipeInputWindow` across `Uflow.AfterToread`. -/
theorem afterToread_state {l entry H c dstOff inner w m} {phase : ChatInputPhase} {lost suffix : List UInt8}
    (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry inner.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem })
    (task : CallsTaskEntry inner.mem l.tid)
    (hSent : Prompt.Sentinel inner.mem (Fgets.dest c))
    (hSp : inner.rsp = StackWords.slot c (10 : Fgets.Slot))
    (hPtr : word inner.args 7 = stdin)
    (room : Uflow.Room inner stdin)
    (hSplit : phase.remaining l = lost ++ suffix)
    (hPipe : Spec.Llama2c.pipeBytes { l.initial with external := inner.mem } l.ports.source = suffix)
    (after : Uflow.AfterToread inner w m) :
    ChatPersistent l entry m ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m } ∧
      CallsTaskEntry m l.tid ∧
      FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) inner.mem m ∧
      DestBytesKept (Fgets.dest c) inner.mem m ∧
      Prompt.Sentinel m (Fgets.dest c) ∧
      PipeInputWindow l { l.initial with external := m } suffix ∧
      field m stdin 8 64 = 0x417be8 ∧ field m stdin 16 64 = 0x417be8 ∧
      field m stdin 0 32 = field inner.mem stdin 0 32 ∧
      m.currentSpace? = inner.mem.currentSpace? ∧ m.fileSystem = inner.mem.fileSystem := by
  have hSb := p.layout.stackBase; have hLow := p.window.low; have hHi := p.window.high
  have hSpB := g.sp48_bounds p; have hDstB := g.dest_bounds p
  have hRspEq : inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3440 :=
    hSp.trans (g.slot_eq (10 : Fgets.Slot))
  have hFr : KeptBytes inner.mem m (Uflow.writes inner stdin) := hPtr ▸ after.frame
  have hWrites : ∀ r ∈ Uflow.writes inner stdin,
      ChatLocalWrite entry r ∧
      (((mainBase entry + 968).toNat - 32712 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (c.rsp - 48).toNat) ∨
        Within r (Fgets.dest c, 512) ∨ Within r (stdin, Musl.Stdio.fileBytes) ∨
        Within r (0x4177e0, 1032) ∨ Within r (0x4180ac, 4)) := by
    intro r hr
    simp only [Uflow.writes, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have eq : Uflow.slot inner 8 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := by
        unfold Uflow.slot; rw [hRspEq, bv_sub_sub_f]
      have sf := p.belowChatSp_facts (w := (Uflow.slot inner 8, 8)) (k := 3448) (by decide) (by decide) (by dsimp only; decide) eq
      have nat : (Uflow.slot inner 8).toNat = (mainBase entry + 968).toNat - 3448 := by rw [eq]; exact p.window.at_ (by decide : 3448 ≤ 32712)
      exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · have eq : Uflow.slot inner 32 = (mainBase entry + 968) - BitVec.ofNat 64 3472 := by
        unfold Uflow.slot; rw [hRspEq, bv_sub_sub_f]
      have sf := p.belowChatSp_facts (w := (Uflow.slot inner 32, 8)) (k := 3472) (by decide) (by decide) (by dsimp only; decide) eq
      have nat : (Uflow.slot inner 32).toNat = (mainBase entry + 968).toNat - 3472 := by rw [eq]; exact p.window.at_ (by decide : 3472 ≤ 32712)
      exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · have eq : Uflow.slot inner 40 = (mainBase entry + 968) - BitVec.ofNat 64 3480 := by
        unfold Uflow.slot; rw [hRspEq, bv_sub_sub_f]
      have sf := p.belowChatSp_facts (w := (Uflow.slot inner 40, 8)) (k := 3480) (by decide) (by decide) (by dsimp only; decide) eq
      have nat : (Uflow.slot inner 40).toNat = (mainBase entry + 968).toNat - 3480 := by rw [eq]; exact p.window.at_ (by decide : 3480 ≤ 32712)
      exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · exact ⟨.inr (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩), .inr (.inr (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))⟩
  have fbk : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) inner.mem m :=
    FgetsBytesKept.of_kept p hFr (fun r hr => (hWrites r hr).2) hSpB.2.2 hDstB.2.2
  obtain ⟨rep', h8, h16, hFl⟩ := fileRep_afterToread after hPtr room stdio.staticIn
  obtain ⟨_, eqM⟩ := hFr.eq
  have hPipesEq : m.pipes = inner.mem.pipes := by rw [eqM]
  have hEof' : (field m stdin 0 32 &&& (16 : BitVec 32)) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source = [] ∧
      field m stdin 8 64 = field m stdin 16 64 := by
    rw [hFl, h8, h16]
    intro hf
    refine ⟨?_, rfl⟩
    simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipesEq] using (p.stdinEof hf).1
  have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  have hIn232 : stdin.toNat + 232 ≤ 0x419000 := by decide
  have hUsrSent : memLoad m (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
    have hU : Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
      rw [chatCaller_sp_eq]; exact bv_sub_add_f _ 3352 1167 (by decide)
    have hUNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
      rw [hU]; exact p.window.at_ (by decide : 2185 ≤ 32712)
    have hEq : memLoad m (Alloc.sp (chatCaller entry) + 1167) 8 = memLoad inner.mem (Alloc.sp (chatCaller entry) + 1167) 8 := by
      apply hFr.load (by change _ + 1 ≤ _; omega)
      intro r hr
      simp only [Uflow.writes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · have nat : (Uflow.slot inner 8).toNat = (mainBase entry + 968).toNat - 3448 := by
          unfold Uflow.slot; rw [hRspEq, bv_sub_sub_f]; exact p.window.at_ (by decide : 3448 ≤ 32712)
        exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      · have nat : (Uflow.slot inner 32).toNat = (mainBase entry + 968).toNat - 3472 := by
          unfold Uflow.slot; rw [hRspEq, bv_sub_sub_f]; exact p.window.at_ (by decide : 3472 ≤ 32712)
        exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      · have nat : (Uflow.slot inner 40).toNat = (mainBase entry + 968).toNat - 3480 := by
          unfold Uflow.slot; rw [hRspEq, bv_sub_sub_f]; exact p.window.at_ (by decide : 3480 ≤ 32712)
        exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      · exact p.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hIn232 (by dsimp only; omega)))
    exact hEq.trans p.userSentinel
  have p' : ChatPersistent l entry m := p.afterLocalWritesWith hFr (fun r hr => (hWrites r hr).1) hEof' hUsrSent
  have hDbk : DestBytesKept (Fgets.dest c) inner.mem m := by
    intro i hi
    have hDi : (Fgets.dest c + BitVec.ofNat 64 i).toNat = (Fgets.dest c).toNat + i :=
      toNat_add_ofNat hDstB.2.2 hi
    have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
      rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
    have hDstLo := g.hDstLo; have hDstHi := g.hDstHi
    apply hFr.bytes _ (by rw [hDi]; omega)
    intro r hr
    simp only [Uflow.writes, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have nat : (Uflow.slot inner 8).toNat = (mainBase entry + 968).toNat - 3448 := by
        unfold Uflow.slot; rw [hRspEq, bv_sub_sub_f]; exact p.window.at_ (by decide : 3448 ≤ 32712)
      exact p.window.injective.apart (by rw [hDi]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hDi]; omega))
    · have nat : (Uflow.slot inner 32).toNat = (mainBase entry + 968).toNat - 3472 := by
        unfold Uflow.slot; rw [hRspEq, bv_sub_sub_f]; exact p.window.at_ (by decide : 3472 ≤ 32712)
      exact p.window.injective.apart (by rw [hDi]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hDi]; omega))
    · have nat : (Uflow.slot inner 40).toNat = (mainBase entry + 968).toNat - 3480 := by
        unfold Uflow.slot; rw [hRspEq, bv_sub_sub_f]; exact p.window.at_ (by decide : 3480 ≤ 32712)
      exact p.window.injective.apart (by rw [hDi]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hDi]; omega))
    · exact p.window.injective.apart (by rw [hDi]; omega) (by decide) (.inr (Nat.le_trans hIn232 (by dsimp only; rw [hDi]; omega)))
  have hSent' : Prompt.Sentinel m (Fgets.dest c) := hDbk.sentinel hSent
  have hWin' : PipeInputWindow l { l.initial with external := m } suffix := by
    refine ⟨[], ⟨by rw [h8, h16]; simp, by simp, by simp⟩, ?_⟩
    simpa only [List.nil_append, Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipesEq] using hPipe
  have hPipes' : PipeFrame l { l.initial with external := m } := by
    rw [eqM]; exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
      stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
  have hStdio' := (stdioInv_of_fgetsKept p stdio fbk hDstB.1 hFr.space hPipes'
    (by simp [KernelData.pipe?, hPipesEq]) rep' (stdinWindow_of_suffix hSplit hWin')).1
  exact ⟨p', hStdio', taskEntry_of_kept_f hFr task, fbk, hDbk, hSent', hWin', h8, h16, hFl,
    by rw [eqM]; rfl, by rw [eqM]⟩

set_option maxHeartbeats 1200000 in
/-- Transport all invariants across a positive scalar `SYS_read` (`value > 0`) and
    `ReadFile.Positive` (`__stdio_read` epilogue returning 1 byte to `__uflow`). -/
theorem afterScalarPositive_state {l entry H c dstOff inner mInner reader before answers u t e r q copied value o}
    {phase : ChatInputPhase} {lost suffix : List UInt8}
    (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry reader.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := reader.mem })
    (_task : CallsTaskEntry reader.mem l.tid)
    (hSent : Prompt.Sentinel reader.mem (Fgets.dest c))
    (hInnerSp : inner.rsp = StackWords.slot c (10 : Fgets.Slot))
    (hInnerMem : memLoad reader.mem (Uflow.slot inner 8) 64 = word inner.args 3 ∧
      memLoad reader.mem inner.rsp 64 = inner.ret ∧ inner.ret.toNat < Memory.userLimit)
    (hChild : Uflow.Reader inner mInner reader)
    (hSp : reader.rsp = Uflow.slot inner 32)
    (hFile : word reader.args 7 = stdin)
    (hDst : word reader.args 6 = inner.rsp - 9)
    (hCnt : word reader.args 2 = 1)
    (out : Prompt.ScalarReadOutcome l reader before answers u t e r q copied value)
    (hPos : 0 < value)
    (hReadPost : ReadFile.Positive reader true ReadLine.buffer u t.external o)
    (hAbi : reader.Returns o)
    (_hOne : word o.values 0 = 1)
    (hSplit : phase.remaining l = lost ++ suffix)
    (hWin : PipeInputWindow l { t with external := o.store } suffix) :
    ChatPersistent l entry o.store ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store } ∧
      CallsTaskEntry o.store l.tid ∧
      FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) reader.mem o.store ∧
      DestBytesKept (Fgets.dest c) reader.mem o.store ∧
      Prompt.Sentinel o.store (Fgets.dest c) ∧
      Uflow.ReturnFrame inner o.values o.store ∧
      Readable o.store (Uflow.slot inner 9) 1 ∧
      o.store.currentSpace? = reader.mem.currentSpace? ∧
      o.store.fileSystem = reader.mem.fileSystem := by
  have hSb := p.layout.stackBase; have hLow := p.window.low; have hHi := p.window.high
  have hSpB := g.sp48_bounds p; have hDstB := g.dest_bounds p
  have hInnerEq : inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3440 :=
    hInnerSp.trans (g.slot_eq (10 : Fgets.Slot))
  have hRspEq : reader.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3472 := by
    rw [hSp]; unfold Uflow.slot; rw [hInnerEq, bv_sub_sub_f]
  have hLastEq : ReadReply.lastByte reader = (mainBase entry + 968) - BitVec.ofNat 64 3449 := by
    have h1 : ReadReply.lastByte reader = inner.rsp - BitVec.ofNat 64 9 := by
      unfold ReadReply.lastByte; rw [hDst, hCnt]; bv_omega
    rw [h1, hInnerEq, bv_sub_sub_f]
  have hSpillFacts : ∀ w ∈ StackWords.ranges reader (ReadRequest.spills reader 0x4177e8),
      ChatLocalWrite entry w ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
      ((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (c.rsp - 48).toNat) := by
    intro w hw
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
    have hq := q.1.isLt
    have eq : StackWords.slot reader q.1 = (mainBase entry + 968) - BitVec.ofNat 64 (3472 + 8 * q.1.val) := by
      unfold StackWords.slot; rw [hRspEq, bv_sub_sub_f]
    have sf := p.belowChatSp_facts (w := (StackWords.slot reader q.1, 8)) (k := 3472 + 8 * q.1.val) (by omega) (by omega) (by dsimp only; omega) eq
    have nat : (StackWords.slot reader q.1).toNat = (mainBase entry + 968).toNat - (3472 + 8 * q.1.val) := by
      rw [eq]; exact p.window.at_ (by omega)
    exact ⟨sf.1, sf.2.1, sf.2.2.1, by dsimp only; omega, by dsimp only; omega⟩
  -- 1. `reader.mem` → `t.external` across `ScalarReadOutcome`
  have pT : ChatPersistent l entry t.external :=
    p.afterScalarRead out (fun w hw => ⟨(hSpillFacts w hw).1, (hSpillFacts w hw).2.1, (hSpillFacts w hw).2.2.1⟩)
  have fbk1 : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) reader.mem t.external := by
    apply FgetsBytesKept.of_bytes p out.afterByteOutside _ hSpB.2.2 hDstB.2.2
    intro w hw
    rcases List.mem_append.mp hw with h1 | h2
    · exact .inl (hSpillFacts w h1).2.2.2
    · obtain rfl := List.mem_singleton.mp h2
      exact .inr (.inr (.inr (.inl (by unfold Within; decide))))
  -- 2. `t.external` → `o.store` across `ReadFile.Positive` (`ReadLine.filledFrame`)
  have hReported : (word u 0).toNat = value.toNat := by
    have sign : (word u 0).msb = false := by
      simp [BitVec.msb_eq_toInt, show ¬ (word u 0).toInt < 0 by rw [out.result]; omega]
    have hRes := out.result
    rw [BitVec.toInt_eq_toNat_of_msb sign] at hRes
    omega
  have hMore : ¬ (word u 0).toNat ≤ ReadRequest.directLength reader := by
    simp only [ReadRequest.directLength, hCnt, BitVec.sub_self, BitVec.toNat_zero, hReported]; omega
  unfold ReadFile.Positive at hReadPost
  simp only [hMore, ite_false, hCnt, BitVec.sub_self, BitVec.sub_zero] at hReadPost
  obtain ⟨_, hStoreO, hPos8, hPos16, _⟩ := hReadPost
  have kFill : KeptBytes t.external o.store (ReadLine.userWrites reader) :=
    hStoreO ▸ ReadLine.filledFrame reader u t.external (word u 0 + ReadLine.buffer) out.saved.sp
  have hUserWrites : ∀ w ∈ ReadLine.userWrites reader,
      ChatLocalWrite entry w ∧
      (((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (c.rsp - 48).toNat) ∨
        Within w (Fgets.dest c, 512) ∨ Within w (stdin, Musl.Stdio.fileBytes) ∨
        Within w (0x4177e0, 1032) ∨ Within w (0x4180ac, 4)) := by
    intro w hw
    simp only [ReadLine.userWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · have eq : reader.rsp - 64 = (mainBase entry + 968) - BitVec.ofNat 64 3536 := by
        change reader.rsp - BitVec.ofNat 64 64 = _; rw [hRspEq, bv_sub_sub_f]
      have sf := pT.belowChatSp_facts (w := (reader.rsp - 64, 8)) (k := 3536) (by decide) (by decide) (by dsimp only; decide) eq
      have nat : (reader.rsp - 64).toNat = (mainBase entry + 968).toNat - 3536 := by
        rw [eq]; exact pT.window.at_ (by decide : 3536 ≤ 32712)
      exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · rw [hFile]
      exact ⟨.inr (.inl (by unfold Within; decide)), .inr (.inr (.inl (by unfold Within; decide)))⟩
    · rw [hFile]
      exact ⟨.inr (.inl (by unfold Within; decide)), .inr (.inr (.inl (by unfold Within; decide)))⟩
    · have sf := pT.belowChatSp_facts (w := (ReadReply.lastByte reader, 1)) (k := 3449) (by decide) (by decide) (by dsimp only; decide) hLastEq
      have nat : (ReadReply.lastByte reader).toNat = (mainBase entry + 968).toNat - 3449 := by
        rw [hLastEq]; exact pT.window.at_ (by decide : 3449 ≤ 32712)
      exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  have fbk2 : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) t.external o.store :=
    FgetsBytesKept.of_kept pT kFill (fun w hw => (hUserWrites w hw).2) hSpB.2.2 hDstB.2.2
  have fbk : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) reader.mem o.store := fbk1.trans fbk2
  have hViewT : Memory.space t.external = Memory.space reader.mem := by simp [Memory.space, out.afterSpace]
  have hViewO : Memory.space o.store = Memory.space reader.mem := kFill.space.trans hViewT
  obtain ⟨_, eqFill⟩ := kFill.eq
  have hSpO : o.store.currentSpace? = reader.mem.currentSpace? :=
    (by rw [eqFill]; rfl : o.store.currentSpace? = t.external.currentSpace?).trans out.afterSpace
  have hFsO : o.store.fileSystem = reader.mem.fileSystem :=
    (by rw [eqFill] : o.store.fileSystem = t.external.fileSystem).trans out.afterFileSystem
  -- `FileRep o.store stdin .stdin`:
  have hOffered := out.copy.offered
  rw [out.buffers] at hOffered
  simp only [LinuxUser.Pipe.peek, List.length_take, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hOffered
  have hRepLe := out.copy.reported_le_copied
  have hValLe : value.toNat ≤ 1024 := by omega
  have hFlagsO : field o.store stdin 0 32 = field reader.mem stdin 0 32 := by
    have hIn4 : stdin.toNat + 4 ≤ 0x419000 := by decide
    have h1 : field o.store stdin 0 32 = field t.external stdin 0 32 := by
      apply kFill.load (by decide)
      intro w hw
      simp only [ReadLine.userWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have nat : (reader.rsp - 64).toNat = (mainBase entry + 968).toNat - 3536 := by
          rw [show reader.rsp - 64 = (mainBase entry + 968) - BitVec.ofNat 64 3536 by
            change reader.rsp - BitVec.ofNat 64 64 = _; rw [hRspEq, bv_sub_sub_f]]
          exact pT.window.at_ (by decide : 3536 ≤ 32712)
        exact pT.window.injective.apart (by decide) (by dsimp only; omega) (.inl (Nat.le_trans hIn4 (by dsimp only; omega)))
      · rw [hFile]; exact pT.window.injective.apart (by decide) (by decide) (by unfold NumDisjoint; decide)
      · rw [hFile]; exact pT.window.injective.apart (by decide) (by decide) (by unfold NumDisjoint; decide)
      · have nat : (ReadReply.lastByte reader).toNat = (mainBase entry + 968).toNat - 3449 := by
          rw [hLastEq]; exact pT.window.at_ (by decide : 3449 ≤ 32712)
        exact pT.window.injective.apart (by decide) (by dsimp only; omega) (.inl (Nat.le_trans hIn4 (by dsimp only; omega)))
    have h2 : field t.external stdin 0 32 = field reader.mem stdin 0 32 := by
      apply memLoad_congr; intro i hi
      have addr := toNat_add_ofNat (a := stdin) (n := 4) (by decide) (show i < 4 by omega)
      have hIn4Lim : stdin.toNat + 4 ≤ Memory.userLimit := by decide
      have hIn4Buf : stdin.toNat + 4 ≤ (0x4177e8 : Ptr).toNat := by decide
      apply out.afterByteOutside (stdin + BitVec.ofNat 64 i) (by rw [addr]; omega)
      intro w hw
      rcases List.mem_append.mp hw with hS | hB
      · have hS4 := (hSpillFacts w hS).2.2.2
        exact p.window.injective.apart (by rw [addr]; omega) (by omega) (.inl (by dsimp only; rw [addr]; omega))
      · obtain rfl := List.mem_singleton.mp hB
        exact p.window.injective.apart (by rw [addr]; omega) (by decide) (.inl (by dsimp only; rw [addr]; omega))
    exact h1.trans h2
  have hFieldsO : ∀ off bits, 24 ≤ off ∧ 0 < bits / 8 ∧ off + bits / 8 ≤ Musl.Stdio.fileBytes →
      field o.store stdin off bits = field reader.mem stdin off bits := by
    intro off bits ⟨h24, hpos, hfit⟩
    have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
    have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    have hInLim : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by decide
    have hIn8 : (stdin + 8 : Ptr).toNat = stdin.toNat + 8 := by decide
    have h1 : field o.store stdin off bits = field t.external stdin off bits := by
      apply kFill.load (by rw [addr]; omega)
      intro w hw
      simp only [ReadLine.userWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have nat : (reader.rsp - 64).toNat = (mainBase entry + 968).toNat - 3536 := by
          rw [show reader.rsp - 64 = (mainBase entry + 968) - BitVec.ofNat 64 3536 by
            change reader.rsp - BitVec.ofNat 64 64 = _; rw [hRspEq, bv_sub_sub_f]]
          exact pT.window.at_ (by decide : 3536 ≤ 32712)
        exact pT.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [addr]; omega))
      · rw [hFile]
        exact pT.window.injective.apart (by rw [addr]; omega) (by decide)
          (.inr (by dsimp only; rw [addr]; omega))
      · rw [hFile]
        exact pT.window.injective.apart (by rw [addr]; omega) (by decide)
          (.inr (by dsimp only; rw [addr]; omega))
      · have nat : (ReadReply.lastByte reader).toNat = (mainBase entry + 968).toNat - 3449 := by
          rw [hLastEq]; exact pT.window.at_ (by decide : 3449 ≤ 32712)
        exact pT.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [addr]; omega))
    have h2 : field t.external stdin off bits = field reader.mem stdin off bits := by
      apply memLoad_congr; intro i hi
      have addr2 := toNat_add_ofNat (a := stdin + BitVec.ofNat 64 off) (n := bits / 8)
        (by rw [addr]; omega) hi
      apply out.afterByteOutside (stdin + BitVec.ofNat 64 off + BitVec.ofNat 64 i) (by rw [addr2, addr]; omega)
      intro w hw
      rcases List.mem_append.mp hw with hS | hB
      · have hS4 := (hSpillFacts w hS).2.2.2
        exact p.window.injective.apart (by rw [addr2, addr]; omega) (by omega) (.inl (by dsimp only; rw [addr2, addr]; omega))
      · obtain rfl := List.mem_singleton.mp hB
        have hInBuf : stdin.toNat + Musl.Stdio.fileBytes ≤ (0x4177e8 : Ptr).toNat := by decide
        exact p.window.injective.apart (by rw [addr2, addr]; omega) (by decide) (.inl (by dsimp only; rw [addr2, addr]; omega))
    exact h1.trans h2
  have hRepO : FileRep o.store stdin .stdin := by
    apply stdio.staticIn.ofReadWindow hViewO (by rw [hFlagsO]; exact stdio.staticIn.flags)
    · right
      rw [hFile] at hPos8 hPos16
      have hBuf : ReadLine.buffer = (0x4177e8 : Ptr) := by decide
      have h8 : field o.store stdin 8 64 = 0x4177e9 := by simpa [field, hBuf] using hPos8
      have h16 : field o.store stdin 16 64 = 0x4177e8 + BitVec.ofNat 64 value.toNat := by
        have hEqU : word u 0 = BitVec.ofNat 64 value.toNat := by rw [← hReported]; simp
        simpa [field, hBuf, hEqU, BitVec.add_comm] using hPos16
      rw [h8, h16]
      change (0x4177e8 : Ptr).toNat ≤ (0x4177e9 : Ptr).toNat ∧
        (0x4177e9 : Ptr).toNat ≤ ((0x4177e8 : Ptr) + BitVec.ofNat 64 value.toNat).toNat ∧
        ((0x4177e8 : Ptr) + BitVec.ofNat 64 value.toNat).toNat ≤ (0x4177e8 : Ptr).toNat + 1024
      have hNat16 : ((0x4177e8 : Ptr) + BitVec.ofNat 64 value.toNat).toNat = (0x4177e8 : Ptr).toNat + value.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have h1 : value.toNat % 2^64 = value.toNat := Nat.mod_eq_of_lt (by omega)
        rw [h1]; exact Nat.mod_eq_of_lt (by have : (0x4177e8 : Ptr).toNat = 4290536 := (by decide); omega)
      rw [hNat16]; have : (0x4177e8 : Ptr).toNat = 4290536 := by decide
      have : (0x4177e9 : Ptr).toNat = 4290537 := by decide
      omega
    · rintro (h | h) <;> cases h
    · exact hFieldsO
  -- `ChatPersistent l entry o.store`:
  have hEofO : (field o.store stdin 0 32 &&& (16 : BitVec 32)) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := o.store } l.ports.source = [] ∧
      field o.store stdin 8 64 = field o.store stdin 16 64 := by
    rw [hFlagsO]
    intro hf
    -- Contradiction: `value > 0` implies `pipeBytes before ≠ []`, but `p.stdinEof hf` says `pipeBytes reader.mem = []`!
    obtain ⟨hEmp, _⟩ := p.stdinEof hf
    have hBefore : Spec.Llama2c.pipeBytes before l.ports.source = [] := by
      simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, out.beforePipes] using hEmp
    have hQ : q.buffers.flatMap (·.bytes) = [] := by
      have := out.copy.queue
      simpa [Spec.Llama2c.pipeBytes, this] using hBefore
    rw [hQ] at hOffered; simp at hOffered; omega
  have hUsrSentO : memLoad o.store (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
    have hU : Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
      rw [chatCaller_sp_eq]; exact bv_sub_add_f _ 3352 1167 (by decide)
    have hUNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
      rw [hU]; exact p.window.at_ (by decide : 2185 ≤ 32712)
    have hEq : memLoad o.store (Alloc.sp (chatCaller entry) + 1167) 8 = memLoad reader.mem (Alloc.sp (chatCaller entry) + 1167) 8 := by
      have hStep1 : memLoad t.external (Alloc.sp (chatCaller entry) + 1167) 8 = memLoad reader.mem (Alloc.sp (chatCaller entry) + 1167) 8 := by
        apply memLoad_congr; intro i hi
        have hI : i = 0 := by omega
        subst hI
        rw [BitVec.add_zero]
        apply out.afterByteOutside _ (by omega)
        intro w hw
        rcases List.mem_append.mp hw with hS | hB
        · have hS4 := (hSpillFacts w hS).2.2.2
          exact p.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
        · obtain rfl := List.mem_singleton.mp hB
          have hBufHi : (0x4177e8 : Ptr).toNat + 1024 ≤ 0x419000 := by decide
          exact p.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hBufHi (by dsimp only; omega)))
      have hStep2 : memLoad o.store (Alloc.sp (chatCaller entry) + 1167) 8 = memLoad t.external (Alloc.sp (chatCaller entry) + 1167) 8 := by
        apply kFill.load (by change _ + 1 ≤ _; omega)
        intro w hw
        simp only [ReadLine.userWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · have nat : (reader.rsp - 64).toNat = (mainBase entry + 968).toNat - 3536 := by
            rw [show reader.rsp - 64 = (mainBase entry + 968) - BitVec.ofNat 64 3536 by
              change reader.rsp - BitVec.ofNat 64 64 = _; rw [hRspEq, bv_sub_sub_f]]
            exact pT.window.at_ (by decide : 3536 ≤ 32712)
          exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
        · rw [hFile]; have hInHi : (stdin + 8 : Ptr).toNat + 16 ≤ 0x419000 := by decide
          exact pT.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hInHi (by dsimp only; omega)))
        · rw [hFile]; have hInHi : (stdin + 8 : Ptr).toNat + 8 ≤ 0x419000 := by decide
          exact pT.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hInHi (by dsimp only; omega)))
        · have nat : (ReadReply.lastByte reader).toNat = (mainBase entry + 968).toNat - 3449 := by
            rw [hLastEq]; exact pT.window.at_ (by decide : 3449 ≤ 32712)
          exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      exact hStep2.trans hStep1
    exact hEq.trans p.userSentinel
  have pO : ChatPersistent l entry o.store :=
    pT.afterLocalWritesWith kFill (fun w hw => (hUserWrites w hw).1) hEofO hUsrSentO
  -- `DestBytesKept` and `Prompt.Sentinel`:
  have hDbkO : DestBytesKept (Fgets.dest c) reader.mem o.store := by
    intro i hi
    have hDi : (Fgets.dest c + BitVec.ofNat 64 i).toNat = (Fgets.dest c).toNat + i :=
      toNat_add_ofNat hDstB.2.2 hi
    have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
      rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
    have hDstLo := g.hDstLo; have hDstHi := g.hDstHi
    have hStep1 : memByte t.external (Fgets.dest c + BitVec.ofNat 64 i) =
        memByte reader.mem (Fgets.dest c + BitVec.ofNat 64 i) := by
      apply out.afterByteOutside (Fgets.dest c + BitVec.ofNat 64 i) (by rw [hDi]; omega)
      intro w hw
      rcases List.mem_append.mp hw with hS | hB
      · have hS4 := (hSpillFacts w hS).2.2.2
        exact p.window.injective.apart (by rw [hDi]; omega) (by omega) (.inr (by dsimp only; rw [hDi]; omega))
      · obtain rfl := List.mem_singleton.mp hB
        have hBufHi : (0x4177e8 : Ptr).toNat + 1024 ≤ 0x419000 := by decide
        exact p.window.injective.apart (by rw [hDi]; omega) (by decide) (.inr (Nat.le_trans hBufHi (by dsimp only; rw [hDi]; omega)))
    have hStep2 : memByte o.store (Fgets.dest c + BitVec.ofNat 64 i) =
        memByte t.external (Fgets.dest c + BitVec.ofNat 64 i) := by
      apply kFill.bytes _ (by rw [hDi]; omega)
      intro w hw
      simp only [ReadLine.userWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have nat : (reader.rsp - 64).toNat = (mainBase entry + 968).toNat - 3536 := by
          rw [show reader.rsp - 64 = (mainBase entry + 968) - BitVec.ofNat 64 3536 by
            change reader.rsp - BitVec.ofNat 64 64 = _; rw [hRspEq, bv_sub_sub_f]]
          exact pT.window.at_ (by decide : 3536 ≤ 32712)
        exact pT.window.injective.apart (by rw [hDi]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hDi]; omega))
      · rw [hFile]; have hInHi : (stdin + 8 : Ptr).toNat + 16 ≤ 0x419000 := by decide
        exact pT.window.injective.apart (by rw [hDi]; omega) (by decide) (.inr (Nat.le_trans hInHi (by dsimp only; rw [hDi]; omega)))
      · rw [hFile]; have hInHi : (stdin + 8 : Ptr).toNat + 8 ≤ 0x419000 := by decide
        exact pT.window.injective.apart (by rw [hDi]; omega) (by decide) (.inr (Nat.le_trans hInHi (by dsimp only; rw [hDi]; omega)))
      · have nat : (ReadReply.lastByte reader).toNat = (mainBase entry + 968).toNat - 3449 := by
          rw [hLastEq]; exact pT.window.at_ (by decide : 3449 ≤ 32712)
        exact pT.window.injective.apart (by rw [hDi]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hDi]; omega))
    exact hStep2.trans hStep1
  have hSentO : Prompt.Sentinel o.store (Fgets.dest c) := hDbkO.sentinel hSent
  -- `CallsTaskEntry o.store l.tid`:
  have taskO : CallsTaskEntry o.store l.tid := by
    obtain ⟨_, eqF⟩ := kFill.eq
    exact ⟨by rw [eqF]; exact out.afterCurrent, fun t' tk ht' => out.afterAlone t' tk (by rw [eqF] at ht'; exact ht')⟩
  -- `Uflow.ReturnFrame inner o.values o.store` and `Readable o.store (Uflow.slot inner 9) 1`:
  have hRetFrame : Uflow.ReturnFrame inner o.values o.store := by
    have loadInnerSlot (d : Nat) (hd : d = 0 ∨ d = 8) :
        memLoad o.store (Uflow.slot inner d) 64 = memLoad reader.mem (Uflow.slot inner d) 64 := by
      have eqD : Uflow.slot inner d = (mainBase entry + 968) - BitVec.ofNat 64 (3440 + d) := by
        unfold Uflow.slot; rw [hInnerEq, bv_sub_sub_f]
      have natD : (Uflow.slot inner d).toNat = (mainBase entry + 968).toNat - (3440 + d) := by
        rw [eqD]; exact p.window.at_ (by rcases hd with rfl | rfl <;> decide)
      have h1 : memLoad t.external (Uflow.slot inner d) 64 = memLoad reader.mem (Uflow.slot inner d) 64 := by
        apply memLoad_congr; intro i hi
        have addr := toNat_add_ofNat (by omega : (Uflow.slot inner d).toNat + 8 ≤ Memory.userLimit) (show i < 8 by omega)
        apply out.afterByteOutside (Uflow.slot inner d + BitVec.ofNat 64 i) (by rw [addr]; omega)
        intro w hw
        rcases List.mem_append.mp hw with hS | hB
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hS
          have hq := q.1.isLt
          have natQ : (StackWords.slot reader q.1).toNat = (mainBase entry + 968).toNat - (3472 + 8 * q.1.val) := by
            unfold StackWords.slot; rw [hRspEq, bv_sub_sub_f]; exact p.window.at_ (by omega)
          exact p.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [addr]; rcases hd with rfl | rfl <;> omega))
        · obtain rfl := List.mem_singleton.mp hB
          have hBHi : (0x4177e8 : Ptr).toNat + 1024 ≤ 0x419000 := by decide
          exact p.window.injective.apart (by rw [addr]; omega) (by decide) (.inr (Nat.le_trans hBHi (by dsimp only; rw [addr]; rcases hd with rfl | rfl <;> omega)))
      have h2 : memLoad o.store (Uflow.slot inner d) 64 = memLoad t.external (Uflow.slot inner d) 64 := by
        apply kFill.load (by change _ + 8 ≤ _; omega)
        intro w hw
        simp only [ReadLine.userWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · have nat : (reader.rsp - 64).toNat = (mainBase entry + 968).toNat - 3536 := by
            rw [show reader.rsp - 64 = (mainBase entry + 968) - BitVec.ofNat 64 3536 by
              change reader.rsp - BitVec.ofNat 64 64 = _; rw [hRspEq, bv_sub_sub_f]]
            exact pT.window.at_ (by decide : 3536 ≤ 32712)
          exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; rcases hd with rfl | rfl <;> omega))
        · rw [hFile]; have hInHi : (stdin + 8 : Ptr).toNat + 16 ≤ 0x419000 := by decide
          exact pT.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hInHi (by dsimp only; rcases hd with rfl | rfl <;> omega)))
        · rw [hFile]; have hInHi : (stdin + 8 : Ptr).toNat + 8 ≤ 0x419000 := by decide
          exact pT.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hInHi (by dsimp only; rcases hd with rfl | rfl <;> omega)))
        · have nat : (ReadReply.lastByte reader).toNat = (mainBase entry + 968).toNat - 3449 := by
            rw [hLastEq]; exact pT.window.at_ (by decide : 3449 ≤ 32712)
          exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; rcases hd with rfl | rfl <;> omega))
      exact h2.trans h1
    obtain ⟨_, spO, _, bpO, r12O, r13O, r14O, r15O, ctrlO⟩ := hAbi
    refine ⟨⟨by rw [spO, hSp]; unfold Uflow.slot; bv_omega,
      bpO.trans hChild.bp, r12O.trans hChild.r12, r13O.trans hChild.r13,
      r14O.trans hChild.r14, r15O.trans hChild.r15, ctrlO.trans hChild.control⟩,
      by rw [show Uflow.slot inner 8 = (mainBase entry + 968) - BitVec.ofNat 64 3448 by unfold Uflow.slot; rw [hInnerEq, bv_sub_sub_f]]
         exact pO.window.readAt (by decide) (by decide),
      by rw [hInnerEq]; exact pO.window.readAt (by decide) (by decide),
      (loadInnerSlot 8 (.inr rfl)).trans hInnerMem.1,
      (show memLoad o.store inner.rsp 64 = memLoad reader.mem inner.rsp 64 by simpa [Uflow.slot] using loadInnerSlot 0 (.inl rfl)).trans hInnerMem.2.1,
      hInnerMem.2.2⟩
  have hByteRd : Readable o.store (Uflow.slot inner 9) 1 := by
    rw [show Uflow.slot inner 9 = (mainBase entry + 968) - BitVec.ofNat 64 3449 by unfold Uflow.slot; rw [hInnerEq, bv_sub_sub_f]]
    exact pO.window.readAt (by decide) (by decide)
  have hPipesO : PipeFrame l { l.initial with external := o.store } := by
    rw [eqFill]
    exact ⟨out.pipes.stdin, out.pipes.stdout, out.pipes.stderr, out.pipes.identities,
      out.pipes.source, out.pipes.closed, out.pipes.sink, out.pipes.reader⟩
  have hSinkO : o.store.pipe? l.ports.sink = reader.mem.pipe? l.ports.sink := by
    rw [eqFill]; exact out.afterSink
  have hStdioO := (stdioInv_of_fgetsKept p stdio fbk hDstB.1 hViewO hPipesO hSinkO hRepO
    (stdinWindow_of_suffix hSplit (pipeInputWindow_of_ext rfl hWin))).1
  exact ⟨pO, hStdioO, taskO, fbk, hDbkO, hSentO, hRetFrame, hByteRd, hSpO, hFsO⟩

set_option maxHeartbeats 1200000 in
/-- Transport all invariants across a non-positive scalar `SYS_read` (`value ≤ 0`)
    and `ReadFile.Zero` (`__stdio_read` failure/EOF epilogue).
    Uses `out.zeroEmpty` to preserve `ChatPersistent.stdinEof` AND to guarantee
    that `F_EOF` remains clear whenever `pipeBytes before ≠ []`. -/
theorem afterScalarFailure_state {l entry H c dstOff inner mInner reader before answers u t e r q copied value o}
    {phase : ChatInputPhase} {lost suffix : List UInt8}
    (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry reader.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := reader.mem })
    (hSent : Prompt.Sentinel reader.mem (Fgets.dest c))
    (hInnerSp : inner.rsp = StackWords.slot c (10 : Fgets.Slot))
    (hInnerMem : memLoad reader.mem (Uflow.slot inner 8) 64 = word inner.args 3 ∧
      memLoad reader.mem inner.rsp 64 = inner.ret ∧ inner.ret.toNat < Memory.userLimit)
    (hChild : Uflow.Reader inner mInner reader)
    (hSp : reader.rsp = Uflow.slot inner 32)
    (hFile : word reader.args 7 = stdin)
    (hFs : word reader.args 53 = 0x418078)
    (hDrained : field reader.mem stdin 8 64 = field reader.mem stdin 16 64)
    (out : Prompt.ScalarReadOutcome l reader before answers u t e r q copied value)
    (hRaw : value = 0 ∨ (-4095 ≤ value ∧ value < 0))
    (hZero : ReadFile.Zero reader true u t.external o)
    (hAbi : reader.Returns o)
    (hSplit : phase.remaining l = lost ++ suffix)
    (hWin : PipeInputWindow l { t with external := o.store } suffix) :
    ChatPersistent l entry o.store ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store } ∧
      CallsTaskEntry o.store l.tid ∧
      FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) reader.mem o.store ∧
      Prompt.Sentinel o.store (Fgets.dest c) ∧
      Uflow.ReturnFrame inner o.values o.store ∧
      (Spec.Llama2c.pipeBytes before l.ports.source ≠ [] → field o.store stdin 0 32 &&& (16 : BitVec 32) = 0) ∧
      o.store.currentSpace? = reader.mem.currentSpace? ∧
      o.store.fileSystem = reader.mem.fileSystem := by
  have hSb := p.layout.stackBase; have hLow := p.window.low; have hHi := p.window.high
  have hSpB := g.sp48_bounds p; have hDstB := g.dest_bounds p
  have hInnerEq : inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3440 :=
    hInnerSp.trans (g.slot_eq (10 : Fgets.Slot))
  have hRspEq : reader.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3472 := by
    rw [hSp]; unfold Uflow.slot; rw [hInnerEq, bv_sub_sub_f]
  have hSpillFacts : ∀ w ∈ StackWords.ranges reader (ReadRequest.spills reader 0x4177e8),
      ChatLocalWrite entry w ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
      ((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (c.rsp - 48).toNat) := by
    intro w hw
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
    have hq := q.1.isLt
    have eq : StackWords.slot reader q.1 = (mainBase entry + 968) - BitVec.ofNat 64 (3472 + 8 * q.1.val) := by
      unfold StackWords.slot; rw [hRspEq, bv_sub_sub_f]
    have sf := p.belowChatSp_facts (w := (StackWords.slot reader q.1, 8)) (k := 3472 + 8 * q.1.val) (by omega) (by omega) (by dsimp only; omega) eq
    have nat : (StackWords.slot reader q.1).toNat = (mainBase entry + 968).toNat - (3472 + 8 * q.1.val) := by
      rw [eq]; exact p.window.at_ (by omega)
    exact ⟨sf.1, sf.2.1, sf.2.2.1, by dsimp only; omega, by dsimp only; omega⟩
  -- 1. `reader.mem` → `t.external` across `ScalarReadOutcome`
  have pT : ChatPersistent l entry t.external :=
    p.afterScalarRead out (fun w hw => ⟨(hSpillFacts w hw).1, (hSpillFacts w hw).2.1, (hSpillFacts w hw).2.2.1⟩)
  have fbk1 : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) reader.mem t.external := by
    apply FgetsBytesKept.of_bytes p out.afterByteOutside _ hSpB.2.2 hDstB.2.2
    intro w hw
    rcases List.mem_append.mp hw with h1 | h2
    · exact .inl (hSpillFacts w h1).2.2.2
    · obtain rfl := List.mem_singleton.mp h2
      exact .inr (.inr (.inr (.inl (by unfold Within; decide))))
  -- 2. `t.external` → `o.store` across `ReadFile.Zero`
  have kZero : KeptBytes t.external o.store (ReadReply.activeRanges true u t.external ++ [(stdin, 4)]) := by
    rw [← hFile]; exact hZero.2.2.1
  have hLinkEq : word u 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3536 := by
    rw [out.saved.sp, hRspEq]; change _ - BitVec.ofNat 64 56 - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_f, bv_sub_sub_f]
  have hLink16Eq : word u 4 - 8 - 16 = (mainBase entry + 968) - BitVec.ofNat 64 3552 := by
    rw [hLinkEq]; change _ - BitVec.ofNat 64 16 = _; exact bv_sub_sub_f _ 3536 16
  have hLink32Eq : word u 4 - 8 - 32 = (mainBase entry + 968) - BitVec.ofNat 64 3568 := by
    rw [hLinkEq]; change _ - BitVec.ofNat 64 32 = _; exact bv_sub_sub_f _ 3536 32
  have hLinkNat : (word u 4 - 8).toNat = (mainBase entry + 968).toNat - 3536 := by
    rw [hLinkEq]; exact pT.window.at_ (by decide : 3536 ≤ 32712)
  have hLink16Nat : (word u 4 - 8 - 16).toNat = (mainBase entry + 968).toNat - 3552 := by
    rw [hLink16Eq]; exact pT.window.at_ (by decide : 3552 ≤ 32712)
  have hLink32Nat : (word u 4 - 8 - 32).toNat = (mainBase entry + 968).toNat - 3568 := by
    rw [hLink32Eq]; exact pT.window.at_ (by decide : 3568 ≤ 32712)
  have hFsU : word u 53 = 0x418078 := (congrArg Prod.fst out.saved.controls).trans hFs
  have hErrnoU : Musl.errnoSlot (ReadReply.spilled true u t.external) (word u 53) = 0x4180ac := by
    have kSp : KeptBytes t.external (ReadReply.spilled true u t.external) [(word u 4 - 8, 8)] := KeptBytes.store ..
    have hLoadFs : memLoad (ReadReply.spilled true u t.external) 0x418078 64 = memLoad t.external 0x418078 64 := by
      apply kSp.load (by decide)
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      have hFsHi : (0x418078 : Ptr).toNat + 8 ≤ 0x419000 := by decide
      exact pT.window.injective.apart (by decide) (by dsimp only; omega) (.inl (Nat.le_trans hFsHi (by dsimp only; omega)))
    unfold Musl.errnoSlot; rw [hFsU, hLoadFs, pT.errno.2.1]; decide
  have hActiveMem : ∀ w ∈ ReadReply.activeRanges true u t.external,
      w = (word u 4 - 8, 8) ∨ w = (word u 4 - 8 - 16, 8) ∨ w = (word u 4 - 8 - 32, 8) ∨ w = (0x4180ac, 4) := by
    intro w hw
    unfold ReadReply.activeRanges at hw
    split at hw
    · unfold ReadReply.normalizerRanges at hw
      rw [hErrnoU] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      exact hw
    · obtain rfl := List.mem_singleton.mp hw; exact .inl rfl
  have hZeroWrites : ∀ w ∈ ReadReply.activeRanges true u t.external ++ [(stdin, 4)],
      ChatLocalWrite entry w ∧
      (((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (c.rsp - 48).toNat) ∨
        Within w (Fgets.dest c, 512) ∨ Within w (stdin, Musl.Stdio.fileBytes) ∨
        Within w (0x4177e0, 1032) ∨ Within w (0x4180ac, 4)) := by
    intro w hw
    rcases List.mem_append.mp hw with hA | hIn
    · rcases hActiveMem w hA with rfl | rfl | rfl | rfl
      · have sf := pT.belowChatSp_facts (w := (word u 4 - 8, 8)) (k := 3536) (by decide) (by decide) (by dsimp only; decide) hLinkEq
        exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
      · have sf := pT.belowChatSp_facts (w := (word u 4 - 8 - 16, 8)) (k := 3552) (by decide) (by decide) (by dsimp only; decide) hLink16Eq
        exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
      · have sf := pT.belowChatSp_facts (w := (word u 4 - 8 - 32, 8)) (k := 3568) (by decide) (by decide) (by dsimp only; decide) hLink32Eq
        exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
      · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))))),
          .inr (.inr (.inr (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)))⟩
    · obtain rfl := List.mem_singleton.mp hIn
      exact ⟨.inr (.inl (by unfold Within; decide)), .inr (.inr (.inl (by unfold Within; decide)))⟩
  have fbk2 : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) t.external o.store :=
    FgetsBytesKept.of_kept pT kZero (fun w hw => (hZeroWrites w hw).2) hSpB.2.2 hDstB.2.2
  have fbk : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) reader.mem o.store := fbk1.trans fbk2
  have hViewT : Memory.space t.external = Memory.space reader.mem := by simp [Memory.space, out.afterSpace]
  have hViewO : Memory.space o.store = Memory.space reader.mem := kZero.space.trans hViewT
  obtain ⟨_, eqZero⟩ := kZero.eq
  have hSpO : o.store.currentSpace? = reader.mem.currentSpace? :=
    (by rw [eqZero]; rfl : o.store.currentSpace? = t.external.currentSpace?).trans out.afterSpace
  have hFsO : o.store.fileSystem = reader.mem.fileSystem :=
    (by rw [eqZero] : o.store.fileSystem = t.external.fileSystem).trans out.afterFileSystem
  -- Preserve `stdin` fields across `out` (all fields) and across `kZero` (`off ≥ 8`):
  have hStdinT {off bits : Nat} (hpos : 0 < bits / 8) (hfit : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field t.external stdin off bits = field reader.mem stdin off bits := by
    have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
    have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    have hInBuf : stdin.toNat + Musl.Stdio.fileBytes ≤ (0x4177e8 : Ptr).toNat := by decide
    apply memLoad_congr; intro i hi
    have addr2 := toNat_add_ofNat (a := stdin + BitVec.ofNat 64 off) (n := bits / 8)
      (by rw [addr]; have : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := (by decide); omega) hi
    apply out.afterByteOutside (stdin + BitVec.ofNat 64 off + BitVec.ofNat 64 i) (by rw [addr2, addr]; omega)
    intro w hw
    rcases List.mem_append.mp hw with hS | hB
    · have hS4 := (hSpillFacts w hS).2.2.2
      exact p.window.injective.apart (by rw [addr2, addr]; omega) (by omega) (.inl (by dsimp only; rw [addr2, addr]; omega))
    · obtain rfl := List.mem_singleton.mp hB
      exact p.window.injective.apart (by rw [addr2, addr]; omega) (by decide) (.inl (by dsimp only; rw [addr2, addr]; omega))
  have hStdinGe8 {off bits : Nat} (h8 : 8 ≤ off) (hpos : 0 < bits / 8) (hfit : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field o.store stdin off bits = field reader.mem stdin off bits := by
    have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
    have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    have hInErr : stdin.toNat + Musl.Stdio.fileBytes ≤ (0x4180ac : Ptr).toNat := by decide
    have h1 : field o.store stdin off bits = field t.external stdin off bits := by
      apply kZero.load (by rw [addr]; have : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := (by decide); omega)
      intro w hw
      rcases List.mem_append.mp hw with hA | hIn
      · rcases hActiveMem w hA with rfl | rfl | rfl | rfl
        · exact pT.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [addr]; omega))
        · exact pT.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [addr]; omega))
        · exact pT.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [addr]; omega))
        · exact pT.window.injective.apart (by rw [addr]; omega) (by decide) (.inl (by dsimp only; rw [addr]; omega))
      · obtain rfl := List.mem_singleton.mp hIn
        exact pT.window.injective.apart (by rw [addr]; omega) (by decide) (.inr (by dsimp only; rw [addr]; omega))
    exact h1.trans (hStdinT hpos hfit)
  have hFlagsO : field o.store stdin 0 32 =
      field reader.mem stdin 0 32 ||| (if decide (Musl.ErrorResult (word u 0)) then 32 else 16) := by
    have h1 : memLoad o.store stdin 32 = ReadReply.newFlags t.external stdin (decide (Musl.ErrorResult (word u 0))) := by
      simpa [hFile] using hZero.2.1
    unfold field
    have hZ : stdin + BitVec.ofNat 64 0 = stdin := BitVec.add_zero stdin
    rw [hZ, h1]
    unfold ReadReply.newFlags
    have hT0 : memLoad t.external stdin 32 = field reader.mem stdin 0 32 := by
      simpa [field] using hStdinT (off := 0) (bits := 32) (by decide) (by decide)
    rw [hT0]; rfl
  have hRepO : FileRep o.store stdin .stdin := by
    apply stdio.staticIn.ofFieldsWithFlags hViewO
    · rw [hFlagsO]
      exact flags_or_clear48 _ _ stdio.staticIn.flags
    · intro off bits ⟨h8, hpos, hfit⟩
      exact hStdinGe8 h8 hpos hfit
  have hDrainedO : field o.store stdin 8 64 = field o.store stdin 16 64 := by
    rw [hStdinGe8 (by decide) (by decide) (by decide), hStdinGe8 (by decide) (by decide) (by decide), hDrained]
  have hNonEmpty : Spec.Llama2c.pipeBytes before l.ports.source ≠ [] →
      field o.store stdin 0 32 &&& (16 : BitVec 32) = 0 := by
    intro hNe
    have hValNe0 : value ≠ 0 := fun hz => hNe (out.zeroEmpty hz)
    have hErrNeg : -4095 ≤ value ∧ value < 0 := by rcases hRaw with h0 | hE; exact (hValNe0 h0).elim; exact hE
    have hErrRes : Musl.ErrorResult (word u 0) := by
      unfold Musl.ErrorResult
      change 18446744073709547520 < (word u 0).toNat
      have hr := out.result
      unfold BitVec.toInt at hr
      split at hr <;> omega
    have hR0 : field reader.mem stdin 0 32 &&& (16 : BitVec 32) = 0 :=
      Classical.byContradiction fun hNz => by
        obtain ⟨hEmp, _⟩ := p.stdinEof hNz
        exact hNe (by simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, out.beforePipes] using hEmp)
    rw [hFlagsO, decide_eq_true hErrRes, ite_eq_left rfl]
    exact flags_or32_and16_zero _ hR0
  have hEofO : (field o.store stdin 0 32 &&& (16 : BitVec 32)) ≠ 0 →
      Spec.Llama2c.pipeBytes { l.initial with external := o.store } l.ports.source = [] ∧
      field o.store stdin 8 64 = field o.store stdin 16 64 := by
    intro hNz
    refine ⟨?_, hDrainedO⟩
    have hBeforeEmpty : Spec.Llama2c.pipeBytes before l.ports.source = [] :=
      Classical.byContradiction fun hNe => hNz (hNonEmpty hNe)
    have hPipesO : o.store.pipes = t.external.pipes := by rw [eqZero]
    have hPB : Spec.Llama2c.pipeBytes { l.initial with external := o.store } l.ports.source =
        Spec.Llama2c.pipeBytes t l.ports.source := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipesO]
    rw [hPB, out.queue, hBeforeEmpty]; simp
  have hUsrSentO : memLoad o.store (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
    have hU : Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
      rw [chatCaller_sp_eq]; exact bv_sub_add_f _ 3352 1167 (by decide)
    have hUNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
      rw [hU]; exact p.window.at_ (by decide : 2185 ≤ 32712)
    have hStep1 : memLoad t.external (Alloc.sp (chatCaller entry) + 1167) 8 = memLoad reader.mem (Alloc.sp (chatCaller entry) + 1167) 8 := by
      apply memLoad_congr; intro i hi
      have hI : i = 0 := by omega
      subst hI
      rw [BitVec.add_zero]
      apply out.afterByteOutside _ (by omega)
      intro w hw
      rcases List.mem_append.mp hw with hS | hB
      · have hS4 := (hSpillFacts w hS).2.2.2
        exact p.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
      · obtain rfl := List.mem_singleton.mp hB
        have hBHi : (0x4177e8 : Ptr).toNat + 1024 ≤ 0x419000 := by decide
        exact p.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hBHi (by dsimp only; omega)))
    have hStep2 : memLoad o.store (Alloc.sp (chatCaller entry) + 1167) 8 = memLoad t.external (Alloc.sp (chatCaller entry) + 1167) 8 := by
      apply kZero.load (by change _ + 1 ≤ _; omega)
      intro w hw
      rcases List.mem_append.mp hw with hA | hIn
      · rcases hActiveMem w hA with rfl | rfl | rfl | rfl
        · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
        · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
        · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
        · have hEHi : (0x4180ac : Ptr).toNat + 4 ≤ 0x419000 := by decide
          exact pT.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hEHi (by dsimp only; omega)))
      · obtain rfl := List.mem_singleton.mp hIn
        have hInHi : stdin.toNat + 4 ≤ 0x419000 := by decide
        exact pT.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hInHi (by dsimp only; omega)))
    exact (hStep2.trans hStep1).trans p.userSentinel
  have pO : ChatPersistent l entry o.store :=
    pT.afterLocalWritesWith kZero (fun w hw => (hZeroWrites w hw).1) hEofO hUsrSentO
  have hSentO : Prompt.Sentinel o.store (Fgets.dest c) := by
    unfold Prompt.Sentinel
    have hD511 : (Fgets.dest c + 511).toNat = (Fgets.dest c).toNat + 511 :=
      toNat_add_ofNat hDstB.2.2 (by decide : 511 < 512)
    have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
      rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
    have hDstLo := g.hDstLo; have hDstHi := g.hDstHi
    have hStep1 : memLoad t.external (Fgets.dest c + 511) 8 = memLoad reader.mem (Fgets.dest c + 511) 8 := by
      apply memLoad_congr; intro i hi
      have hI : i = 0 := by omega
      subst hI
      rw [BitVec.add_zero]
      apply out.afterByteOutside (Fgets.dest c + 511) (by rw [hD511]; omega)
      intro w hw
      rcases List.mem_append.mp hw with hS | hB
      · have hS4 := (hSpillFacts w hS).2.2.2
        exact p.window.injective.apart (by rw [hD511]; omega) (by omega) (.inr (by dsimp only; rw [hD511]; omega))
      · obtain rfl := List.mem_singleton.mp hB
        have hBHi : (0x4177e8 : Ptr).toNat + 1024 ≤ 0x419000 := by decide
        exact p.window.injective.apart (by rw [hD511]; omega) (by decide) (.inr (Nat.le_trans hBHi (by dsimp only; rw [hD511]; omega)))
    have hStep2 : memLoad o.store (Fgets.dest c + 511) 8 = memLoad t.external (Fgets.dest c + 511) 8 := by
      apply kZero.load (by change _ + 1 ≤ _; rw [hD511]; omega)
      intro w hw
      rcases List.mem_append.mp hw with hA | hIn
      · rcases hActiveMem w hA with rfl | rfl | rfl | rfl
        · exact pT.window.injective.apart (by rw [hD511]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hD511]; omega))
        · exact pT.window.injective.apart (by rw [hD511]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hD511]; omega))
        · exact pT.window.injective.apart (by rw [hD511]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hD511]; omega))
        · have hEHi : (0x4180ac : Ptr).toNat + 4 ≤ 0x419000 := by decide
          exact pT.window.injective.apart (by rw [hD511]; omega) (by decide) (.inr (Nat.le_trans hEHi (by dsimp only; rw [hD511]; omega)))
      · obtain rfl := List.mem_singleton.mp hIn
        have hInHi : stdin.toNat + 4 ≤ 0x419000 := by decide
        exact pT.window.injective.apart (by rw [hD511]; omega) (by decide) (.inr (Nat.le_trans hInHi (by dsimp only; rw [hD511]; omega)))
    exact (hStep2.trans hStep1).trans hSent
  have taskO : CallsTaskEntry o.store l.tid :=
    ⟨by rw [eqZero]; exact out.afterCurrent, fun t' tk ht' => out.afterAlone t' tk (by rw [eqZero] at ht'; exact ht')⟩
  have hRetFrame : Uflow.ReturnFrame inner o.values o.store := by
    have loadInnerSlot (d : Nat) (hd : d = 0 ∨ d = 8) :
        memLoad o.store (Uflow.slot inner d) 64 = memLoad reader.mem (Uflow.slot inner d) 64 := by
      have eqD : Uflow.slot inner d = (mainBase entry + 968) - BitVec.ofNat 64 (3440 + d) := by
        unfold Uflow.slot; rw [hInnerEq, bv_sub_sub_f]
      have natD : (Uflow.slot inner d).toNat = (mainBase entry + 968).toNat - (3440 + d) := by
        rw [eqD]; exact p.window.at_ (by rcases hd with rfl | rfl <;> decide)
      have h1 : memLoad t.external (Uflow.slot inner d) 64 = memLoad reader.mem (Uflow.slot inner d) 64 := by
        apply memLoad_congr; intro i hi
        have addr := toNat_add_ofNat (by omega : (Uflow.slot inner d).toNat + 8 ≤ Memory.userLimit) (show i < 8 by omega)
        apply out.afterByteOutside (Uflow.slot inner d + BitVec.ofNat 64 i) (by rw [addr]; omega)
        intro w hw
        rcases List.mem_append.mp hw with hS | hB
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hS
          have hq := q.1.isLt
          have natQ : (StackWords.slot reader q.1).toNat = (mainBase entry + 968).toNat - (3472 + 8 * q.1.val) := by
            unfold StackWords.slot; rw [hRspEq, bv_sub_sub_f]; exact p.window.at_ (by omega)
          exact p.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [addr]; rcases hd with rfl | rfl <;> omega))
        · obtain rfl := List.mem_singleton.mp hB
          have hBHi : (0x4177e8 : Ptr).toNat + 1024 ≤ 0x419000 := by decide
          exact p.window.injective.apart (by rw [addr]; omega) (by decide) (.inr (Nat.le_trans hBHi (by dsimp only; rw [addr]; rcases hd with rfl | rfl <;> omega)))
      have h2 : memLoad o.store (Uflow.slot inner d) 64 = memLoad t.external (Uflow.slot inner d) 64 := by
        apply kZero.load (by change _ + 8 ≤ _; omega)
        intro w hw
        rcases List.mem_append.mp hw with hA | hIn
        · rcases hActiveMem w hA with rfl | rfl | rfl | rfl
          · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; rcases hd with rfl | rfl <;> omega))
          · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; rcases hd with rfl | rfl <;> omega))
          · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; rcases hd with rfl | rfl <;> omega))
          · have hEHi : (0x4180ac : Ptr).toNat + 4 ≤ 0x419000 := by decide
            exact pT.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hEHi (by dsimp only; rcases hd with rfl | rfl <;> omega)))
        · obtain rfl := List.mem_singleton.mp hIn
          have hInHi : stdin.toNat + 4 ≤ 0x419000 := by decide
          exact pT.window.injective.apart (by omega) (by decide) (.inr (Nat.le_trans hInHi (by dsimp only; rcases hd with rfl | rfl <;> omega)))
      exact h2.trans h1
    obtain ⟨_, spO, _, bpO, r12O, r13O, r14O, r15O, ctrlO⟩ := hAbi
    refine ⟨⟨by rw [spO, hSp]; unfold Uflow.slot; bv_omega,
      bpO.trans hChild.bp, r12O.trans hChild.r12, r13O.trans hChild.r13,
      r14O.trans hChild.r14, r15O.trans hChild.r15, ctrlO.trans hChild.control⟩,
      by rw [show Uflow.slot inner 8 = (mainBase entry + 968) - BitVec.ofNat 64 3448 by unfold Uflow.slot; rw [hInnerEq, bv_sub_sub_f]]
         exact pO.window.readAt (by decide) (by decide),
      by rw [hInnerEq]; exact pO.window.readAt (by decide) (by decide),
      (loadInnerSlot 8 (.inr rfl)).trans hInnerMem.1,
      (show memLoad o.store inner.rsp 64 = memLoad reader.mem inner.rsp 64 by simpa [Uflow.slot] using loadInnerSlot 0 (.inl rfl)).trans hInnerMem.2.1,
      hInnerMem.2.2⟩
  have hPipesO : PipeFrame l { l.initial with external := o.store } := by
    rw [eqZero]
    exact ⟨out.pipes.stdin, out.pipes.stdout, out.pipes.stderr, out.pipes.identities,
      out.pipes.source, out.pipes.closed, out.pipes.sink, out.pipes.reader⟩
  have hSinkO : o.store.pipe? l.ports.sink = reader.mem.pipe? l.ports.sink := by
    rw [eqZero]; exact out.afterSink
  have hStdioO := (stdioInv_of_fgetsKept p stdio fbk hDstB.1 hViewO hPipesO hSinkO hRepO
    (stdinWindow_of_suffix hSplit (pipeInputWindow_of_ext rfl hWin))).1
  exact ⟨pO, hStdioO, taskO, fbk, hSentO, hRetFrame, hNonEmpty, hSpO, hFsO⟩

/-! ###`refillAtB28`, `pipeReadEmpty`, `pipeReadLoop`, and `pipeReadAtGateway` -/

private theorem pipeBytes_of_drained_win {l m rem}
    (hDr : field m stdin 8 64 = field m stdin 16 64)
    (hWin : PipeInputWindow l { l.initial with external := m } rem) :
    Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source = rem := by
  obtain ⟨buf, view, hEq⟩ := hWin
  have hLen0 : buf.length = 0 := by
    have he := view.extent
    dsimp only at he
    rw [hDr] at he; omega
  have hNil : buf = [] := List.eq_nil_of_length_eq_zero hLen0
  simpa [hNil] using hEq

/-- Helper: transport `ChatPersistent`, `PipeStdioInv`, `CallsTaskEntry`, `FgetsBytesKept`,
    `Prompt.Sentinel`, `PipeInputWindow`, and `ExitFrame` across a single stack push
    at `k` below `c.rsp - 48` (used for `slot c 10` and `Uflow.slot inner 32`). -/
private theorem afterLowStackPush {l entry H c dstOff m m'} {phase : ChatInputPhase} {lost suffix : List UInt8}
    {a : Ptr} {k : Nat}
    (g : FgetsGeom entry c dstOff)
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (task : CallsTaskEntry m l.tid)
    (hSent : Prompt.Sentinel m (Fgets.dest c))
    (hSplit : phase.remaining l = lost ++ suffix)
    (hWin : PipeInputWindow l { l.initial with external := m } suffix)
    (hk1 : 3416 ≤ k) (hk2 : k ≤ 32712)
    (hAddr : a = (mainBase entry + 968) - BitVec.ofNat 64 k)
    (hFr : KeptBytes m m' [(a, 8)]) :
    ChatPersistent l entry m' ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m' } ∧
      CallsTaskEntry m' l.tid ∧
      FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m m' ∧
      DestBytesKept (Fgets.dest c) m m' ∧
      Prompt.Sentinel m' (Fgets.dest c) ∧
      PipeInputWindow l { l.initial with external := m' } suffix ∧
      field m' stdin 8 64 = field m stdin 8 64 ∧
      field m' stdin 16 64 = field m stdin 16 64 ∧
      field m' stdin 0 32 = field m stdin 0 32 ∧
      m'.currentSpace? = m.currentSpace? ∧ m'.fileSystem = m.fileSystem := by
  have hSb := p.layout.stackBase; have hLow := p.window.low; have hHi := p.window.high
  have hSpB := g.sp48_bounds p; have hDstB := g.dest_bounds p
  have sf := p.belowChatSp_facts (w := (a, 8)) (k := k) (by omega) (by omega) (by dsimp only; omega) hAddr
  have aNat : a.toNat = (mainBase entry + 968).toNat - k := by rw [hAddr]; exact p.window.at_ hk2
  have fbk : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m m' :=
    FgetsBytesKept.of_kept p hFr (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩)
      hSpB.2.2 hDstB.2.2
  have p' : ChatPersistent l entry m' :=
    p.afterLocalWrites hFr (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact sf.1)
      (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact sf.2.1)
      (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact sf.2.2.1)
  have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  have loadIn {off bits : Nat} (hpos : 0 < bits / 8) (hfit : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field m' stdin off bits = field m stdin off bits := by
    have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
    apply hFr.load (by rw [addr]; have : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := (by decide); omega)
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact p.window.injective.apart (by rw [addr]; omega) (by omega) (.inl (by dsimp only; rw [addr]; omega))
  have rep' : FileRep m' stdin .stdin :=
    stdio.staticIn.words (hFr.readable stdio.staticIn.readable) (hFr.writable stdio.staticIn.writable)
      (hFr.readable stdio.staticIn.bufRead) (hFr.writable stdio.staticIn.bufWrite)
      (fun _ _ hmem => loadIn (repWordsFit _ hmem).1 (repWordsFit _ hmem).2)
  have hWin' : PipeInputWindow l { l.initial with external := m' } suffix :=
    hWin.afterWrites hFr (loadIn (by decide) (by decide)) (loadIn (by decide) (by decide))
      (fun i hi w hw => by
        obtain rfl := List.mem_singleton.mp hw
        exact p.apartFromStatic (ChatPersistent.stdinLiveByteBound stdio.staticIn hi) ⟨by omega, by omega⟩)
  obtain ⟨_, eqM⟩ := hFr.eq
  have hPipes' : PipeFrame l { l.initial with external := m' } := by
    rw [eqM]; exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
      stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
  have hStdio' := (stdioInv_of_fgetsKept p stdio fbk hDstB.1 hFr.space hPipes'
    (by simp [KernelData.pipe?, eqM]) rep' (stdinWindow_of_suffix hSplit hWin')).1
  have hDbk : DestBytesKept (Fgets.dest c) m m' := by
    intro i hi
    have hDi : (Fgets.dest c + BitVec.ofNat 64 i).toNat = (Fgets.dest c).toNat + i :=
      toNat_add_ofNat hDstB.2.2 hi
    have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
      rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
    have hDstLo := g.hDstLo; have hDstHi := g.hDstHi
    apply hFr.bytes _ (by rw [hDi]; omega)
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact p.window.injective.apart (by rw [hDi]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hDi]; omega))
  have hSent' : Prompt.Sentinel m' (Fgets.dest c) := hDbk.sentinel hSent
  exact ⟨p', hStdio', taskEntry_of_kept_f hFr task, fbk, hDbk, hSent', hWin',
    loadIn (by decide) (by decide), loadIn (by decide) (by decide), loadIn (by decide) (by decide),
    by rw [eqM]; rfl, by rw [eqM]⟩

set_option maxHeartbeats 1200000 in
/-- Execute one `__uflow` / `__stdio_read` refill starting at `Fgets.block 28`
    when the remaining unread pipe suffix `rem` is nonempty (`rpos = rend`).
    - On a non-positive syscall reply (error), returns `NULL` from `fgets` via `hNull` (`≤ 123` steps).
    - On a positive syscall reply, returns the head byte to `Fgets.block 29` via `hByte` (`≤ 118` steps). -/
theorem refillAtB28 {l entry H c dstOff site m0 v0 st u0} {phase : ChatInputPhase} {filled : Nat}
    {lost rem : List UInt8} {v m}
    {K : Knows} (L : Lifting Img.image K)
    {α : Type} (obs : KernelState → Decision → List α)
    {Q : List α → Thread KernelData → Prop} {acc : List α} {bNull bByte : Nat}
    (g : FgetsGeom entry c dstOff)
    (gw : Guide.PipeGateway l (FileHeap.owns H) (phase.remaining l) site { l.initial with external := m0 } v0 st c u0)
    (hFit : filled ≤ 510)
    (hSplit : phase.remaining l = lost ++ rem)
    (hNe : rem ≠ [])
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (task : CallsTaskEntry m l.tid)
    (hFrame : Fgets.ExitFrame c m)
    (hRegs : Fgets.Registers c v)
    (hPos : word v 12 = Fgets.dest c + BitVec.ofNat 64 filled)
    (hLeft : word v 15 = BitVec.ofNat 64 (511 - filled))
    (hDrained : field m stdin 8 64 = field m stdin 16 64)
    (hWin : PipeInputWindow l { l.initial with external := m } rem)
    (hSent : Prompt.Sentinel m (Fgets.dest c))
    (hNull : ∀ rs (out : CFG.Output Value KernelData Reg.count) consumed,
      Public.history.holds rs → c.Returns out → out.values[22] = v[22] →
      Guide.PipeReadResult l { l.initial with external := c.mem } { l.initial with external := out.store }
        (Fgets.dest c) (word out.values 0) (phase.remaining l) (.readFailed consumed) →
      ChatPersistent l entry out.store →
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := out.store } →
      CallsTaskEntry out.store l.tid →
      Loop.pipeSpent l out.store = Loop.pipeSpent l m →
      Prompt.Sentinel out.store (Fgets.dest c) →
      FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m out.store →
      out.store.currentSpace? = m.currentSpace? →
      out.store.fileSystem = m.fileSystem →
      CallsSegment L l.tid obs Q bNull (acc ++ callsObserved obs rs)
        (Guide.LineCall.result site out.values out.store st))
    (hByte : ∀ rs (outU : Uflow.Out) (byte : UInt8),
      Public.history.holds rs →
      rem[0]? = some byte →
      word outU.values 0 = byte.toBitVec.setWidth 64 →
      outU.values[22] = v[22] →
      Fgets.ExitFrame c outU.store →
      Fgets.Registers c outU.values →
      word outU.values 12 = Fgets.dest c + BitVec.ofNat 64 filled →
      word outU.values 15 = BitVec.ofNat 64 (511 - filled) →
      PipeInputWindow l { l.initial with external := outU.store } (rem.drop 1) →
      ChatPersistent l entry outU.store →
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := outU.store } →
      CallsTaskEntry outU.store l.tid →
      Loop.pipeSpent l outU.store = Loop.pipeSpent l m →
      Prompt.Sentinel outU.store (Fgets.dest c) →
      FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m outU.store →
      DestBytesKept (Fgets.dest c) m outU.store →
      outU.store.currentSpace? = m.currentSpace? →
      outU.store.fileSystem = m.fileSystem →
      CallsSegment L l.tid obs Q bByte (acc ++ callsObserved obs rs)
        (Fgets.block 29 Img.Fn.fgets.b29 outU.values outU.store (Guide.readFrames site st))) :
    CallsSegment L l.tid obs Q (max (123 + bNull) (118 + bByte)) acc
      (Fgets.block 28 Img.Fn.fgets.b28 v m (Guide.readFrames site st)) := by
  have hSpB := g.sp48_bounds p; have hDstB := g.dest_bounds p
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  -- 1. Push return PC at `slot c 10 = base - 3440` and enter `__uflow`
  have w10 : Writable Img.code m (StackWords.slot c (10 : Fgets.Slot)) 8 := by
    rw [g.slot_eq (10 : Fgets.Slot)]; exact p.window.writeAt (by decide) (by decide)
  obtain ⟨inner, uEntry, child, hEntUflow, ⟨jCall, hjCall, pathCall⟩, hDfInner⟩ :=
    fgetsCallUflow w10 hRegs hPos hLeft
  have kPush10 : KeptBytes m inner.mem [(StackWords.slot c (10 : Fgets.Slot), 8)] :=
    child.mem ▸ KeptBytes.store ..
  obtain ⟨p1, stdio1, task1, fbk1, dbk1, sent1, win1, h8_1, h16_1, h0_1, sp1, fs1⟩ :=
    afterLowStackPush g p stdio task hSent hSplit hWin (k := 3440) (by decide) (by decide)
      (g.slot_eq (10 : Fgets.Slot)) kPush10
  have hPipe1 : Spec.Llama2c.pipeBytes { l.initial with external := inner.mem } l.ports.source = rem :=
    pipeBytes_of_drained_win (by rw [h8_1, h16_1, hDrained]) win1
  have hLive1 : memLoad inner.mem stdin 32 &&& (16 : BitVec 32) = 0 :=
    Classical.byContradiction fun hNz => by
      have hEmp := (p1.stdinEof (by simpa [field] using hNz)).1
      exact hNe (hPipe1.symm.trans hEmp)
  have hUflowRoom : Uflow.Room inner stdin := fgetsUflowRoom g p1 stdio1.staticIn child.sp
  have hInnerRet : inner.Returnable :=
    ⟨by rw [child.sp, g.slot_eq (10 : Fgets.Slot)]; exact p1.window.readAt (by decide) (by decide),
     by rw [child.ret]; decide⟩
  have hInnerFs : word inner.args 53 = 0x418078 :=
    (congrArg Prod.fst child.ctrl).trans g.hFs
  -- 2. Live `__uflow` → `__toread` → `__stdio_read`
  obtain ⟨tUflow, hEntUflow', hSegUflow⟩ := uflowLiveSegment (K := K) (L := L) (obs := obs) (Q := Q)
    (acc := acc) (b := max (84 + bNull) (79 + bByte))
    (Fgets.frames (Guide.readFrames site st)) hInnerRet hUflowRoom child.file stdio1.staticIn hLive1
    (fun wT mT afterT _ reader uRead childRead hDfRead hEntRead => by
      obtain ⟨p2, stdio2, task2, fbk2, dbk2, sent2, win2, h8_2, h16_2, h0_2, sp2, fs2⟩ :=
        afterToread_state g p1 stdio1 task1 sent1 child.sp child.file hUflowRoom hSplit hPipe1 afterT
      have kLink32 : KeptBytes mT reader.mem [(Uflow.slot inner 32, 8)] :=
        childRead.memory ▸ KeptBytes.store ..
      have hSp10 : inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3440 :=
        child.sp.trans (g.slot_eq (10 : Fgets.Slot))
      have hSlot32Eq : Uflow.slot inner 32 = (mainBase entry + 968) - BitVec.ofNat 64 3472 := by
        unfold Uflow.slot; rw [hSp10, bv_sub_sub_f]
      obtain ⟨p3, stdio3, task3, fbk3, dbk3, sent3, win3, h8_3, h16_3, h0_3, sp3, fs3⟩ :=
        afterLowStackPush g p2 stdio2 task2 sent2 hSplit win2 (k := 3472) (by decide) (by decide)
          hSlot32Eq kLink32
      have hDrained3 : field reader.mem stdin 8 64 = field reader.mem stdin 16 64 := by
        rw [h8_3, h16_3, h8_2, h16_2]
      have hPipe3 : Spec.Llama2c.pipeBytes { l.initial with external := reader.mem } l.ports.source = rem :=
        pipeBytes_of_drained_win hDrained3 win3
      have hReadFile : word reader.args 7 = stdin := childRead.file.trans child.file
      have hReadFs : word reader.args 53 = 0x418078 :=
        (congrArg Prod.fst childRead.control).trans hInnerFs
      obtain ⟨rInput, rLayout, rScratch⟩ :=
        fgetsReadRooms g p3 stdio3.staticIn child.sp hReadFile childRead.dest childRead.count childRead.stack hReadFs
      have hReadRetPC : reader.ret = Uflow.readPC := by
        change memLoad reader.mem reader.rsp 64 = Uflow.readPC
        rw [childRead.stack, childRead.memory]
        exact memLoad_memStore_kernel Img.code mT _ (by decide) (by decide) _
          (afterT.frame.writable (hUflowRoom.write 32 (by decide) (by decide)))
      have hReadRet : reader.Returnable :=
        ⟨by rw [childRead.stack, hSlot32Eq]; exact p3.window.readAt (by decide) (by decide),
         by rw [hReadRetPC]; decide⟩
      have hInnerSavedAtReader : memLoad reader.mem (Uflow.slot inner 8) 64 = word inner.args 3 ∧
          memLoad reader.mem inner.rsp 64 = inner.ret ∧ inner.ret.toNat < Memory.userLimit := by
        have hEq8 : memLoad reader.mem (Uflow.slot inner 8) 64 = memLoad mT (Uflow.slot inner 8) 64 := by
          apply kLink32.load (by
            have eq8 : Uflow.slot inner 8 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := by
              unfold Uflow.slot; rw [hSp10, bv_sub_sub_f]
            rw [eq8, p2.window.at_ (by decide : 3448 ≤ 32712)]; omega)
          intro w hw; obtain rfl := List.mem_singleton.mp hw
          exact Apart.of_space' afterT.frame.space (hUflowRoom.separate 8 (by decide) 32 (by decide) (by decide))
        have hEq0 : memLoad reader.mem inner.rsp 64 = memLoad mT inner.rsp 64 := by
          apply kLink32.load (by rw [hSp10, p2.window.at_ (by decide : 3440 ≤ 32712)]; omega)
          intro w hw; obtain rfl := List.mem_singleton.mp hw
          have h0 : Uflow.slot inner 0 = inner.rsp := by simp [Uflow.slot]
          rw [← h0]; exact Apart.of_space' afterT.frame.space (hUflowRoom.separate 0 (by decide) 32 (by decide) (by decide))
        exact ⟨hEq8.trans afterT.savedRbx, hEq0.trans afterT.returnWord, hInnerRet.2⟩
      have hFbkToReader : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m reader.mem :=
        (fbk1.trans fbk2).trans fbk3
      have hSpToReader : reader.mem.currentSpace? = m.currentSpace? := sp3.trans (sp2.trans sp1)
      have hFsToReader : reader.mem.fileSystem = m.fileSystem := fs3.trans (fs2.trans fs1)
      have hReadEnv : Prompt.ScalarReadEnv l reader := p3.scalarReadEnv stdio3 task3.current hReadFile
      -- 3. `__stdio_read` block 0 → block 9 → syscall → block 10
      have hSite : CallsSegment L l.tid obs Q (22 + (max (60 + bNull) (55 + bByte) + 2)) acc uRead := by
        apply Public.scalarSiteSegment childRead (Uflow.frames (Fgets.frames (Guide.readFrames site st))) hEntRead rInput
        intro wK regsK hStepK hReqK
        apply Prompt.scalarReadSyscall (Uflow.frames (Fgets.frames (Guide.readFrames site st)))
          hReadEnv rInput hStepK hReqK
        intro before answers uRet tRet eS rPipe qPipe copied value out
        have hHist : Public.history.holds [(before, .reply answers)] :=
          fun _ hr => by obtain rfl := List.mem_singleton.mp hr; exact out.rule
        have hObsEq : acc ++ obs before (.reply answers) = acc ++ callsObserved obs [(before, .reply answers)] := by
          simp [callsObserved]
        have hBeforePB : Spec.Llama2c.pipeBytes before l.ports.source = rem := by
          have : Spec.Llama2c.pipeBytes before l.ports.source =
              Spec.Llama2c.pipeBytes { l.initial with external := reader.mem } l.ports.source := by
            simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, out.beforePipes]
          exact this.trans hPipe3
        obtain ⟨prior, hExpPrior, hPhPrior⟩ := out.entered
        by_cases hPosVal : 0 < value
        · -- Positive read (`value > 0`): returns head byte to `block 29`
          have hBufApart : ∀ i < value.toNat, 0 < i → ∀ w ∈ ReadLine.userWrites reader,
              Apart reader.mem (ReadLine.buffer + BitVec.ofNat 64 i) 1 w.1 w.2 := by
            intro i hi _ w hw
            have hValLe : value.toNat ≤ 1024 := by
              have hOff := out.copy.offered; rw [out.buffers] at hOff
              simp only [LinuxUser.Pipe.peek, List.length_take, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hOff
              have := out.copy.reported_le_copied; omega
            have hBufI : (ReadLine.buffer + BitVec.ofNat 64 i).toNat = (0x4177e8 : Ptr).toNat + i :=
              toNat_add_ofNat (a := 0x4177e8) (n := 1024) (by decide) (by omega)
            have hBTop : (0x4177e8 : Ptr).toNat + 1024 ≤ 0x419000 := by decide
            have hInBuf : (stdin + 8 : Ptr).toNat + 16 ≤ (0x4177e8 : Ptr).toNat := by decide
            have hInBuf8 : (stdin + 8 : Ptr).toNat + 8 ≤ (0x4177e8 : Ptr).toNat := by decide
            simp only [ReadLine.userWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · have nat : (reader.rsp - 64).toNat = (mainBase entry + 968).toNat - 3536 := by
                rw [show reader.rsp - 64 = (mainBase entry + 968) - BitVec.ofNat 64 3536 by
                  change reader.rsp - BitVec.ofNat 64 64 = _; rw [childRead.stack, hSlot32Eq, bv_sub_sub_f]]
                exact p3.window.at_ (by decide : 3536 ≤ 32712)
              exact p3.window.injective.apart (by rw [hBufI]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [hBufI]; omega))
            · rw [hReadFile]
              exact p3.window.injective.apart (by rw [hBufI]; omega) (by decide) (.inr (Nat.le_trans hInBuf (by dsimp only; rw [hBufI]; exact Nat.le_add_right _ _)))
            · rw [hReadFile]
              exact p3.window.injective.apart (by rw [hBufI]; omega) (by decide) (.inr (Nat.le_trans hInBuf8 (by dsimp only; rw [hBufI]; exact Nat.le_add_right _ _)))
            · have nat : (ReadReply.lastByte reader).toNat = (mainBase entry + 968).toNat - 3449 := by
                have h1 : ReadReply.lastByte reader = inner.rsp - BitVec.ofNat 64 9 := by
                  unfold ReadReply.lastByte; rw [childRead.dest, childRead.count]; bv_omega
                rw [h1, hSp10, bv_sub_sub_f]; exact p3.window.at_ (by decide : 3449 ≤ 32712)
              exact p3.window.injective.apart (by rw [hBufI]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [hBufI]; omega))
          obtain ⟨oRead, runRead, abiRead, postRead, oneRead, ⟨byte, hHead, hLoadByte⟩, hWinRead⟩ :=
            Prompt.scalarPositiveReturnWithPost out.copy out.reading out.buffers out.inj
              hExpPrior hPhPrior out.beforeCurrent out.queue rInput rLayout hReadRet out.saved
              childRead.count hReadFile out.length out.dst out.result hPosVal stdio3.staticIn.bufRead hBufApart
          have hHeadRem : rem[0]? = some byte := hBeforePB ▸ hHead
          have hSplitDrop : phase.remaining l = (lost ++ [byte]) ++ rem.drop 1 := by
            cases rem with
            | nil => exact (hNe rfl).elim
            | cons hd tl =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hHeadRem
              subst hHeadRem
              simpa [List.append_assoc] using hSplit
          have hWinReadRem : PipeInputWindow l { tRet with external := oRead.store } (rem.drop 1) :=
            hBeforePB ▸ hWinRead
          obtain ⟨p4, stdio4, task4, fbk4, dbk4, sent4, retFrame4, byteRd4, sp4, fs4⟩ :=
            afterScalarPositive_state g p3 stdio3 task3 sent3 child.sp hInnerSavedAtReader childRead
              childRead.stack hReadFile childRead.dest childRead.count out hPosVal postRead abiRead oneRead
              hSplitDrop hWinReadRem
          obtain ⟨hPopRead, outU, runU, abiU, valU, storeU, winU⟩ :=
            Prompt.uflowScalarReturn childRead abiRead hReadRetPC
              (Fgets.frames (Guide.readFrames site st)) retFrame4 (fun _ => byteRd4) hWinReadRem
          have hDfReadRet : oRead.values[22] = uRet[22] :=
            Musl.Stdio.Direction.within (f := "__stdio_read") (b := 10) (by decide)
              (by rw [Thread.enter_of_func (ReadRequest.syscallSite true).func]; rfl) runRead
          have hDfU : outU.values[22] = oRead.values[22] :=
            Musl.Stdio.Direction.within (f := "__uflow") (b := 3) (by decide)
              (by rw [Thread.enter_of_func Uflow.lookup___uflow]; rfl) runU
          have hDfAll : outU.values[22] = v[22] :=
            hDfU.trans (hDfReadRet.trans (out.df.trans (hDfRead.trans hDfInner)))
          have hValU : word outU.values 0 = byte.toBitVec.setWidth 64 := by
            simpa [oneRead, hLoadByte] using valU
          have hFbkAll : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m outU.store :=
            storeU ▸ hFbkToReader.trans fbk4
          have hDbkAll : DestBytesKept (Fgets.dest c) m outU.store :=
            storeU ▸ ((dbk1.trans dbk2).trans dbk3).trans dbk4
          have hSpAll : outU.store.currentSpace? = m.currentSpace? :=
            (congrArg KernelData.currentSpace? storeU).trans (sp4.trans hSpToReader)
          have hFsAll : outU.store.fileSystem = m.fileSystem :=
            (congrArg KernelData.fileSystem storeU).trans (fs4.trans hFsToReader)
          have hViewU : Memory.space outU.store = Memory.space inner.mem := by
            have h1 : outU.store.currentSpace? = inner.mem.currentSpace? :=
              (congrArg KernelData.currentSpace? storeU).trans (sp4.trans (sp3.trans sp2))
            simp [Memory.space, h1]
          have hLoadSaved : ∀ i : Fgets.Slot, i.val ≤ 6 →
              memLoad outU.store (StackWords.slot c i) 64 = memLoad m (StackWords.slot c i) 64 := by
            intro i hi
            have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
              rw [g.slot_eq i]; exact p.window.at_ (by omega)
            have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
              rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
            have := g.hDstHi
            exact hFbkAll.loadAboveOutsideDest p hSpB.2.1 (by omega) (by change _ + 8 ≤ _; omega) (.inl (by omega))
          obtain ⟨frameU, regsU, posU, leftU⟩ := child.restore hFrame abiU hViewU hLoadSaved
          have hSpentEq : Loop.pipeSpent l outU.store = Loop.pipeSpent l m := by
            have hSinkEq : outU.store.pipe? l.ports.sink = m.pipe? l.ports.sink := by
              rw [storeU]
              obtain ⟨_, eq1⟩ := kPush10.eq
              obtain ⟨_, eq2⟩ := afterT.frame.eq
              obtain ⟨_, eq3⟩ := kLink32.eq
              have hP1 : inner.mem.pipes = m.pipes := by rw [eq1]
              have hP2 : mT.pipes = inner.mem.pipes := by rw [eq2]
              have hP3 : reader.mem.pipes = mT.pipes := by rw [eq3]
              have hO4 : oRead.store.pipe? l.ports.sink = tRet.external.pipe? l.ports.sink := by
                have hM : ¬ (word uRet 0).toNat ≤ ReadRequest.directLength reader := by
                  have hRep : (word uRet 0).toNat = value.toNat := by
                    have sg : (word uRet 0).msb = false := by
                      simp [BitVec.msb_eq_toInt, show ¬ (word uRet 0).toInt < 0 by rw [out.result]; omega]
                    have hRes := out.result
                    rw [BitVec.toInt_eq_toNat_of_msb sg] at hRes; omega
                  simp only [ReadRequest.directLength, childRead.count, BitVec.sub_self, BitVec.toNat_zero, hRep]; omega
                unfold ReadFile.Positive at postRead
                simp only [hM, ite_false, childRead.count, BitVec.sub_self, BitVec.sub_zero] at postRead
                obtain ⟨_, eqF⟩ := (postRead.2.1 ▸ ReadLine.filledFrame reader uRet tRet.external (word uRet 0 + ReadLine.buffer) out.saved.sp).eq
                simp [KernelData.pipe?, eqF]
              exact hO4.trans (out.afterSink.trans (by simp [KernelData.pipe?, hP3, hP2, hP1]))
            have hViewAll : Memory.space outU.store = Memory.space m := by simp [Memory.space, hSpAll]
            exact (stdioInv_of_fgetsKept p stdio hFbkAll hDstB.1 hViewAll
              (by simpa [storeU] using stdio4.pipes) hSinkEq (storeU ▸ stdio4.staticIn)
              (by simpa [storeU] using stdio4.input)).2
          have hPopU := Fgets.hardwareReturn outU (Guide.readFrames site st) (child.ret ▸ abiU.1)
          have hCont := hByte [(before, .reply answers)] outU byte hHist hHeadRem hValU hDfAll
            frameU regsU posU leftU (pipeInputWindow_of_ext rfl winU)
            (storeU ▸ p4) (by simpa [storeU] using stdio4) (storeU ▸ task4) hSpentEq
            (storeU ▸ sent4) hFbkAll hDbkAll hSpAll hFsAll
          rw [← hObsEq] at hCont
          obtain ⟨kU, wU, bndU, stepsU, lastU⟩ := runU.under rfl (Fgets.frames (Guide.readFrames site st))
          have segU : CallsSegment L l.tid obs Q (8 + bByte) (acc ++ obs before (.reply answers))
              (Uflow.block 3 Img.Fn.__uflow.b3 oRead.values oRead.store (Fgets.frames (Guide.readFrames site st))) :=
            (CallsInvariant.steps (fun h => h "__uflow" _ 3 _ Uflow.lookup___uflow rfl)
              (stepsU.trans (.succ (lastU.trans hPopU) (.zero _))) hCont).mono (by omega)
          obtain ⟨kR, wR, bndR, stepsR, lastR⟩ := runRead.under rfl (Uflow.frames (Fgets.frames (Guide.readFrames site st)))
          refine (CallsInvariant.steps (fun h => h "__stdio_read" _ 10 _ (ReadRequest.syscallSite true).func rfl)
            (stepsR.trans (.succ (lastR.trans hPopRead) (.zero _))) segU).mono (by omega)
        · -- Non-positive read (`value ≤ 0`): returns `NULL` from `fgets`
          have hRaw : value = 0 ∨ (-4095 ≤ value ∧ value < 0) := by
            rcases out.range with hP | hR
            · exact (hPosVal hP).elim
            · exact hR
          obtain ⟨oRead, runRead, abiRead, zeroRead⟩ :=
            Prompt.scalarNonpositiveReturn out.copy out.buffers hExpPrior hPhPrior out.beforeCurrent
              rInput rLayout rScratch hReadRet out.saved out.result hRaw
          have hAway : ∀ off ∈ [8, 16], ∀ w ∈ ReadReply.activeRanges true uRet tRet.external ++ [(word reader.args 7, 4)],
              Apart tRet.external (stdin + BitVec.ofNat 64 off) 8 w.1 w.2 := by
            intro off hoff w hw
            have hOffVal : off = 8 ∨ off = 16 := by simp at hoff; exact hoff
            have hOffHi : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by
              rcases hOffVal with rfl | rfl <;> decide
            have hOffErr : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ (0x4180ac : Ptr).toNat := by
              rcases hOffVal with rfl | rfl <;> decide
            have hOffIn4 : stdin.toNat + 4 ≤ (stdin + BitVec.ofNat 64 off).toNat := by
              rcases hOffVal with rfl | rfl <;> decide
            have pT := p3.afterScalarRead out (fun u hu => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hu
              have hq := q.1.isLt
              have eq : StackWords.slot reader q.1 = (mainBase entry + 968) - BitVec.ofNat 64 (3472 + 8 * q.1.val) := by
                unfold StackWords.slot; rw [childRead.stack, hSlot32Eq, bv_sub_sub_f]
              have sf := p3.belowChatSp_facts (w := (StackWords.slot reader q.1, 8)) (k := 3472 + 8 * q.1.val) (by omega) (by omega) (by dsimp only; omega) eq
              exact ⟨sf.1, sf.2.1, sf.2.2.1⟩)
            have hLinkEq : word uRet 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3536 := by
              rw [out.saved.sp, childRead.stack, hSlot32Eq]; change _ - BitVec.ofNat 64 56 - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_f, bv_sub_sub_f]
            have hLinkNat : (word uRet 4 - 8).toNat = (mainBase entry + 968).toNat - 3536 := by rw [hLinkEq]; exact pT.window.at_ (by decide : 3536 ≤ 32712)
            have hLink16Nat : (word uRet 4 - 8 - 16).toNat = (mainBase entry + 968).toNat - 3552 := by
              rw [hLinkEq]; change (_ - BitVec.ofNat 64 16).toNat = _; rw [bv_sub_sub_f]; exact pT.window.at_ (by decide : 3552 ≤ 32712)
            have hLink32Nat : (word uRet 4 - 8 - 32).toNat = (mainBase entry + 968).toNat - 3568 := by
              rw [hLinkEq]; change (_ - BitVec.ofNat 64 32).toNat = _; rw [bv_sub_sub_f]; exact pT.window.at_ (by decide : 3568 ≤ 32712)
            have hFsU : word uRet 53 = 0x418078 := (congrArg Prod.fst out.saved.controls).trans hReadFs
            have hErrnoU : Musl.errnoSlot (ReadReply.spilled true uRet tRet.external) (word uRet 53) = 0x4180ac := by
              have kSp : KeptBytes tRet.external (ReadReply.spilled true uRet tRet.external) [(word uRet 4 - 8, 8)] := KeptBytes.store ..
              have hLoadFs : memLoad (ReadReply.spilled true uRet tRet.external) 0x418078 64 = memLoad tRet.external 0x418078 64 := by
                apply kSp.load (by decide); intro z hz; obtain rfl := List.mem_singleton.mp hz
                have hFsHi : (0x418078 : Ptr).toNat + 8 ≤ 0x419000 := by decide
                exact pT.window.injective.apart (by decide) (by dsimp only; omega) (.inl (Nat.le_trans hFsHi (by dsimp only; omega)))
              unfold Musl.errnoSlot; rw [hFsU, hLoadFs, pT.errno.2.1]; decide
            rcases List.mem_append.mp hw with hA | hIn
            · unfold ReadReply.activeRanges at hA
              split at hA
              · unfold ReadReply.normalizerRanges at hA; rw [hErrnoU] at hA
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
                rcases hA with rfl | rfl | rfl | rfl
                · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inl (Nat.le_trans hOffHi (by dsimp only; omega)))
                · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inl (Nat.le_trans hOffHi (by dsimp only; omega)))
                · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inl (Nat.le_trans hOffHi (by dsimp only; omega)))
                · exact pT.window.injective.apart (by omega) (by decide) (.inl (by dsimp only; omega))
              · obtain rfl := List.mem_singleton.mp hA
                exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inl (Nat.le_trans hOffHi (by dsimp only; omega)))
            · obtain rfl := List.mem_singleton.mp hIn
              rw [hReadFile]
              exact pT.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
          have hWinFail : PipeInputWindow l { tRet with external := oRead.store } rem :=
            hBeforePB ▸ Prompt.windowAfterScalarFailure out.copy out.buffers hExpPrior hPhPrior out.beforeCurrent
              out.queue (by rcases hRaw with h0 | hE <;> omega) rInput rLayout hReadFile hDrained3 zeroRead hAway
          obtain ⟨p4, stdio4, task4, fbk4, sent4, retFrame4, hNoEof4, sp4, fs4⟩ :=
            afterScalarFailure_state g p3 stdio3 sent3 child.sp hInnerSavedAtReader childRead
              childRead.stack hReadFile hReadFs hDrained3 out hRaw zeroRead abiRead hSplit hWinFail
          obtain ⟨hPopRead, outU, runU, abiU, valU, storeU, winU⟩ :=
            Prompt.uflowScalarReturn childRead abiRead hReadRetPC
              (Fgets.frames (Guide.readFrames site st)) retFrame4 (by simp [zeroRead.1]) hWinFail
          have hEofVal : word outU.values 0 = 0xffffffff := by simpa [zeroRead.1] using valU
          have hFbkAll : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m outU.store :=
            storeU ▸ hFbkToReader.trans fbk4
          have hSpAll : outU.store.currentSpace? = m.currentSpace? :=
            (congrArg KernelData.currentSpace? storeU).trans (sp4.trans hSpToReader)
          have hFsAll : outU.store.fileSystem = m.fileSystem :=
            (congrArg KernelData.fileSystem storeU).trans (fs4.trans hFsToReader)
          have hViewU : Memory.space outU.store = Memory.space inner.mem := by
            have h1 : outU.store.currentSpace? = inner.mem.currentSpace? :=
              (congrArg KernelData.currentSpace? storeU).trans (sp4.trans (sp3.trans sp2))
            simp [Memory.space, h1]
          have hLoadSaved : ∀ i : Fgets.Slot, i.val ≤ 6 →
              memLoad outU.store (StackWords.slot c i) 64 = memLoad m (StackWords.slot c i) 64 := by
            intro i hi
            have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
              rw [g.slot_eq i]; exact p.window.at_ (by omega)
            have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
              rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
            have := g.hDstHi
            exact hFbkAll.loadAboveOutsideDest p hSpB.2.1 (by omega) (by change _ + 8 ≤ _; omega) (.inl (by omega))
          obtain ⟨frameU, regsU, posU, _⟩ := child.restore hFrame abiU hViewU hLoadSaved
          obtain ⟨outF, runF, abiF, nullF, storeF⟩ := fgetsNullAt frameU regsU posU hFit hEofVal
            ((storeU ▸ stdio4.staticIn).readable.sub (Nat.le_refl _) (by decide))
            (fun _ => storeU ▸ hNoEof4 (hBeforePB.symm ▸ hNe))
          have hDfReadRet : oRead.values[22] = uRet[22] :=
            Musl.Stdio.Direction.within (f := "__stdio_read") (b := 10) (by decide)
              (by rw [Thread.enter_of_func (ReadRequest.syscallSite true).func]; rfl) runRead
          have hDfU : outU.values[22] = oRead.values[22] :=
            Musl.Stdio.Direction.within (f := "__uflow") (b := 3) (by decide)
              (by rw [Thread.enter_of_func Uflow.lookup___uflow]; rfl) runU
          have hDfF : outF.values[22] = outU.values[22] :=
            Musl.Stdio.Direction.within (f := "fgets") (b := 29) (by decide)
              (by rw [Thread.enter_of_func Fgets.lookup]; rfl) runF
          have hDfAll : outF.values[22] = v[22] :=
            hDfF.trans (hDfU.trans (hDfReadRet.trans (out.df.trans (hDfRead.trans hDfInner))))
          have hStoreEq : outF.store = oRead.store := storeF.trans storeU
          have hSpentEq : Loop.pipeSpent l outF.store = Loop.pipeSpent l m := by
            have hSinkEq : outF.store.pipe? l.ports.sink = m.pipe? l.ports.sink := by
              rw [hStoreEq]
              obtain ⟨_, eq1⟩ := kPush10.eq
              obtain ⟨_, eq2⟩ := afterT.frame.eq
              obtain ⟨_, eq3⟩ := kLink32.eq
              obtain ⟨_, eq4⟩ := zeroRead.2.2.1.eq
              exact (show oRead.store.pipe? l.ports.sink = tRet.external.pipe? l.ports.sink by simp [KernelData.pipe?, eq4]).trans
                (out.afterSink.trans (by simp [KernelData.pipe?, eq3, eq2, eq1]))
            have hViewAll : Memory.space outF.store = Memory.space m := by
              simp [Memory.space, storeF, hSpAll]
            exact (stdioInv_of_fgetsKept p stdio (storeF ▸ hFbkAll) hDstB.1 hViewAll
              (by simpa [hStoreEq] using stdio4.pipes) hSinkEq (hStoreEq ▸ stdio4.staticIn)
              (by simpa [hStoreEq] using stdio4.input)).2
          have hWinOut : PipeInputWindow l { l.initial with external := outF.store } rem :=
            pipeInputWindow_of_ext hStoreEq hWinFail
          obtain ⟨consumed, hRes⟩ := Guide.PipeReadResult.nullAfterPrefix (phase := phase) (p := Fgets.dest c)
            (before := { l.initial with external := c.mem }) (after := { l.initial with external := outF.store })
            (pipeInputWindow_of_ext rfl gw.entryWindow) hSplit hWinOut nullF
          have hPopU := Fgets.hardwareReturn outU (Guide.readFrames site st) (child.ret ▸ abiU.1)
          have hPopF := Guide.LineCall.resume gw.args abiF st
          have hCont := hNull [(before, .reply answers)] outF consumed hHist abiF hDfAll hRes
            (hStoreEq ▸ p4) (by simpa [hStoreEq] using stdio4) (hStoreEq ▸ task4) hSpentEq
            (hStoreEq ▸ sent4) (storeF ▸ hFbkAll) (by rw [storeF]; exact hSpAll) (by rw [storeF]; exact hFsAll)
          rw [← hObsEq] at hCont
          obtain ⟨kF, wF, bndF, stepsF, lastF⟩ := runF.under rfl (Guide.readFrames site st)
          have segF : CallsSegment L l.tid obs Q (19 + bNull) (acc ++ obs before (.reply answers))
              (Fgets.block 29 Img.Fn.fgets.b29 outU.values outU.store (Guide.readFrames site st)) :=
            (CallsInvariant.steps (fun h => h "fgets" _ 29 _ Fgets.lookup rfl)
              (stepsF.trans (.succ (lastF.trans hPopF) (.zero _))) hCont).mono (by omega)
          obtain ⟨kU, wU, bndU, stepsU, lastU⟩ := runU.under rfl (Fgets.frames (Guide.readFrames site st))
          have segU : CallsSegment L l.tid obs Q (8 + (19 + bNull)) (acc ++ obs before (.reply answers))
              (Uflow.block 3 Img.Fn.__uflow.b3 oRead.values oRead.store (Fgets.frames (Guide.readFrames site st))) :=
            (CallsInvariant.steps (fun h => h "__uflow" _ 3 _ Uflow.lookup___uflow rfl)
              (stepsU.trans (.succ (lastU.trans hPopU) (.zero _))) segF).mono (by omega)
          obtain ⟨kR, wR, bndR, stepsR, lastR⟩ := runRead.under rfl (Uflow.frames (Fgets.frames (Guide.readFrames site st)))
          refine (CallsInvariant.steps (fun h => h "__stdio_read" _ 10 _ (ReadRequest.syscallSite true).func rfl)
            (stepsR.trans (.succ (lastR.trans hPopRead) (.zero _))) segU).mono (by omega)
      exact hSite.mono (by omega))
  cases Option.some.inj (hEntUflow'.symm.trans hEntUflow)
  exact (CallsInvariant.steps (fun h => h "fgets" _ 28 _ Fgets.lookup rfl) pathCall hSegUflow).mono (by omega)

set_option maxHeartbeats 1200000 in
/-- Handle the empty remaining input case (`phase.remaining l = []`) from `block 17`
    at `filled = 0` in `≤ 160` steps. -/
theorem pipeReadEmpty {l entry H c dstOff site m0 v0 st u0} {phase : ChatInputPhase} {v m}
    {K : Knows} (L : Lifting Img.image K)
    {α : Type} (obs : KernelState → Decision → List α)
    {Q : List α → Thread KernelData → Prop} {acc : List α} {b : Nat}
    (g : FgetsGeom entry c dstOff)
    (gw : Guide.PipeGateway l (FileHeap.owns H) (phase.remaining l) site { l.initial with external := m0 } v0 st c u0)
    (hEmpty : phase.remaining l = [])
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (task : CallsTaskEntry m l.tid)
    (hFrame : Fgets.ExitFrame c m)
    (hRegs : Fgets.Registers c v)
    (hPos : word v 12 = Fgets.dest c)
    (hLeft : word v 15 = 511)
    (hWin : PipeInputWindow l { l.initial with external := m } [])
    (hSent : Prompt.Sentinel m (Fgets.dest c))
    (hCont : ∀ rs (out : CFG.Output Value KernelData Reg.count) nextPhase,
      Public.history.holds rs → c.Returns out → out.values[22] = v[22] →
      Guide.PipeReadResult l { l.initial with external := c.mem } { l.initial with external := out.store }
        (Fgets.dest c) (word out.values 0) (phase.remaining l) nextPhase →
      ChatPersistent l entry out.store →
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := out.store } →
      CallsTaskEntry out.store l.tid →
      Loop.pipeSpent l out.store = Loop.pipeSpent l m →
      Prompt.Sentinel out.store (Fgets.dest c) →
      FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m out.store →
      out.store.currentSpace? = m.currentSpace? →
      out.store.fileSystem = m.fileSystem →
      CallsSegment L l.tid obs Q b (acc ++ callsObserved obs rs)
        (Guide.LineCall.result site out.values out.store st)) :
    CallsSegment L l.tid obs Q (160 + b) acc
      (Fgets.block 17 Img.Fn.fgets.b17 v m (Guide.readFrames site st)) := by
  have hSpB := g.sp48_bounds p; have hDstB := g.dest_bounds p
  have hSb := p.layout.stackBase; have hHi := p.window.high
  obtain ⟨hDrained, hPipeEmpty⟩ := PipeInputWindow.drained hWin
  have hPos0 : word v 12 = Fgets.dest c + BitVec.ofNat 64 0 := by simpa using hPos
  have hLeft0 : word v 15 = BitVec.ofNat 64 (511 - 0) := by simpa using hLeft
  obtain ⟨w28, ⟨j17, hj17, path17⟩, regs28, pos28, left28, df28⟩ :=
    fgetsEmptyToB28 (stdio.staticIn.readable.sub (by decide) (by decide))
      (stdio.staticIn.readable.sub (by decide) (by decide)) hDrained hRegs hPos0 hLeft0
  have w10 : Writable Img.code m (StackWords.slot c (10 : Fgets.Slot)) 8 := by
    rw [g.slot_eq (10 : Fgets.Slot)]; exact p.window.writeAt (by decide) (by decide)
  obtain ⟨inner, uEntry, child, hEntUflow, ⟨j28, hj28, path28⟩, hDfInner⟩ :=
    fgetsCallUflow w10 regs28 pos28 left28
  have kPush10 : KeptBytes m inner.mem [(StackWords.slot c (10 : Fgets.Slot), 8)] :=
    child.mem ▸ KeptBytes.store ..
  obtain ⟨p1, stdio1, task1, fbk1, _, sent1, win1, h8_1, h16_1, _, sp1, fs1⟩ :=
    afterLowStackPush (phase := phase) g p stdio task hSent (lost := []) (suffix := []) (by simp [hEmpty]) hWin
      (k := 3440) (by decide) (by decide) (g.slot_eq (10 : Fgets.Slot)) kPush10
  have hPipe1 : Spec.Llama2c.pipeBytes { l.initial with external := inner.mem } l.ports.source = [] :=
    pipeBytes_of_drained_win (by rw [h8_1, h16_1, hDrained]) win1
  have hUflowRoom : Uflow.Room inner stdin := fgetsUflowRoom g p1 stdio1.staticIn child.sp
  have hInnerRet : inner.Returnable :=
    ⟨by rw [child.sp, g.slot_eq (10 : Fgets.Slot)]; exact p1.window.readAt (by decide) (by decide),
     by rw [child.ret]; decide⟩
  have hInnerFs : word inner.args 53 = 0x418078 := (congrArg Prod.fst child.ctrl).trans g.hFs
  have hRunUflow : CallsSegment L l.tid obs Q (150 + b) acc uEntry := by
    by_cases hLive : memLoad inner.mem stdin 32 &&& (16 : BitVec 32) = 0
    · obtain ⟨tUflow, hEntUflow', hSeg⟩ := uflowLiveSegment (K := K) (L := L) (obs := obs) (Q := Q)
        (acc := acc) (b := 84 + b) (Fgets.frames (Guide.readFrames site st))
        hInnerRet hUflowRoom child.file stdio1.staticIn hLive
        (fun wT mT afterT _ reader uRead childRead hDfRead hEntRead => by
          obtain ⟨p2, stdio2, task2, fbk2, _, sent2, win2, h8_2, h16_2, _, sp2, fs2⟩ :=
            afterToread_state (phase := phase) g p1 stdio1 task1 sent1 child.sp child.file hUflowRoom
              (lost := []) (suffix := []) (by simp [hEmpty]) hPipe1 afterT
          have kLink32 : KeptBytes mT reader.mem [(Uflow.slot inner 32, 8)] :=
            childRead.memory ▸ KeptBytes.store ..
          have hSp10 : inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3440 :=
            child.sp.trans (g.slot_eq (10 : Fgets.Slot))
          have hSlot32Eq : Uflow.slot inner 32 = (mainBase entry + 968) - BitVec.ofNat 64 3472 := by
            unfold Uflow.slot; rw [hSp10, bv_sub_sub_f]
          obtain ⟨p3, stdio3, task3, fbk3, _, sent3, win3, h8_3, h16_3, _, sp3, fs3⟩ :=
            afterLowStackPush (phase := phase) g p2 stdio2 task2 sent2 (lost := []) (suffix := []) (by simp [hEmpty]) win2
              (k := 3472) (by decide) (by decide) hSlot32Eq kLink32
          have hDrained3 : field reader.mem stdin 8 64 = field reader.mem stdin 16 64 := by
            rw [h8_3, h16_3, h8_2, h16_2]
          have hPipe3 : Spec.Llama2c.pipeBytes { l.initial with external := reader.mem } l.ports.source = [] :=
            pipeBytes_of_drained_win hDrained3 win3
          have hReadFile : word reader.args 7 = stdin := childRead.file.trans child.file
          have hReadFs : word reader.args 53 = 0x418078 := (congrArg Prod.fst childRead.control).trans hInnerFs
          obtain ⟨rInput, rLayout, rScratch⟩ :=
            fgetsReadRooms g p3 stdio3.staticIn child.sp hReadFile childRead.dest childRead.count childRead.stack hReadFs
          have hReadRetPC : reader.ret = Uflow.readPC := by
            change memLoad reader.mem reader.rsp 64 = Uflow.readPC
            rw [childRead.stack, childRead.memory]
            exact memLoad_memStore_kernel Img.code mT _ (by decide) (by decide) _
              (afterT.frame.writable (hUflowRoom.write 32 (by decide) (by decide)))
          have hReadRet : reader.Returnable :=
            ⟨by rw [childRead.stack, hSlot32Eq]; exact p3.window.readAt (by decide) (by decide),
             by rw [hReadRetPC]; decide⟩
          have hInnerSavedAtReader : memLoad reader.mem (Uflow.slot inner 8) 64 = word inner.args 3 ∧
              memLoad reader.mem inner.rsp 64 = inner.ret ∧ inner.ret.toNat < Memory.userLimit := by
            have hEq8 : memLoad reader.mem (Uflow.slot inner 8) 64 = memLoad mT (Uflow.slot inner 8) 64 := by
              apply kLink32.load (by
                have eq8 : Uflow.slot inner 8 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := by
                  unfold Uflow.slot; rw [hSp10, bv_sub_sub_f]
                rw [eq8, p2.window.at_ (by decide : 3448 ≤ 32712)]; omega)
              intro w hw; obtain rfl := List.mem_singleton.mp hw
              exact Apart.of_space' afterT.frame.space (hUflowRoom.separate 8 (by decide) 32 (by decide) (by decide))
            have hEq0 : memLoad reader.mem inner.rsp 64 = memLoad mT inner.rsp 64 := by
              apply kLink32.load (by rw [hSp10, p2.window.at_ (by decide : 3440 ≤ 32712)]; omega)
              intro w hw; obtain rfl := List.mem_singleton.mp hw
              have h0 : Uflow.slot inner 0 = inner.rsp := by simp [Uflow.slot]
              rw [← h0]; exact Apart.of_space' afterT.frame.space (hUflowRoom.separate 0 (by decide) 32 (by decide) (by decide))
            exact ⟨hEq8.trans afterT.savedRbx, hEq0.trans afterT.returnWord, hInnerRet.2⟩
          have hFbkToReader : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m reader.mem :=
            (fbk1.trans fbk2).trans fbk3
          have hSpToReader : reader.mem.currentSpace? = m.currentSpace? := sp3.trans (sp2.trans sp1)
          have hFsToReader : reader.mem.fileSystem = m.fileSystem := fs3.trans (fs2.trans fs1)
          have hReadEnv : Prompt.ScalarReadEnv l reader := p3.scalarReadEnv stdio3 task3.current hReadFile
          have hSite : CallsSegment L l.tid obs Q (22 + ((60 + b) + 2)) acc uRead := by
            apply Public.scalarSiteSegment childRead (Uflow.frames (Fgets.frames (Guide.readFrames site st))) hEntRead rInput
            intro wK regsK hStepK hReqK
            apply Prompt.scalarReadSyscall (Uflow.frames (Fgets.frames (Guide.readFrames site st)))
              hReadEnv rInput hStepK hReqK
            intro before answers uRet tRet eS rPipe qPipe copied value out
            have hHist : Public.history.holds [(before, .reply answers)] :=
          fun _ hr => by obtain rfl := List.mem_singleton.mp hr; exact out.rule
            have hObsEq : acc ++ obs before (.reply answers) = acc ++ callsObserved obs [(before, .reply answers)] := by
              simp [callsObserved]
            have hBeforeEmpty : Spec.Llama2c.pipeBytes before l.ports.source = [] := by
              have : Spec.Llama2c.pipeBytes before l.ports.source =
                  Spec.Llama2c.pipeBytes { l.initial with external := reader.mem } l.ports.source := by
                simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, out.beforePipes]
              exact this.trans hPipe3
            have hNotPos : ¬ (0 < value) := by
              intro hP
              have hOff := out.copy.offered; rw [out.buffers] at hOff
              simp only [LinuxUser.Pipe.peek, List.length_take, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hOff
              have hQ : qPipe.buffers.flatMap (·.bytes) = [] := by
                have := out.copy.queue; simpa [Spec.Llama2c.pipeBytes, this] using hBeforeEmpty
              rw [hQ] at hOff; simp at hOff
              have := out.copy.reported_le_copied; omega
            have hRaw : value = 0 ∨ (-4095 ≤ value ∧ value < 0) := by
              rcases out.range with hP | hR
              · exact (hNotPos hP).elim
              · exact hR
            obtain ⟨prior, hExpPrior, hPhPrior⟩ := out.entered
            obtain ⟨oRead, runRead, abiRead, zeroRead⟩ :=
              Prompt.scalarNonpositiveReturn out.copy out.buffers hExpPrior hPhPrior out.beforeCurrent
                rInput rLayout rScratch hReadRet out.saved out.result hRaw
            have hAway : ∀ off ∈ [8, 16], ∀ w ∈ ReadReply.activeRanges true uRet tRet.external ++ [(word reader.args 7, 4)],
                Apart tRet.external (stdin + BitVec.ofNat 64 off) 8 w.1 w.2 := by
              intro off hoff w hw
              have hOffVal : off = 8 ∨ off = 16 := by simp at hoff; exact hoff
              have hOffHi : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases hOffVal with rfl | rfl <;> decide
              have hOffErr : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ (0x4180ac : Ptr).toNat := by rcases hOffVal with rfl | rfl <;> decide
              have hOffIn4 : stdin.toNat + 4 ≤ (stdin + BitVec.ofNat 64 off).toNat := by rcases hOffVal with rfl | rfl <;> decide
              have pT := p3.afterScalarRead out (fun u hu => by
                obtain ⟨q, _, rfl⟩ := List.mem_map.mp hu
                have hq := q.1.isLt
                have eq : StackWords.slot reader q.1 = (mainBase entry + 968) - BitVec.ofNat 64 (3472 + 8 * q.1.val) := by
                  unfold StackWords.slot; rw [childRead.stack, hSlot32Eq, bv_sub_sub_f]
                have sf := p3.belowChatSp_facts (w := (StackWords.slot reader q.1, 8)) (k := 3472 + 8 * q.1.val) (by omega) (by omega) (by dsimp only; omega) eq
                exact ⟨sf.1, sf.2.1, sf.2.2.1⟩)
              have hLinkEq : word uRet 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3536 := by
                rw [out.saved.sp, childRead.stack, hSlot32Eq]; change _ - BitVec.ofNat 64 56 - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_f, bv_sub_sub_f]
              have hLinkNat : (word uRet 4 - 8).toNat = (mainBase entry + 968).toNat - 3536 := by rw [hLinkEq]; exact pT.window.at_ (by decide : 3536 ≤ 32712)
              have hLink16Nat : (word uRet 4 - 8 - 16).toNat = (mainBase entry + 968).toNat - 3552 := by
                rw [hLinkEq]; change (_ - BitVec.ofNat 64 16).toNat = _; rw [bv_sub_sub_f]; exact pT.window.at_ (by decide : 3552 ≤ 32712)
              have hLink32Nat : (word uRet 4 - 8 - 32).toNat = (mainBase entry + 968).toNat - 3568 := by
                rw [hLinkEq]; change (_ - BitVec.ofNat 64 32).toNat = _; rw [bv_sub_sub_f]; exact pT.window.at_ (by decide : 3568 ≤ 32712)
              have hFsU : word uRet 53 = 0x418078 := (congrArg Prod.fst out.saved.controls).trans hReadFs
              have hErrnoU : Musl.errnoSlot (ReadReply.spilled true uRet tRet.external) (word uRet 53) = 0x4180ac := by
                have kSp : KeptBytes tRet.external (ReadReply.spilled true uRet tRet.external) [(word uRet 4 - 8, 8)] := KeptBytes.store ..
                have hLoadFs : memLoad (ReadReply.spilled true uRet tRet.external) 0x418078 64 = memLoad tRet.external 0x418078 64 := by
                  apply kSp.load (by decide); intro z hz; obtain rfl := List.mem_singleton.mp hz
                  have hFsHi : (0x418078 : Ptr).toNat + 8 ≤ 0x419000 := by decide
                  exact pT.window.injective.apart (by decide) (by dsimp only; omega) (.inl (Nat.le_trans hFsHi (by dsimp only; omega)))
                unfold Musl.errnoSlot; rw [hFsU, hLoadFs, pT.errno.2.1]; decide
              rcases List.mem_append.mp hw with hA | hIn
              · unfold ReadReply.activeRanges at hA
                split at hA
                · unfold ReadReply.normalizerRanges at hA; rw [hErrnoU] at hA
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
                  rcases hA with rfl | rfl | rfl | rfl
                  · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inl (Nat.le_trans hOffHi (by dsimp only; omega)))
                  · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inl (Nat.le_trans hOffHi (by dsimp only; omega)))
                  · exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inl (Nat.le_trans hOffHi (by dsimp only; omega)))
                  · exact pT.window.injective.apart (by omega) (by decide) (.inl (by dsimp only; omega))
                · obtain rfl := List.mem_singleton.mp hA
                  exact pT.window.injective.apart (by omega) (by dsimp only; omega) (.inl (Nat.le_trans hOffHi (by dsimp only; omega)))
              · obtain rfl := List.mem_singleton.mp hIn
                rw [hReadFile]
                exact pT.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
            have hWinFail : PipeInputWindow l { tRet with external := oRead.store } [] :=
              hBeforeEmpty ▸ Prompt.windowAfterScalarFailure out.copy out.buffers hExpPrior hPhPrior out.beforeCurrent
                out.queue (by rcases hRaw with h0 | hE <;> omega) rInput rLayout hReadFile hDrained3 zeroRead hAway
            obtain ⟨p4, stdio4, task4, fbk4, sent4, retFrame4, _, sp4, fs4⟩ :=
              afterScalarFailure_state (phase := phase) g p3 stdio3 sent3 child.sp hInnerSavedAtReader childRead
                childRead.stack hReadFile hReadFs hDrained3 out hRaw zeroRead abiRead (lost := []) (suffix := []) (by simp [hEmpty]) hWinFail
            obtain ⟨hPopRead, outU, runU, abiU, valU, storeU, _⟩ :=
              Prompt.uflowScalarReturn childRead abiRead hReadRetPC
                (Fgets.frames (Guide.readFrames site st)) retFrame4 (by simp [zeroRead.1]) hWinFail
            have hEofVal : word outU.values 0 = 0xffffffff := by simpa [zeroRead.1] using valU
            have hFbkAll : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m outU.store :=
              storeU ▸ hFbkToReader.trans fbk4
            have hSpAll : outU.store.currentSpace? = m.currentSpace? :=
              (congrArg KernelData.currentSpace? storeU).trans (sp4.trans hSpToReader)
            have hFsAll : outU.store.fileSystem = m.fileSystem :=
              (congrArg KernelData.fileSystem storeU).trans (fs4.trans hFsToReader)
            have hViewU : Memory.space outU.store = Memory.space inner.mem := by
              have h1 : outU.store.currentSpace? = inner.mem.currentSpace? :=
                (congrArg KernelData.currentSpace? storeU).trans (sp4.trans (sp3.trans sp2))
              simp [Memory.space, h1]
            have hLoadSaved : ∀ i : Fgets.Slot, i.val ≤ 6 →
                memLoad outU.store (StackWords.slot c i) 64 = memLoad m (StackWords.slot c i) 64 := by
              intro i hi
              have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
                rw [g.slot_eq i]; exact p.window.at_ (by omega)
              have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
                rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
              have := g.hDstHi
              exact hFbkAll.loadAboveOutsideDest p hSpB.2.1 (by omega) (by change _ + 8 ≤ _; omega) (.inl (by omega))
            obtain ⟨frameU, regsU, posU, _⟩ := child.restore hFrame abiU hViewU hLoadSaved
            obtain ⟨outF, runF, abiF, nullF, storeF⟩ := fgetsNullAt frameU regsU posU (by decide) hEofVal
              ((storeU ▸ stdio4.staticIn).readable.sub (Nat.le_refl _) (by decide)) (fun h => (Nat.lt_irrefl 0 h).elim)
            have hDfReadRet : oRead.values[22] = uRet[22] :=
              Musl.Stdio.Direction.within (f := "__stdio_read") (b := 10) (by decide)
                (by rw [Thread.enter_of_func (ReadRequest.syscallSite true).func]; rfl) runRead
            have hDfU : outU.values[22] = oRead.values[22] :=
              Musl.Stdio.Direction.within (f := "__uflow") (b := 3) (by decide)
                (by rw [Thread.enter_of_func Uflow.lookup___uflow]; rfl) runU
            have hDfF : outF.values[22] = outU.values[22] :=
              Musl.Stdio.Direction.within (f := "fgets") (b := 29) (by decide)
                (by rw [Thread.enter_of_func Fgets.lookup]; rfl) runF
            have hDfAll : outF.values[22] = v[22] :=
              hDfF.trans (hDfU.trans (hDfReadRet.trans (out.df.trans (hDfRead.trans (hDfInner.trans df28)))))
            have hStoreEq : outF.store = oRead.store := storeF.trans storeU
            have hSpentEq : Loop.pipeSpent l outF.store = Loop.pipeSpent l m := by
              have hSinkEq : outF.store.pipe? l.ports.sink = m.pipe? l.ports.sink := by
                rw [hStoreEq]
                obtain ⟨_, eq1⟩ := kPush10.eq; obtain ⟨_, eq2⟩ := afterT.frame.eq
                obtain ⟨_, eq3⟩ := kLink32.eq; obtain ⟨_, eq4⟩ := zeroRead.2.2.1.eq
                exact (show oRead.store.pipe? l.ports.sink = tRet.external.pipe? l.ports.sink by simp [KernelData.pipe?, eq4]).trans
                  (out.afterSink.trans (by simp [KernelData.pipe?, eq3, eq2, eq1]))
              have hViewAll : Memory.space outF.store = Memory.space m := by simp [Memory.space, storeF, hSpAll]
              exact (stdioInv_of_fgetsKept p stdio (storeF ▸ hFbkAll) hDstB.1 hViewAll
                (by simpa [hStoreEq] using stdio4.pipes) hSinkEq (hStoreEq ▸ stdio4.staticIn)
                (by simpa [hStoreEq] using stdio4.input)).2
            have hWinOut : ChatInputAt l { l.initial with external := outF.store } phase := by
              unfold ChatInputAt; rw [hEmpty]
              exact pipeInputWindow_of_ext hStoreEq hWinFail
            obtain ⟨consumed, hRes⟩ := Guide.PipeReadResult.nullAtVisit (phase := phase) (p := Fgets.dest c)
              (before := { l.initial with external := c.mem }) (after := { l.initial with external := outF.store })
              (pipeInputWindow_of_ext rfl gw.entryWindow) hWinOut nullF
            have hPopU := Fgets.hardwareReturn outU (Guide.readFrames site st) (child.ret ▸ abiU.1)
            have hPopF := Guide.LineCall.resume gw.args abiF st
            have hResCont := hCont [(before, .reply answers)] outF (.readFailed consumed) hHist abiF hDfAll hRes
              (hStoreEq ▸ p4) (by simpa [hStoreEq] using stdio4) (hStoreEq ▸ task4) hSpentEq
              (hStoreEq ▸ sent4) (storeF ▸ hFbkAll) (by rw [storeF]; exact hSpAll) (by rw [storeF]; exact hFsAll)
            rw [← hObsEq] at hResCont
            obtain ⟨kF, wF, bndF, stepsF, lastF⟩ := runF.under rfl (Guide.readFrames site st)
            have segF : CallsSegment L l.tid obs Q (19 + b) (acc ++ obs before (.reply answers))
                (Fgets.block 29 Img.Fn.fgets.b29 outU.values outU.store (Guide.readFrames site st)) :=
              (CallsInvariant.steps (fun h => h "fgets" _ 29 _ Fgets.lookup rfl)
                (stepsF.trans (.succ (lastF.trans hPopF) (.zero _))) hResCont).mono (by omega)
            obtain ⟨kU, wU, bndU, stepsU, lastU⟩ := runU.under rfl (Fgets.frames (Guide.readFrames site st))
            have segU : CallsSegment L l.tid obs Q (8 + (19 + b)) (acc ++ obs before (.reply answers))
                (Uflow.block 3 Img.Fn.__uflow.b3 oRead.values oRead.store (Fgets.frames (Guide.readFrames site st))) :=
              (CallsInvariant.steps (fun h => h "__uflow" _ 3 _ Uflow.lookup___uflow rfl)
                (stepsU.trans (.succ (lastU.trans hPopU) (.zero _))) segF).mono (by omega)
            obtain ⟨kR, wR, bndR, stepsR, lastR⟩ := runRead.under rfl (Uflow.frames (Fgets.frames (Guide.readFrames site st)))
            refine (CallsInvariant.steps (fun h => h "__stdio_read" _ 10 _ (ReadRequest.syscallSite true).func rfl)
              (stepsR.trans (.succ (lastR.trans hPopRead) (.zero _))) segU).mono (by omega)
          exact hSite.mono (by omega))
      cases Option.some.inj (hEntUflow'.symm.trans hEntUflow)
      exact hSeg.mono (by omega)
    · -- Sticky EOF (`flags & 16 ≠ 0`): returns immediately without syscall
      obtain ⟨tUflow, hEntUflow', hSeg⟩ := uflowStickySegment (K := K) (L := L) (obs := obs) (Q := Q)
        (acc := acc) (b := 19 + b) (Fgets.frames (Guide.readFrames site st))
        hInnerRet hUflowRoom child.file stdio1.staticIn hLive
        (fun wT mT afterT outU abiU valU dfU storeU => by
          obtain ⟨p2, stdio2, task2, fbk2, _, sent2, win2, _, _, _, sp2, fs2⟩ :=
            afterToread_state (phase := phase) g p1 stdio1 task1 sent1 child.sp child.file hUflowRoom
              (lost := []) (suffix := []) (by simp [hEmpty]) hPipe1 afterT
          have hFbkAll : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m outU.store :=
            storeU ▸ fbk1.trans fbk2
          have hSpAll : outU.store.currentSpace? = m.currentSpace? :=
            (congrArg KernelData.currentSpace? storeU).trans (sp2.trans sp1)
          have hFsAll : outU.store.fileSystem = m.fileSystem :=
            (congrArg KernelData.fileSystem storeU).trans (fs2.trans fs1)
          have hViewU : Memory.space outU.store = Memory.space inner.mem := by
            have h1 : outU.store.currentSpace? = inner.mem.currentSpace? :=
              (congrArg KernelData.currentSpace? storeU).trans sp2
            simp [Memory.space, h1]
          have hLoadSaved : ∀ i : Fgets.Slot, i.val ≤ 6 →
              memLoad outU.store (StackWords.slot c i) 64 = memLoad m (StackWords.slot c i) 64 := by
            intro i hi
            have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
              rw [g.slot_eq i]; exact p.window.at_ (by omega)
            have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
              rw [g.hDst]; exact p.window.at_ (by have := g.hDstHi; omega)
            have := g.hDstHi
            exact hFbkAll.loadAboveOutsideDest p hSpB.2.1 (by omega) (by change _ + 8 ≤ _; omega) (.inl (by omega))
          obtain ⟨frameU, regsU, posU, _⟩ := child.restore hFrame abiU hViewU hLoadSaved
          obtain ⟨outF, runF, abiF, nullF, storeF⟩ := fgetsNullAt frameU regsU posU (by decide) valU
            ((storeU ▸ stdio2.staticIn).readable.sub (Nat.le_refl _) (by decide)) (fun h => (Nat.lt_irrefl 0 h).elim)
          have hDfF : outF.values[22] = outU.values[22] :=
            Musl.Stdio.Direction.within (f := "fgets") (b := 29) (by decide)
              (by rw [Thread.enter_of_func Fgets.lookup]; rfl) runF
          have hDfAll : outF.values[22] = v[22] :=
            hDfF.trans (dfU.trans (hDfInner.trans df28))
          have hStoreEq : outF.store = mT := storeF.trans storeU
          have hSpentEq : Loop.pipeSpent l outF.store = Loop.pipeSpent l m := by
            have hSinkEq : outF.store.pipe? l.ports.sink = m.pipe? l.ports.sink := by
              rw [hStoreEq]; obtain ⟨_, eq1⟩ := kPush10.eq; obtain ⟨_, eq2⟩ := afterT.frame.eq
              simp [KernelData.pipe?, eq2, eq1]
            have hViewAll : Memory.space outF.store = Memory.space m := by simp [Memory.space, storeF, hSpAll]
            exact (stdioInv_of_fgetsKept p stdio (storeF ▸ hFbkAll) hDstB.1 hViewAll
              (by simpa [hStoreEq] using stdio2.pipes) hSinkEq (hStoreEq ▸ stdio2.staticIn)
              (by simpa [hStoreEq] using stdio2.input)).2
          have hWinOut : ChatInputAt l { l.initial with external := outF.store } phase := by
            unfold ChatInputAt; rw [hEmpty]; simpa only [hStoreEq] using win2
          obtain ⟨consumed, hRes⟩ := Guide.PipeReadResult.nullAtVisit (phase := phase) (p := Fgets.dest c)
            (before := { l.initial with external := c.mem }) (after := { l.initial with external := outF.store })
            (pipeInputWindow_of_ext rfl gw.entryWindow) hWinOut nullF
          have hPopU := Fgets.hardwareReturn outU (Guide.readFrames site st) (child.ret ▸ abiU.1)
          have hPopF := Guide.LineCall.resume gw.args abiF st
          have hResCont := hCont [] outF (.readFailed consumed) Public.history.empty abiF hDfAll hRes
            (hStoreEq ▸ p2) (by simpa [hStoreEq] using stdio2) (hStoreEq ▸ task2) hSpentEq
            (hStoreEq ▸ sent2) (storeF ▸ hFbkAll) (by rw [storeF]; exact hSpAll) (by rw [storeF]; exact hFsAll)
          simp only [callsObserved, List.flatMap_nil, List.append_nil] at hResCont
          obtain ⟨kF, wF, bndF, stepsF, lastF⟩ := runF.under rfl (Guide.readFrames site st)
          have segF : CallsSegment L l.tid obs Q (19 + b) acc
              (Fgets.block 29 Img.Fn.fgets.b29 outU.values outU.store (Guide.readFrames site st)) :=
            (CallsInvariant.steps (fun h => h "fgets" _ 29 _ Fgets.lookup rfl)
              (stepsF.trans (.succ (lastF.trans hPopF) (.zero _))) hResCont).mono (by omega : kF + 1 + b ≤ 19 + b)
          exact ⟨_, hPopU, segF⟩)
      cases Option.some.inj (hEntUflow'.symm.trans hEntUflow)
      exact hSeg.mono (by omega : 39 + (19 + b) ≤ 150 + b)
  have hAt28 : CallsSegment L l.tid obs Q (2 + (150 + b)) acc
      (Fgets.block 28 Img.Fn.fgets.b28 w28 m (Guide.readFrames site st)) :=
    (CallsInvariant.steps (fun h => h "fgets" _ 28 _ Fgets.lookup rfl) path28 hRunUflow).mono (by omega)
  exact (CallsInvariant.steps (fun h => h "fgets" _ 17 _ Fgets.lookup rfl) path17 hAt28).mono (by omega)

set_option maxHeartbeats 4000000 in
/-- Strong-induction main `fgets` read loop for a non-empty LF-terminated line
    `(prefix_ ++ restBody) ++ [10] ++ nextPhase.remaining l` with `filled + restBody.length ≤ 510`. -/
theorem pipeReadLoop {l entry H c dstOff site m0 v0 st u0} {phase nextPhase : ChatInputPhase}
    {K : Knows} (L : Lifting Img.image K)
    {α : Type} (obs : KernelState → Decision → List α)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (g : FgetsGeom entry c dstOff)
    (gw : Guide.PipeGateway l (FileHeap.owns H) (phase.remaining l) site { l.initial with external := m0 } v0 st c u0)
    (k : Nat) :
    ∀ {filled : Nat} {prefix_ restBody : List UInt8} {v m} {acc : List α},
      restBody.length = k →
      (hPrefLen : prefix_.length = filled) →
      filled + restBody.length ≤ 510 →
      phase.remaining l = prefix_ ++ ((restBody ++ [10]) ++ nextPhase.remaining l) →
      (0 : UInt8) ∉ prefix_ ++ restBody →
      (10 : UInt8) ∉ restBody →
      (∀ i (hi : i < filled), memLoad m (Fgets.dest c + BitVec.ofNat 64 i) 8 = (prefix_[i]'(by rw [hPrefLen]; exact hi)).toBitVec) →
      ChatPersistent l entry m →
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m } →
      CallsTaskEntry m l.tid →
      Fgets.ExitFrame c m →
      Fgets.Registers c v →
      word v 12 = Fgets.dest c + BitVec.ofNat 64 filled →
      word v 15 = BitVec.ofNat 64 (511 - filled) →
      (v[22]'(by decide)).get 1 = 0 →
      PipeInputWindow l { l.initial with external := m } ((restBody ++ [10]) ++ nextPhase.remaining l) →
      Prompt.Sentinel m (Fgets.dest c) →
      (∀ rs (out : CFG.Output Value KernelData Reg.count) endPhase,
        Public.history.holds rs → c.Returns out → out.values[22] = v[22] →
        Guide.PipeReadResult l { l.initial with external := c.mem } { l.initial with external := out.store }
          (Fgets.dest c) (word out.values 0) (phase.remaining l) endPhase →
        ChatPersistent l entry out.store →
        PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := out.store } →
        CallsTaskEntry out.store l.tid →
        Loop.pipeSpent l out.store = Loop.pipeSpent l m →
        Prompt.Sentinel out.store (Fgets.dest c) →
        FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m out.store →
        out.store.currentSpace? = m.currentSpace? →
        out.store.fileSystem = m.fileSystem →
        CallsSegment L l.tid obs Q b (acc ++ callsObserved obs rs)
          (Guide.LineCall.result site out.values out.store st)) →
      CallsSegment L l.tid obs Q (250 * k + 160 + b) acc
        (Fgets.block 17 Img.Fn.fgets.b17 v m (Guide.readFrames site st)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro filled prefix_ restBody v m acc hk hPrefLen hFit hSplit hNo0 hNo10 hCopied
      p stdio task hFrame hRegs hPos hLeft hDf hWin hSent hCont
    have hSpB := g.sp48_bounds p; have hDstB := g.dest_bounds p
    have hSb := p.layout.stackBase; have hHi := p.window.high
    have hDLo := g.hDstLo; have hDHi := g.hDstHi
    have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
      rw [g.hDst]; exact p.window.at_ (by omega)
    have hScrEq : Fgets.scratch c = (mainBase entry + 968) - BitVec.ofNat 64 3440 := by
      unfold Fgets.scratch; rw [g.hRsp]; change _ - BitVec.ofNat 64 80 = _; rw [bv_sub_sub_f]
    have hScr8Eq : Fgets.scratch c - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3448 := by
      rw [hScrEq]; change _ - BitVec.ofNat 64 8 = _; rw [bv_sub_sub_f]
    have hScrNat : (Fgets.scratch c).toNat = (mainBase entry + 968).toNat - 3440 := by
      rw [hScrEq]; exact p.window.at_ (by decide : 3440 ≤ 32712)
    have hScr8Nat : (Fgets.scratch c - 8).toNat = (mainBase entry + 968).toNat - 3448 := by
      rw [hScr8Eq]; exact p.window.at_ (by decide : 3448 ≤ 32712)
    -- Shared helper: given a drained `block 28` state at `(filled', prefix', restBody')` with
    -- `restBody'.length ≤ k` and `filled' + restBody'.length ≤ 510`, run `refillAtB28` and
    -- either terminate (`restBody' = []` → `byte = 10`) or store `byte` and recurse (`ih`).
    have runDrained :
        ∀ {filled' : Nat} {prefix' restBody' : List UInt8} {v' m'},
          restBody'.length ≤ k →
          (hPL' : prefix'.length = filled') →
          filled' + restBody'.length ≤ 510 →
          phase.remaining l = prefix' ++ ((restBody' ++ [10]) ++ nextPhase.remaining l) →
          (0 : UInt8) ∉ prefix' ++ restBody' →
          (10 : UInt8) ∉ restBody' →
          (∀ i (hi : i < filled'), memLoad m' (Fgets.dest c + BitVec.ofNat 64 i) 8 = (prefix'[i]'(by rw [hPL']; exact hi)).toBitVec) →
          ChatPersistent l entry m' →
          PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m' } →
          CallsTaskEntry m' l.tid →
          Fgets.ExitFrame c m' →
          Fgets.Registers c v' →
          word v' 12 = Fgets.dest c + BitVec.ofNat 64 filled' →
          word v' 15 = BitVec.ofNat 64 (511 - filled') →
          v'[22] = v[22] →
          field m' stdin 8 64 = field m' stdin 16 64 →
          PipeInputWindow l { l.initial with external := m' } ((restBody' ++ [10]) ++ nextPhase.remaining l) →
          Prompt.Sentinel m' (Fgets.dest c) →
          Loop.pipeSpent l m' = Loop.pipeSpent l m →
          FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m m' →
          m'.currentSpace? = m.currentSpace? →
          m'.fileSystem = m.fileSystem →
          CallsSegment L l.tid obs Q (250 * restBody'.length + 150 + b) acc
            (Fgets.block 28 Img.Fn.fgets.b28 v' m' (Guide.readFrames site st)) := by
      intro filled' prefix' restBody' v' m' hRLe hPL' hFit' hSpl' hNo0' hNo10' hCop'
        p' stdio' task' frame' regs' pos' left' dfEq' dr' win' sent' spentEq' fbk' spEq' fsEq'
      have hSpB' := g.sp48_bounds p'; have hDstB' := g.dest_bounds p'
      have hRemNe : (restBody' ++ [10]) ++ nextPhase.remaining l ≠ [] := by simp
      have hByteBudget : 118 + (if restBody'.length = 0 then 24 + b else 11 + (250 * (restBody'.length - 1) + 160 + b)) ≤
          250 * restBody'.length + 150 + b := by
        split <;> omega
      have hRefill := refillAtB28 (bNull := b)
        (bByte := if restBody'.length = 0 then 24 + b else 11 + (250 * (restBody'.length - 1) + 160 + b))
        L obs g gw (by omega) hSpl' hRemNe p' stdio' task' frame' regs' pos' left' dr' win' sent'
        (fun rs out consumed hHist abiOut dfOut hRes pO stdioO taskO spentO sentO fbkO spO fsO =>
          hCont rs out (.readFailed consumed) hHist abiOut (dfOut.trans dfEq') hRes pO stdioO taskO
            (spentO.trans spentEq') sentO (fbk'.trans fbkO) (spO.trans spEq') (fsO.trans fsEq'))
        (fun rs outU byte hHist hHead hValU dfU frameU regsU posU leftU winU pU stdioU taskU spentU sentU fbkU dbkU spU fsU => by
          have hSpBU := g.sp48_bounds pU; have hDstBU := g.dest_bounds pU
          have hDfU' : outU.values[22] = v[22] := dfU.trans dfEq'
          have hFbkU' : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m outU.store := fbk'.trans fbkU
          have hSpU' : outU.store.currentSpace? = m.currentSpace? := spU.trans spEq'
          have hFsU' : outU.store.fileSystem = m.fileSystem := fsU.trans fsEq'
          have hSpentU' : Loop.pipeSpent l outU.store = Loop.pipeSpent l m := spentU.trans spentEq'
          have hCopU : ∀ i (hi : i < filled'),
              memLoad outU.store (Fgets.dest c + BitVec.ofNat 64 i) 8 = (prefix'[i]'(by omega)).toBitVec :=
            fun i hi => (dbkU.load8 (by omega)).trans (hCop' i hi)
          cases hRB : restBody' with
          | nil =>
            simp only [List.length_nil, ↓reduceIte]
            simp only [hRB, List.nil_append, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hHead
            subst hHead
            -- `byte = 10`: store LF at `dest + filled'`, then `Fgets.terminate` stores NUL at `dest + filled' + 1`
            have hWrLF : Writable Img.code outU.store (Fgets.dest c + BitVec.ofNat 64 filled') 1 :=
              (g.dest_region pU).writeAt filled' 1 (by omega) (by decide)
            obtain ⟨w22, ⟨jH, hjH, pathH⟩, regs22, pos22, _, df22⟩ :=
              fgetsHeadAt (byte := 10) regsU posU leftU (by omega) (fun h => (h rfl).elim) hValU hWrLF
            simp only [↓reduceIte] at pathH
            let mLF := memStore outU.store (Fgets.dest c + BitVec.ofNat 64 filled') (10 : UInt8).toBitVec
            have kLF : KeptBytes outU.store mLF [(Fgets.dest c + BitVec.ofNat 64 filled', 1)] := KeptBytes.store ..
            have hDestSubLF : Within (Fgets.dest c + BitVec.ofNat 64 filled', 1) (Fgets.dest c, 512) := by
              have aEq := toNat_add_ofNat hDstBU.2.2 (show filled' < 512 by omega)
              unfold Within; dsimp only; rw [aEq]; omega
            have hFrameLF : Fgets.ExitFrame c mLF := frameU.kept kLF (fun i hi r hr => by
              obtain rfl := List.mem_singleton.mp hr
              have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
                rw [g.slot_eq i]; exact pU.window.at_ (by omega)
              have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
                rw [g.hDst]; exact pU.window.at_ (by have := g.hDstHi; omega)
              have := g.hDstHi
              exact pU.window.injective.apart (by omega) (Nat.le_trans hDestSubLF.2 hDstBU.2.2)
                (.inl (by dsimp only [Within] at hDestSubLF; dsimp only; omega)))
            have hWrNul : Writable Img.code mLF (Fgets.dest c + BitVec.ofNat 64 (filled' + 1)) 1 :=
              ((g.dest_region pU).ofSpace kLF.space).writeAt (filled' + 1) 1 (by omega) (by decide)
            have hApartNul : ∀ i : Fgets.Slot, i.val ≤ 6 →
                Apart mLF (StackWords.slot c i) 8 (Fgets.dest c + BitVec.ofNat 64 (filled' + 1)) 1 := by
              intro i hi
              have hSub : Within (Fgets.dest c + BitVec.ofNat 64 (filled' + 1), 1) (Fgets.dest c, 512) := by
                have aEq := toNat_add_ofNat hDstBU.2.2 (show filled' + 1 < 512 by omega)
                unfold Within; dsimp only; rw [aEq]; omega
              have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
                rw [g.slot_eq i]; exact pU.window.at_ (by omega)
              have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
                rw [g.hDst]; exact pU.window.at_ (by have := g.hDstHi; omega)
              have := g.hDstHi
              exact (pU.window.injective.of_space kLF.space).apart (by omega) (Nat.le_trans hSub.2 hDstBU.2.2)
                (.inl (by dsimp only [Within] at hSub; dsimp only; omega))
            obtain ⟨outF, runF, abiF, retDestF, storeF⟩ :=
              Fgets.terminate regs22 hFrameLF (g.dest_ne_zero pU) _ pos22 hWrNul hApartNul
            have kNul : KeptBytes mLF outF.store [(Fgets.dest c + BitVec.ofNat 64 (filled' + 1), 1)] :=
              storeF ▸ KeptBytes.store ..
            have kTwo : KeptBytes outU.store outF.store
                [(Fgets.dest c + BitVec.ofNat 64 filled', 1), (Fgets.dest c + BitVec.ofNat 64 (filled' + 1), 1)] :=
              kLF.trans kNul
            have hSubNul : Within (Fgets.dest c + BitVec.ofNat 64 (filled' + 1), 1) (Fgets.dest c, 512) := by
              have aEq := toNat_add_ofNat hDstBU.2.2 (show filled' + 1 < 512 by omega)
              unfold Within; dsimp only; rw [aEq]; omega
            have hFbkTwo : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) outU.store outF.store :=
              FgetsBytesKept.of_kept pU kTwo (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl; exact .inr (.inl hDestSubLF); exact .inr (.inl hSubNul))
                hSpBU.2.2 hDstBU.2.2
            have hSentF : Prompt.Sentinel outF.store (Fgets.dest c) := by
              unfold Prompt.Sentinel
              by_cases h510 : filled' = 510
              · rw [storeF, h510]
                exact ((g.dest_region pU).ofSpace kLF.space).load_store_self 511 (by decide) (by decide) (by decide) (by decide) (0 : BitVec 8)
              · have hD511 : (Fgets.dest c + 511).toNat = (Fgets.dest c).toNat + 511 :=
                  toNat_add_ofNat hDstBU.2.2 (by decide : 511 < 512)
                have hEq : memLoad outF.store (Fgets.dest c + 511) 8 = memLoad outU.store (Fgets.dest c + 511) 8 := by
                  apply kTwo.load (by change _ + 1 ≤ _; rw [hD511]; omega)
                  intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl
                  · have hF := toNat_add_ofNat hDstBU.2.2 (show filled' < 512 by omega)
                    exact pU.window.injective.apart (by rw [hD511]; omega) (by rw [hF]; omega) (.inr (by dsimp only; rw [hD511, hF]; omega))
                  · have hF := toNat_add_ofNat hDstBU.2.2 (show filled' + 1 < 512 by omega)
                    exact pU.window.injective.apart (by rw [hD511]; omega) (by rw [hF]; omega) (.inr (by dsimp only; rw [hD511, hF]; omega))
                exact hEq.trans sentU
            have hUsrSentF : memLoad outF.store (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
              by_cases hSame : Fgets.dest c + 511 = Alloc.sp (chatCaller entry) + 1167
              · exact hSame ▸ hSentF
              · have hU : Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
                  rw [chatCaller_sp_eq]; exact bv_sub_add_f _ 3352 1167 (by decide)
                have hUNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
                  rw [hU]; exact pU.window.at_ (by decide : 2185 ≤ 32712)
                have hD511 : Fgets.dest c + 511 = (mainBase entry + 968) - BitVec.ofNat 64 (dstOff - 511) := by
                  rw [g.hDst]; exact bv_sub_add_f _ dstOff 511 (by have := g.hDstLo; omega)
                have hNot2696 : dstOff ≠ 2696 := by
                  intro hEq; subst hEq; apply hSame; rw [hD511, hU]
                have hDLo := g.hDstLo; have hDHi := g.hDstHi
                have hDN : (Fgets.dest c).toNat = (mainBase entry + 968).toNat - dstOff := by
                  rw [g.hDst]; exact pU.window.at_ (by omega)
                exact (hFbkTwo.loadAboveOutsideDest pU hSpBU.2.1 (by omega) (by change _ + 1 ≤ _; omega) (.inr (by omega))).trans pU.userSentinel
            have hWinDrop : PipeInputWindow l { l.initial with external := outU.store } (nextPhase.remaining l) := by
              simpa [hRB] using winU
            have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
            have hApartIn : ∀ w ∈ ([(Fgets.dest c + BitVec.ofNat 64 filled', 1), (Fgets.dest c + BitVec.ofNat 64 (filled' + 1), 1)] : List Range),
                NumDisjoint (stdin, Musl.Stdio.fileBytes) w := by
              intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact .inl (Nat.le_trans hInHi (by dsimp only [Within] at hDestSubLF; dsimp only; omega))
              · exact .inl (Nat.le_trans hInHi (by dsimp only [Within] at hSubNul; dsimp only; omega))
            have hLoadIn {off bits : Nat} (hp : 0 < bits / 8) (hf : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
                field outF.store stdin off bits = field outU.store stdin off bits := by
              have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
              apply kTwo.load (by rw [addr]; have : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := (by decide); omega)
              intro w hw; have hD := hApartIn w hw
              have hLimW : w.1.toNat + w.2 ≤ Memory.userLimit := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · exact Nat.le_trans hDestSubLF.2 hDstBU.2.2
                · exact Nat.le_trans hSubNul.2 hDstBU.2.2
              exact pU.window.injective.apart (by rw [addr]; omega) hLimW
                (NumDisjoint.within (by unfold Within; dsimp only; rw [addr]; omega) ⟨Nat.le_refl _, Nat.le_refl _⟩ hD)
            obtain ⟨_, eqTwo⟩ := kTwo.eq
            have hEofF : (field outF.store stdin 0 32 &&& (16 : BitVec 32)) ≠ 0 →
                Spec.Llama2c.pipeBytes { l.initial with external := outF.store } l.ports.source = [] ∧
                field outF.store stdin 8 64 = field outF.store stdin 16 64 := by
              rw [hLoadIn (by decide) (by decide), hLoadIn (by decide) (by decide), hLoadIn (by decide) (by decide)]
              simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, eqTwo] using pU.stdinEof
            have pF : ChatPersistent l entry outF.store :=
              pU.afterLocalWritesWith kTwo (fun w hw => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · exact g.destSub_localWrite pU (by omega)
                · exact g.destSub_localWrite pU (by omega)) hEofF hUsrSentF
            have hWinF : PipeInputWindow l { l.initial with external := outF.store } (nextPhase.remaining l) :=
              hWinDrop.afterWrites kTwo (hLoadIn (by decide) (by decide)) (hLoadIn (by decide) (by decide))
                (fun i hi w hw => by
                  have hLB := ChatPersistent.stdinLiveByteBound stdioU.staticIn hi
                  have hWHi : 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                    rcases hw with rfl | rfl
                    · exact ⟨Nat.le_trans hDstBU.1 hDestSubLF.1, Nat.le_trans hDestSubLF.2 hDstBU.2.2⟩
                    · exact ⟨Nat.le_trans hDstBU.1 hSubNul.1, Nat.le_trans hSubNul.2 hDstBU.2.2⟩
                  exact pU.apartFromStatic hLB hWHi)
            have hRepF : FileRep outF.store stdin .stdin :=
              stdioU.staticIn.words (kTwo.readable stdioU.staticIn.readable) (kTwo.writable stdioU.staticIn.writable)
                (kTwo.readable stdioU.staticIn.bufRead) (kTwo.writable stdioU.staticIn.bufWrite)
                (fun _ _ hm => hLoadIn (repWordsFit _ hm).1 (repWordsFit _ hm).2)
            have hPipesF : PipeFrame l { l.initial with external := outF.store } := by
              rw [eqTwo]; exact ⟨stdioU.pipes.stdin, stdioU.pipes.stdout, stdioU.pipes.stderr, stdioU.pipes.identities,
                stdioU.pipes.source, stdioU.pipes.closed, stdioU.pipes.sink, stdioU.pipes.reader⟩
            obtain ⟨stdioF, hSpentF⟩ := stdioInv_of_fgetsKept pU stdioU hFbkTwo hDstBU.1 kTwo.space hPipesF
              (by simp [KernelData.pipe?, eqTwo]) hRepF
              (stdinWindow_of_suffix (phase := nextPhase) (lost := []) (by simp) hWinF)
            -- Build `Prompt.Line outF.store (Fgets.dest c) prefix'`
            have hLineF : Prompt.Line outF.store (Fgets.dest c) prefix' := by
              refine ⟨⟨by omega, by simpa [hRB] using hNo0'⟩, g.dest_region pF, ?_⟩
              intro i hi
              have hRegU := g.dest_region pU
              have hRegLF := hRegU.ofSpace kLF.space
              by_cases hlt : i < filled'
              · have h1 : memLoad outF.store (Fgets.dest c + BitVec.ofNat 64 i) 8 =
                    memLoad mLF (Fgets.dest c + BitVec.ofNat 64 i) 8 := by
                  rw [storeF]; exact hRegLF.load_store_apart i (filled' + 1) (r := 8) (0 : BitVec 8)
                    (by omega) (by omega) (by decide) (by decide) (.inl (by omega))
                have h2 : memLoad mLF (Fgets.dest c + BitVec.ofNat 64 i) 8 =
                    memLoad outU.store (Fgets.dest c + BitVec.ofNat 64 i) 8 :=
                  hRegU.load_store_apart i filled' (r := 8) (10 : UInt8).toBitVec
                    (by omega) (by omega) (by decide) (by decide) (.inl (by omega))
                rw [h1, h2, hCopU i hlt, List.getElem_append_left (by omega)]
              · by_cases hEqF : i = filled'
                · subst i
                  have h1 : memLoad outF.store (Fgets.dest c + BitVec.ofNat 64 filled') 8 =
                      memLoad mLF (Fgets.dest c + BitVec.ofNat 64 filled') 8 := by
                    rw [storeF]; exact hRegLF.load_store_apart filled' (filled' + 1) (r := 8) (0 : BitVec 8)
                      (by omega) (by omega) (by decide) (by decide) (.inl (by omega))
                  have h2 : memLoad mLF (Fgets.dest c + BitVec.ofNat 64 filled') 8 = (10 : UInt8).toBitVec :=
                    hRegU.load_store_self filled' (by decide) (by decide) (by omega) (by decide) (10 : UInt8).toBitVec
                  rw [h1, h2]; simp [hPL']
                · have hEqN : i = filled' + 1 := by simp [hPL'] at hi; omega
                  subst i
                  rw [storeF]
                  have h2 : memLoad (memStore mLF (Fgets.dest c + BitVec.ofNat 64 (filled' + 1)) (0 : BitVec 8))
                      (Fgets.dest c + BitVec.ofNat 64 (filled' + 1)) 8 = (0 : BitVec 8) :=
                    hRegLF.load_store_self (filled' + 1) (by decide) (by decide) (by omega) (by decide) (0 : BitVec 8)
                  rw [h2]; simp [hPL']
            have hSplitLine : phase.remaining l = (prefix' ++ [10]) ++ nextPhase.remaining l := by
              simpa [hRB, List.append_assoc] using hSpl'
            have hResF : Guide.PipeReadResult l { l.initial with external := c.mem } { l.initial with external := outF.store }
                (Fgets.dest c) (word outF.values 0) (phase.remaining l) nextPhase :=
              .line (pipeInputWindow_of_ext rfl gw.entryWindow) hSplitLine hLineF retDestF hWinF
            have hDfF : outF.values[22] = w22[22] :=
              Musl.Stdio.Direction.within (f := "fgets") (b := 22) (by decide)
                (by rw [Thread.enter_of_func Fgets.lookup]; rfl) runF
            have hPopF := Guide.LineCall.resume gw.args abiF st
            have hFinalCont := hCont rs outF nextPhase hHist abiF (hDfF.trans (df22.trans hDfU')) hResF
              pF stdioF (taskEntry_of_kept_f kTwo taskU) (hSpentF.trans hSpentU') hSentF
              (hFbkU'.trans hFbkTwo) ((by rw [eqTwo]; rfl : outF.store.currentSpace? = outU.store.currentSpace?).trans hSpU')
              ((by rw [eqTwo] : outF.store.fileSystem = outU.store.fileSystem).trans hFsU')
            obtain ⟨kF, wF, bndF, stepsF, lastF⟩ := runF.under rfl (Guide.readFrames site st)
            have seg22 : CallsSegment L l.tid obs Q (15 + b) (acc ++ callsObserved obs rs)
                (Fgets.block 22 Img.Fn.fgets.b22 w22 mLF (Guide.readFrames site st)) :=
              (CallsInvariant.steps (fun h => h "fgets" _ 22 _ Fgets.lookup rfl)
                (stepsF.trans (.succ (lastF.trans hPopF) (.zero _))) hFinalCont).mono (by omega)
            simp only [↓reduceIte] at hjH
            exact (CallsInvariant.steps (fun h => h "fgets" _ 29 _ Fgets.lookup rfl) pathH seg22).mono (by omega)
          | cons hd tl =>
            simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            simp only [hRB, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hHead
            subst hd
            have hNe10 : byte ≠ 10 := fun h10 => hNo10' (by rw [hRB, h10]; exact List.mem_cons_self)
            have hWrB : Writable Img.code outU.store (Fgets.dest c + BitVec.ofNat 64 filled') 1 :=
              (g.dest_region pU).writeAt filled' 1 (by rw [hRB] at hFit'; simp at hFit'; omega) (by decide)
            obtain ⟨w17, ⟨jH, hjH, pathH⟩, regs17, pos17, left17, df17⟩ :=
              fgetsHeadAt (byte := byte) regsU posU leftU (by omega)
                (fun _ => by rw [hRB] at hFit'; simp at hFit'; omega) hValU hWrB
            simp only [eq_false hNe10, ↓reduceIte] at hjH pathH
            let mB := memStore outU.store (Fgets.dest c + BitVec.ofNat 64 filled') byte.toBitVec
            have kB : KeptBytes outU.store mB [(Fgets.dest c + BitVec.ofNat 64 filled', 1)] := KeptBytes.store ..
            have hSubB : Within (Fgets.dest c + BitVec.ofNat 64 filled', 1) (Fgets.dest c, 512) := by
              have aEq := toNat_add_ofNat hDstBU.2.2 (show filled' < 512 by omega)
              unfold Within; dsimp only; rw [aEq]; omega
            have hFbkB : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) outU.store mB :=
              FgetsBytesKept.of_kept pU kB (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact .inr (.inl hSubB))
                hSpBU.2.2 hDstBU.2.2
            have hFrameB : Fgets.ExitFrame c mB := frameU.kept kB (fun i hi r hr => by
              obtain rfl := List.mem_singleton.mp hr
              have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
                rw [g.slot_eq i]; exact pU.window.at_ (by omega)
              have hSubB1 : (Fgets.dest c).toNat ≤ (Fgets.dest c + BitVec.ofNat 64 filled').toNat := hSubB.1
              exact pU.window.injective.apart (by omega) (Nat.le_trans hSubB.2 hDstBU.2.2)
                (.inl (by dsimp only; omega)))
            have hSentB : Prompt.Sentinel mB (Fgets.dest c) := by
              have hFitB : filled' ≤ 509 := by rw [hRB] at hFit'; simp at hFit'; omega
              exact ((g.dest_region pU).load_store_apart 511 filled' (r := 8) byte.toBitVec
                (by decide) (by omega) (by decide) (by decide) (.inr (by omega))).trans sentU
            have hUsrSentB : memLoad mB (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
              by_cases hSame : Fgets.dest c + 511 = Alloc.sp (chatCaller entry) + 1167
              · exact hSame ▸ hSentB
              · have hU : Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
                  rw [chatCaller_sp_eq]; exact bv_sub_add_f _ 3352 1167 (by decide)
                have hUNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
                  rw [hU]; exact pU.window.at_ (by decide : 2185 ≤ 32712)
                have hD511 : Fgets.dest c + 511 = (mainBase entry + 968) - BitVec.ofNat 64 (dstOff - 511) := by
                  rw [g.hDst]; exact bv_sub_add_f _ dstOff 511 (by omega)
                have hNot2696 : dstOff ≠ 2696 := by intro hEq; subst hEq; apply hSame; rw [hD511, hU]
                exact (hFbkB.loadAboveOutsideDest pU hSpBU.2.1 (by omega) (by change _ + 1 ≤ _; omega) (.inr (by omega))).trans pU.userSentinel
            have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
            have hLoadIn {off bits : Nat} (hp : 0 < bits / 8) (hf : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
                field mB stdin off bits = field outU.store stdin off bits := by
              have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
              have hSubB1 : (Fgets.dest c).toNat ≤ (Fgets.dest c + BitVec.ofNat 64 filled').toNat := hSubB.1
              apply kB.load (by rw [addr]; have : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := (by decide); omega)
              intro w hw; obtain rfl := List.mem_singleton.mp hw
              exact pU.window.injective.apart (by rw [addr]; omega) (Nat.le_trans hSubB.2 hDstBU.2.2)
                (.inl (by dsimp only; rw [addr]; omega))
            obtain ⟨_, eqB⟩ := kB.eq
            have hEofB : (field mB stdin 0 32 &&& (16 : BitVec 32)) ≠ 0 →
                Spec.Llama2c.pipeBytes { l.initial with external := mB } l.ports.source = [] ∧
                field mB stdin 8 64 = field mB stdin 16 64 := by
              rw [hLoadIn (by decide) (by decide), hLoadIn (by decide) (by decide), hLoadIn (by decide) (by decide)]
              simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, eqB] using pU.stdinEof
            have pB : ChatPersistent l entry mB :=
              pU.afterLocalWritesWith kB (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact g.destSub_localWrite pU (by omega))
                hEofB hUsrSentB
            have hWinB : PipeInputWindow l { l.initial with external := mB } ((tl ++ [10]) ++ nextPhase.remaining l) := by
              have hWinU' : PipeInputWindow l { l.initial with external := outU.store } ((tl ++ [10]) ++ nextPhase.remaining l) := by
                simpa [hRB] using winU
              exact hWinU'.afterWrites kB (hLoadIn (by decide) (by decide)) (hLoadIn (by decide) (by decide))
                (fun i hi w hw => by
                  obtain rfl := List.mem_singleton.mp hw
                  exact pU.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioU.staticIn hi)
                    ⟨Nat.le_trans hDstBU.1 hSubB.1, Nat.le_trans hSubB.2 hDstBU.2.2⟩)
            have hRepB : FileRep mB stdin .stdin :=
              stdioU.staticIn.words (kB.readable stdioU.staticIn.readable) (kB.writable stdioU.staticIn.writable)
                (kB.readable stdioU.staticIn.bufRead) (kB.writable stdioU.staticIn.bufWrite)
                (fun _ _ hm => hLoadIn (repWordsFit _ hm).1 (repWordsFit _ hm).2)
            have hPipesB : PipeFrame l { l.initial with external := mB } := by
              rw [eqB]; exact ⟨stdioU.pipes.stdin, stdioU.pipes.stdout, stdioU.pipes.stderr, stdioU.pipes.identities,
                stdioU.pipes.source, stdioU.pipes.closed, stdioU.pipes.sink, stdioU.pipes.reader⟩
            have hSplitNext : phase.remaining l = (prefix' ++ [byte]) ++ ((tl ++ [10]) ++ nextPhase.remaining l) := by
              simpa [hRB, List.append_assoc] using hSpl'
            obtain ⟨stdioB, hSpentB⟩ := stdioInv_of_fgetsKept pU stdioU hFbkB hDstBU.1 kB.space hPipesB
              (by simp [KernelData.pipe?, eqB]) hRepB (stdinWindow_of_suffix hSplitNext hWinB)
            have hCopB : ∀ i (hi : i < filled' + 1),
                memLoad mB (Fgets.dest c + BitVec.ofNat 64 i) 8 = ((prefix' ++ [byte])[i]'(by simp [hPL']; omega)).toBitVec := by
              intro i hi
              by_cases hlt : i < filled'
              · have h1 := (g.dest_region pU).load_store_apart i filled' (r := 8) byte.toBitVec
                  (by omega) (by omega) (by decide) (by decide) (.inl (by omega))
                rw [h1, hCopU i hlt, List.getElem_append_left (by omega)]
              · have hEqI : i = filled' := by omega
                subst i
                have h1 := (g.dest_region pU).load_store_self filled' (by decide) (by decide) (by omega) (by decide) byte.toBitVec
                rw [h1]; simp [hPL']
            have hDf17' : w17[22] = v[22] := df17.trans hDfU'
            have hRec := ih tl.length (by rw [hRB] at hRLe; simp at hRLe; omega)
              (filled := filled' + 1) (prefix_ := prefix' ++ [byte]) (restBody := tl)
              (v := w17) (acc := acc ++ callsObserved obs rs)
              rfl (by simp [hPL']) (by rw [hRB] at hFit'; simp at hFit'; omega)
              hSplitNext
              (by simpa [hRB, List.append_assoc] using hNo0')
              (fun h => hNo10' (by rw [hRB]; exact List.mem_cons_of_mem _ h))
              hCopB pB stdioB (taskEntry_of_kept_f kB taskU) hFrameB regs17 pos17 left17
              (by rw [hDf17']; exact hDf) hWinB hSentB
              (fun rs2 out2 endPhase2 hHist2 abi2 df2 hRes2 p2 stdio2 task2 spent2 sent2 fbk2 sp2 fs2 => by
                have hHistAll : Public.history.holds (rs ++ rs2) :=
                  Public.history.append hHist hHist2
                have hObsAll : (acc ++ callsObserved obs rs) ++ callsObserved obs rs2 =
                    acc ++ callsObserved obs (rs ++ rs2) := by
                  simp [callsObserved, List.append_assoc]
                rw [hObsAll]
                exact hCont (rs ++ rs2) out2 endPhase2 hHistAll abi2 (df2.trans hDf17') hRes2 p2 stdio2 task2
                  (spent2.trans (hSpentB.trans hSpentU')) sent2
                  ((hFbkU'.trans hFbkB).trans fbk2)
                  (sp2.trans ((by rw [eqB]; rfl : mB.currentSpace? = outU.store.currentSpace?).trans hSpU'))
                  (fs2.trans ((by rw [eqB] : mB.fileSystem = outU.store.fileSystem).trans hFsU')))
            exact (CallsInvariant.steps (fun h => h "fgets" _ 29 _ Fgets.lookup rfl) pathH hRec).mono (by omega))
      exact hRefill.mono (by omega)
    -- Dispatch on the buffered stdin bytes `xs`:
    obtain ⟨xs, hBuf, hBufEq⟩ := hWin
    cases hXs : xs with
    | nil =>
      -- Drained stdin buffer (`rpos = rend`): jump `b17 → b28` and run `runDrained`
      have hDrained : field m stdin 8 64 = field m stdin 16 64 :=
        BitVec.eq_of_toNat_eq (by simpa [hXs] using hBuf.extent.symm)
      obtain ⟨w28, ⟨j17, hj17, path17⟩, regs28, pos28, left28, df28⟩ :=
        fgetsEmptyToB28 (stdio.staticIn.readable.sub (by decide) (by decide))
          (stdio.staticIn.readable.sub (by decide) (by decide)) hDrained hRegs hPos hLeft
      have hSub := runDrained (filled' := filled) (prefix' := prefix_) (restBody' := restBody)
        (v' := w28) (m' := m) (by omega) hPrefLen hFit hSplit hNo0 hNo10 hCopied
        p stdio task hFrame regs28 pos28 left28 df28 hDrained ⟨xs, hBuf, hBufEq⟩ hSent rfl
        (FgetsBytesKept.refl _ _ _ _) rfl rfl
      exact (CallsInvariant.steps (fun h => h "fgets" _ 17 _ Fgets.lookup rfl) path17 hSub).mono (by rw [hk]; omega)
    | cons x0 xsTail =>
      have hXsNe : xs ≠ [] := by rw [hXs]; simp
      by_cases hHit : restBody.length < xs.length
      · -- Case A: LF is already inside `xs` (`xs = (restBody ++ [10]) ++ tail`)
        have hRepM : FileRep m stdin .stdin := stdio.staticIn
        have hBufExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hBuf.extent
        have hPrefixEq : xs.take (restBody.length + 1) = restBody ++ [10] := by
          have h1 := congrArg (List.take (restBody.length + 1)) hBufEq
          have hL : (restBody ++ [10]).length = restBody.length + 1 := by simp
          rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
            ← hL, List.take_length] at h1
          simpa [hL] using h1
        let tail := xs.drop (restBody.length + 1)
        have hXsSplit : xs = (restBody ++ [10]) ++ tail := by
          rw [← hPrefixEq, List.take_append_drop]
        have hTailEq : tail ++ Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source =
            nextPhase.remaining l := by
          rw [hXsSplit, List.append_assoc] at hBufEq
          exact List.append_cancel_left hBufEq
        have hIdx : xs.idxOf 10 = restBody.length := by
          rw [hXsSplit]; simp [List.append_assoc, List.idxOf_append, hNo10]
        have hIdxLt : xs.idxOf 10 < xs.length := by rw [hIdx]; omega
        have hCap : (BitVec.ofNat 64 (511 - filled)).toNat = 511 - filled :=
          Nat.mod_eq_of_lt (by omega)
        have hScan := fgetsScanRoom g p stdio.staticIn hBuf
        have hCopy := fgetsCopyRoom g p stdio.staticIn hBuf (filled := filled) (n := restBody.length + 1)
          (by omega) (by omega) (by omega)
        have hCursorAp : ∀ r ∈ Fgets.scanWrites c, Apart m (stdin + 8) 8 r.1 r.2 := by
          intro r hr
          have hInHi : (stdin + 8 : Ptr).toNat + 8 ≤ 0x419000 := by decide
          simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact p.window.injective.apart (by decide) (by dsimp only; omega) (.inl (by dsimp only; omega))
          · exact p.window.injective.apart (by decide) (by dsimp only; omega) (.inl (by dsimp only; omega))
        obtain ⟨z21, m21, path21, regs21, pos21, len21, kept21, bytes21⟩ :=
          Fgets.copyWindow hBuf hIdxLt stdio.staticIn hScan (hIdx ▸ hCopy) hCursorAp
            (by rw [hIdx, hCap]; omega) (by rw [hCap]; omega) hRegs hPos hLeft hDf
        rw [hIdx] at path21 pos21 len21 kept21
        have hDstCopySub : Within (Fgets.dest c + BitVec.ofNat 64 filled, restBody.length + 1) (Fgets.dest c, 512) := by
          have aEq := toNat_add_ofNat hDstB.2.2 (show filled < 512 by omega)
          unfold Within; dsimp only; rw [aEq]; omega
        have hDC1 : (Fgets.dest c).toNat ≤ (Fgets.dest c + BitVec.ofNat 64 filled).toNat := hDstCopySub.1
        have hFbk21 : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m m21 := by
          apply FgetsBytesKept.of_kept p kept21 _ hSpB.2.2 hDstB.2.2
          intro r hr
          rcases List.mem_append.mp hr with h1 | h2
          · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl
            · exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩
            · exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl
            · exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩
            · exact .inr (.inl hDstCopySub)
        have hCurEq (off : Nat) (ho : off = 8 ∨ off = 16) : field m21 stdin off 64 = field m stdin off 64 := by
          have hInHi : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases ho with rfl | rfl <;> decide
          apply kept21.load (by rcases ho with rfl | rfl <;> decide)
          intro r hr
          rcases List.mem_append.mp hr with h1 | h2
          · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl
            · exact p.window.injective.apart (by rcases ho with rfl | rfl <;> decide) (by dsimp only; omega) (.inl (by dsimp only; omega))
            · exact p.window.injective.apart (by rcases ho with rfl | rfl <;> decide) (by dsimp only; omega) (.inl (by dsimp only; omega))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl
            · exact p.window.injective.apart (by rcases ho with rfl | rfl <;> decide) (by dsimp only; omega) (.inl (by dsimp only; omega))
            · exact p.window.injective.apart (by rcases ho with rfl | rfl <;> decide) (Nat.le_trans hDstCopySub.2 hDstB.2.2)
                (.inl (by dsimp only; omega))
        have hBuf21 : BufferedBytes m21 ((restBody ++ [10]) ++ tail) := by
          apply (hXsSplit ▸ hBuf).afterWrites kept21 (hCurEq 8 (.inl rfl)) (hCurEq 16 (.inr rfl))
          intro i hi r hr
          have hLB := ChatPersistent.stdinLiveByteBound hRepM (i := i) (by rw [hBufExt, hXsSplit]; omega)
          have hRHi : 0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit := by
            rcases List.mem_append.mp hr with h1 | h2
            · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
              · exact ⟨Nat.le_trans hDstB.1 hDstCopySub.1, Nat.le_trans hDstCopySub.2 hDstB.2.2⟩
          exact p.apartFromStatic hLB hRHi
        have hFrame21 : Fgets.ExitFrame c m21 := hFrame.kept kept21 (fun i hi r hr => by
          have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
            rw [g.slot_eq i]; exact p.window.at_ (by omega)
          rcases List.mem_append.mp hr with h1 | h2
          · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl <;> exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl
            · exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
            · exact p.window.injective.apart (by omega) (Nat.le_trans hDstCopySub.2 hDstB.2.2)
                (.inl (by dsimp only; omega)))
        have hLineRoom21 : Fgets.LineRoom c m21 := (fgetsLineRoom g p stdio.staticIn).ofSpace kept21.space
        have hPos21' : word z21 12 = (Fgets.part .dst (filled + restBody.length + 1) 1).ptr c := by
          rw [pos21]; unfold Fgets.Slice.ptr Fgets.Area.base; rw [bv_add_add_f]; congr 2
        have hLen21' : word z21 5 = BitVec.ofNat 64 (restBody ++ [10]).length := by
          simpa using len21
        have hPipeEq21 : Spec.Llama2c.pipeBytes { l.initial with external := m21 } l.ports.source =
            Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source := by
          obtain ⟨_, eq21⟩ := kept21.eq; simp [Spec.Llama2c.pipeBytes, KernelData.pipe?, eq21]
        have hInput21 : (restBody ++ [10]) ++ tail ++
            Spec.Llama2c.pipeBytes { l.initial with external := m21 } l.ports.source =
            (restBody ++ [10]) ++ nextPhase.remaining l := by
          rw [hPipeEq21, List.append_assoc, hTailEq]
        have hSufApart : ∀ i < tail.length,
            ∀ r ∈ Fgets.sliceRanges c [Fgets.cursorPos, Fgets.part .dst (filled + restBody.length + 1) 1],
              Apart m21 ((field m21 stdin 8 64 + BitVec.ofNat 64 (restBody ++ [10]).length) + BitVec.ofNat 64 i) 1 r.1 r.2 := by
          intro i hi r hr
          have hAddr : (field m21 stdin 8 64 + BitVec.ofNat 64 (restBody ++ [10]).length) + BitVec.ofNat 64 i =
              field m stdin 8 64 + BitVec.ofNat 64 ((restBody ++ [10]).length + i) := by
            rw [hCurEq 8 (.inl rfl), bv_add_add_f]
          rw [hAddr]
          have hLB' := ChatPersistent.stdinLiveByteBound hRepM (i := (restBody ++ [10]).length + i)
            (by rw [hBufExt, hXsSplit]; simp only [List.length_append, List.length_singleton]; omega)
          have hInBuf : (stdin + BitVec.ofNat 64 8).toNat + 8 ≤ (0x4177e8 : Ptr).toNat := by decide
          have hBufLo : (0x4177e8 : Ptr).toNat ≤ (field m stdin 8 64 + BitVec.ofNat 64 ((restBody ++ [10]).length + i)).toNat := by
            rcases hRepM.readBounds with ⟨h0, h1⟩ | ⟨r1, _, r3⟩
            · have := hBufExt; rw [h0, h1] at this; rw [hXsSplit] at this; simp at this
            · have hTop : (FileKind.buffer stdin .stdin).toNat + FileKind.stdin.capacity ≤ 0x419000 := by
                unfold FileKind.buffer FileKind.capacity; decide
              have aEq := toNat_add_ofNat (a := field m stdin 8 64) (n := xs.length) (i := (restBody ++ [10]).length + i)
                (by omega) (by rw [hXsSplit]; simp only [List.length_append, List.length_singleton]; omega)
              rw [aEq]; change (FileKind.buffer stdin .stdin).toNat ≤ _; omega
          simp only [Fgets.sliceRanges, Fgets.Slice.range, Fgets.Slice.ptr, Fgets.Area.base, Fgets.cursorPos,
            Fgets.part, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact (p.window.injective.of_space kept21.space).apart (Nat.le_trans hLB' (by decide)) (by decide)
              (.inr (by dsimp only; omega))
          · have hSubN : Within (Fgets.dest c + BitVec.ofNat 64 (filled + restBody.length + 1), 1) (Fgets.dest c, 512) := by
              have aEq := toNat_add_ofNat hDstB.2.2 (show filled + restBody.length + 1 < 512 by omega)
              unfold Within; dsimp only; rw [aEq]; omega
            have hSN1 : (Fgets.dest c).toNat ≤ (Fgets.dest c + BitVec.ofNat 64 (filled + restBody.length + 1)).toNat := hSubN.1
            exact (p.window.injective.of_space kept21.space).apart (Nat.le_trans hLB' (by decide))
              (Nat.le_trans hSubN.2 hDstB.2.2) (.inl (by dsimp only; omega))
        obtain ⟨outF, runF, abiF, retDestF, nulF, keptF, winF⟩ :=
          Prompt.bufferedLineReturn hLineRoom21 hFrame21 regs21 hBuf21 hInput21 hPos21' hLen21' (by omega) hSufApart
        have kAll := kept21.trans keptF
        have hSubNul : Within (Fgets.dest c + BitVec.ofNat 64 (filled + restBody.length + 1), 1) (Fgets.dest c, 512) := by
          have aEq := toNat_add_ofNat hDstB.2.2 (show filled + restBody.length + 1 < 512 by omega)
          unfold Within; dsimp only; rw [aEq]; omega
        have hSN1 : (Fgets.dest c).toNat ≤ (Fgets.dest c + BitVec.ofNat 64 (filled + restBody.length + 1)).toNat := hSubNul.1
        have hAllW : ∀ r ∈ (Fgets.scanWrites c ++ [(Fgets.scratch c, 8), (Fgets.dest c + BitVec.ofNat 64 filled, restBody.length + 1)]) ++
            Fgets.sliceRanges c [Fgets.cursorPos, Fgets.part .dst (filled + restBody.length + 1) 1],
            ChatLocalWrite entry r ∧
            (((mainBase entry + 968).toNat - 32712 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (c.rsp - 48).toNat) ∨
              Within r (Fgets.dest c, 512) ∨ Within r (stdin, Musl.Stdio.fileBytes) ∨
              Within r (0x4177e0, 1032) ∨ Within r (0x4180ac, 4)) := by
          intro r hr
          rcases List.mem_append.mp hr with hA | hB
          · rcases List.mem_append.mp hA with h1 | h2
            · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl
              · have sf := p.belowChatSp_facts (w := (Fgets.scratch c, 8)) (k := 3440) (by decide) (by decide) (by dsimp only; decide) hScrEq
                exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
              · have sf := p.belowChatSp_facts (w := (Fgets.scratch c - 8, 8)) (k := 3448) (by decide) (by decide) (by dsimp only; decide) hScr8Eq
                exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · have sf := p.belowChatSp_facts (w := (Fgets.scratch c, 8)) (k := 3440) (by decide) (by decide) (by dsimp only; decide) hScrEq
                exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
              · exact ⟨g.destSub_localWrite p (by omega), .inr (.inl hDstCopySub)⟩
          · simp only [Fgets.sliceRanges, Fgets.Slice.range, Fgets.Slice.ptr, Fgets.Area.base,
              List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hB
            rcases hB with rfl | rfl
            · exact ⟨.inr (.inl (by unfold Within; decide)), .inr (.inr (.inl (by unfold Within; decide)))⟩
            · exact ⟨g.destSub_localWrite p (by omega), .inr (.inl hSubNul)⟩
        have hFbkF : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m outF.store :=
          FgetsBytesKept.of_kept p kAll (fun r hr => (hAllW r hr).2) hSpB.2.2 hDstB.2.2
        have hInOther : ∀ off bits, (off = 0 ∧ bits = 32) ∨ (16 ≤ off ∧ 0 < bits / 8 ∧ off + bits / 8 ≤ Musl.Stdio.fileBytes) →
            field outF.store stdin off bits = field m stdin off bits := by
          intro off bits ho
          have hFitIn : off + bits / 8 ≤ Musl.Stdio.fileBytes := by rcases ho with ⟨rfl, rfl⟩ | ⟨_, _, h⟩; decide; exact h
          have hPosIn : 0 < bits / 8 := by rcases ho with ⟨rfl, rfl⟩ | ⟨_, h, _⟩; decide; exact h
          have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
          have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
          apply kAll.load (by rw [addr]; have : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := (by decide); omega)
          intro r hr
          rcases List.mem_append.mp hr with hA | hB
          · rcases List.mem_append.mp hA with h1 | h2
            · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl <;> exact p.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [addr]; omega))
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact p.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [addr]; omega))
              · exact p.window.injective.apart (by rw [addr]; omega) (Nat.le_trans hDstCopySub.2 hDstB.2.2)
                  (.inl (by dsimp only; rw [addr]; omega))
          · simp only [Fgets.sliceRanges, Fgets.Slice.range, Fgets.Slice.ptr, Fgets.Area.base,
              List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hB
            rcases hB with rfl | rfl
            · have hDisj8 : NumDisjoint (stdin + BitVec.ofNat 64 off, bits / 8) (stdin + 8, 8) := by
                rcases ho with ⟨rfl, rfl⟩ | ⟨h16, _, _⟩
                · unfold NumDisjoint; decide
                · exact .inr (by dsimp only; rw [addr]; have : (stdin + 8 : Ptr).toNat = stdin.toNat + 8 := (by decide); omega)
              exact p.window.injective.apart (by rw [addr]; omega) (by decide) hDisj8
            · exact p.window.injective.apart (by rw [addr]; omega) (Nat.le_trans hSubNul.2 hDstB.2.2)
                (.inl (by dsimp only; rw [addr]; omega))
        have hRepF : FileRep outF.store stdin .stdin := by
          apply stdio.staticIn.ofReadWindow kAll.space (by rw [hInOther 0 32 (.inl ⟨rfl, rfl⟩)]; exact stdio.staticIn.flags)
          · right
            obtain ⟨tail', bufF, hWinEqF⟩ := winF
            have h16F : field outF.store stdin 16 64 = field m stdin 16 64 := hInOther 16 64 (.inr ⟨by decide, by decide, by decide⟩)
            have hOldRB := hRepM.readBounds
            rcases hOldRB with ⟨h0, h1⟩ | ⟨r1, _, r3⟩
            · have := hBufExt; rw [h0, h1] at this; rw [hXsSplit] at this; simp at this
            · have h8F : (field outF.store stdin 8 64).toNat = (field m stdin 8 64).toNat + (restBody.length + 1) := by
                have hExtF : (field outF.store stdin 16 64).toNat = (field outF.store stdin 8 64).toNat + tail'.length := bufF.extent
                have hExtM := hBufExt; rw [hXsSplit, List.length_append] at hExtM
                have hTailLen : tail'.length = tail.length := by
                  obtain ⟨_, eqAll⟩ := kAll.eq
                  have hPB : Spec.Llama2c.pipeBytes { l.initial with external := outF.store } l.ports.source =
                      Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source := by
                    simp [Spec.Llama2c.pipeBytes, KernelData.pipe?, eqAll]
                  have hEqT : tail' ++ Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source =
                      tail ++ Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source :=
                    (show tail' ++ Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source =
                        nextPhase.remaining l by rw [← hPB]; exact hWinEqF).trans hTailEq.symm
                  exact congrArg List.length (List.append_cancel_right hEqT)
                rw [h16F] at hExtF; simp at hExtM; omega
              rw [h16F, h8F]; omega
          · rintro (h | h) <;> cases h
          · intro off bits ⟨h24, hp, hf⟩; exact hInOther off bits (.inr ⟨by omega, hp, hf⟩)
        have hSentF : Prompt.Sentinel outF.store (Fgets.dest c) := by
          by_cases hFull : filled + restBody.length + 1 = 511
          · unfold Prompt.Sentinel
            have hEq : Fgets.dest c + 511 = (Fgets.part .dst (filled + restBody.length + 1) 1).ptr c := by
              unfold Fgets.Slice.ptr Fgets.Area.base; rw [hFull]; rfl
            rw [hEq]; exact nulF
          · unfold Prompt.Sentinel
            have hD511 : (Fgets.dest c + 511).toNat = (Fgets.dest c).toNat + 511 :=
              toNat_add_ofNat hDstB.2.2 (by decide : 511 < 512)
            have hEq : memLoad outF.store (Fgets.dest c + 511) 8 = memLoad m (Fgets.dest c + 511) 8 := by
              apply kAll.load (by change _ + 1 ≤ _; rw [hD511]; omega)
              intro r hr
              rcases List.mem_append.mp hr with hA | hB
              · rcases List.mem_append.mp hA with h1 | h2
                · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
                  rcases h1 with rfl | rfl <;> exact p.window.injective.apart (by rw [hD511]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hD511]; omega))
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases h2 with rfl | rfl
                  · exact p.window.injective.apart (by rw [hD511]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hD511]; omega))
                  · have aEq := toNat_add_ofNat hDstB.2.2 (show filled < 512 by omega)
                    exact p.window.injective.apart (by rw [hD511]; omega) (Nat.le_trans hDstCopySub.2 hDstB.2.2)
                      (.inr (by dsimp only; rw [hD511, aEq]; omega))
              · simp only [Fgets.sliceRanges, Fgets.Slice.range, Fgets.Slice.ptr, Fgets.Area.base, Fgets.cursorPos,
                  Fgets.part, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hB
                rcases hB with rfl | rfl
                · have hIn8 : (stdin + BitVec.ofNat 64 8).toNat + 8 ≤ 0x419000 := by decide
                  exact p.window.injective.apart (by rw [hD511]; omega) (by decide) (.inr (by dsimp only; rw [hD511]; omega))
                · have aEq := toNat_add_ofNat hDstB.2.2 (show filled + restBody.length + 1 < 512 by omega)
                  exact p.window.injective.apart (by rw [hD511]; omega) (Nat.le_trans hSubNul.2 hDstB.2.2)
                    (.inr (by dsimp only; rw [hD511, aEq]; omega))
            exact hEq.trans hSent
        have hUsrSentF : memLoad outF.store (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
          by_cases hSame : Fgets.dest c + 511 = Alloc.sp (chatCaller entry) + 1167
          · exact hSame ▸ hSentF
          · have hU : Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
              rw [chatCaller_sp_eq]; exact bv_sub_add_f _ 3352 1167 (by decide)
            have hUNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
              rw [hU]; exact p.window.at_ (by decide : 2185 ≤ 32712)
            have hD511 : Fgets.dest c + 511 = (mainBase entry + 968) - BitVec.ofNat 64 (dstOff - 511) := by
              rw [g.hDst]; exact bv_sub_add_f _ dstOff 511 (by omega)
            have hNot2696 : dstOff ≠ 2696 := by intro hEq; subst hEq; apply hSame; rw [hD511, hU]
            exact (hFbkF.loadAboveOutsideDest p hSpB.2.1 (by omega) (by change _ + 1 ≤ _; omega) (.inr (by omega))).trans p.userSentinel
        have hEofF : (field outF.store stdin 0 32 &&& (16 : BitVec 32)) ≠ 0 →
            Spec.Llama2c.pipeBytes { l.initial with external := outF.store } l.ports.source = [] ∧
            field outF.store stdin 8 64 = field outF.store stdin 16 64 := by
          rw [hInOther 0 32 (.inl ⟨rfl, rfl⟩)]
          intro hNz
          have hEq := (p.stdinEof hNz).2
          have := hBufExt; rw [hEq] at this; rw [hXsSplit] at this; simp at this
        have pF : ChatPersistent l entry outF.store :=
          p.afterLocalWritesWith kAll (fun r hr => (hAllW r hr).1) hEofF hUsrSentF
        obtain ⟨_, eqAll⟩ := kAll.eq
        have hPipesF : PipeFrame l { l.initial with external := outF.store } := by
          rw [eqAll]; exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
            stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
        have hWinF' : PipeInputWindow l { l.initial with external := outF.store } (nextPhase.remaining l) :=
          pipeInputWindow_of_ext rfl winF
        obtain ⟨stdioF, hSpentF⟩ := stdioInv_of_fgetsKept p stdio hFbkF hDstB.1 kAll.space hPipesF
          (by simp [KernelData.pipe?, eqAll]) hRepF
          (stdinWindow_of_suffix (phase := nextPhase) (lost := []) (by simp) hWinF')
        have hLineF : Prompt.Line outF.store (Fgets.dest c) (prefix_ ++ restBody) := by
          refine ⟨⟨by simp [hPrefLen]; omega, hNo0⟩, g.dest_region pF, ?_⟩
          intro i hi
          by_cases hlt1 : i < filled
          · have aEq := toNat_add_ofNat hDstB.2.2 (show i < 512 by omega)
            have hEq : memLoad outF.store (Fgets.dest c + BitVec.ofNat 64 i) 8 =
                memLoad m (Fgets.dest c + BitVec.ofNat 64 i) 8 := by
              apply kAll.load (by change _ + 1 ≤ _; rw [aEq]; omega)
              intro r hr
              rcases List.mem_append.mp hr with hA | hB
              · rcases List.mem_append.mp hA with h1 | h2
                · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
                  rcases h1 with rfl | rfl <;> exact p.window.injective.apart (by rw [aEq]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [aEq]; omega))
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases h2 with rfl | rfl
                  · exact p.window.injective.apart (by rw [aEq]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [aEq]; omega))
                  · have fEq := toNat_add_ofNat hDstB.2.2 (show filled < 512 by omega)
                    exact p.window.injective.apart (by rw [aEq]; omega) (Nat.le_trans hDstCopySub.2 hDstB.2.2)
                      (.inl (by dsimp only; rw [aEq, fEq]; omega))
              · simp only [Fgets.sliceRanges, Fgets.Slice.range, Fgets.Slice.ptr, Fgets.Area.base, Fgets.cursorPos,
                  Fgets.part, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hB
                rcases hB with rfl | rfl
                · have hIn8 : (stdin + BitVec.ofNat 64 8).toNat + 8 ≤ 0x419000 := by decide
                  exact p.window.injective.apart (by rw [aEq]; omega) (by decide) (.inr (by dsimp only; rw [aEq]; omega))
                · have nEq := toNat_add_ofNat hDstB.2.2 (show filled + restBody.length + 1 < 512 by omega)
                  exact p.window.injective.apart (by rw [aEq]; omega) (Nat.le_trans hSubNul.2 hDstB.2.2)
                    (.inl (by dsimp only; rw [aEq, nEq]; omega))
            rw [hEq, hCopied i hlt1]
            simp only [List.append_assoc, List.getElem_append_left (by omega : i < prefix_.length)]
          · by_cases hlt2 : i < filled + restBody.length + 1
            · have hOff : i - filled < restBody.length + 1 := by omega
              have hAddr : Fgets.dest c + BitVec.ofNat 64 i =
                  (Fgets.dest c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 (i - filled) := by
                rw [bv_add_add_f]; congr 2; omega
              have aEq := toNat_add_ofNat hDstB.2.2 (show i < 512 by omega)
              have hKeepF : memLoad outF.store (Fgets.dest c + BitVec.ofNat 64 i) 8 =
                  memLoad m21 (Fgets.dest c + BitVec.ofNat 64 i) 8 := by
                apply keptF.load (by change _ + 1 ≤ _; rw [aEq]; omega)
                intro r hr
                simp only [Fgets.sliceRanges, Fgets.Slice.range, Fgets.Slice.ptr, Fgets.Area.base, Fgets.cursorPos,
                  Fgets.part, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · have hIn8 : (stdin + BitVec.ofNat 64 8).toNat + 8 ≤ 0x419000 := by decide
                  exact (p.window.injective.of_space kept21.space).apart (by rw [aEq]; omega) (by decide)
                    (.inr (by dsimp only; rw [aEq]; omega))
                · have nEq := toNat_add_ofNat hDstB.2.2 (show filled + restBody.length + 1 < 512 by omega)
                  exact (p.window.injective.of_space kept21.space).apart (by rw [aEq]; omega) (Nat.le_trans hSubNul.2 hDstB.2.2)
                    (.inl (by dsimp only; rw [aEq, nEq]; omega))
              rw [hKeepF, hAddr]
              have hB := bytes21 (i - filled) (by rw [hIdx]; exact hOff)
              have hLoadByte : memLoad m21 ((Fgets.dest c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 (i - filled)) 8 =
                  (memByte m21 ((Fgets.dest c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 (i - filled))).toBitVec := by
                simp [memLoad]
              rw [hLoadByte, hB]
              congr 1
              have hEqIdx : xs[i - filled]'(by omega) = (restBody ++ [10])[i - filled]'(by simp; omega) := by
                simp only [hXsSplit, List.getElem_append_left (show i - filled < (restBody ++ [10]).length by simp; omega)]
              rw [hEqIdx]
              have hEqR : ((prefix_ ++ restBody) ++ [10, 0])[i]'hi = (restBody ++ [10])[i - filled]'(by simp; omega) := by
                have h1 : (prefix_ ++ restBody) ++ [10, 0] = prefix_ ++ ((restBody ++ [10]) ++ [0]) := by
                  simp [List.append_assoc]
                simp only [h1, List.getElem_append_right (by omega : prefix_.length ≤ i), hPrefLen,
                  List.getElem_append_left (by simp; omega : i - filled < (restBody ++ [10]).length)]
              exact hEqR.symm
            · have hEqN : i = filled + restBody.length + 1 := by simp [hPrefLen] at hi; omega
              subst i
              have hPtrEq : Fgets.dest c + BitVec.ofNat 64 (filled + restBody.length + 1) =
                  (Fgets.part .dst (filled + restBody.length + 1) 1).ptr c := rfl
              rw [hPtrEq, nulF]
              have hEq0 : ((prefix_ ++ restBody) ++ [10, 0])[filled + restBody.length + 1]'hi = 0 := by
                have hLen : (prefix_ ++ restBody).length = filled + restBody.length := by simp [hPrefLen]
                rw [List.getElem_append_right (by omega)]
                simp [hLen]
              rw [hEq0]; rfl
        have hSplitLine : phase.remaining l = ((prefix_ ++ restBody) ++ [10]) ++ nextPhase.remaining l := by
          simpa [List.append_assoc] using hSplit
        have hResF : Guide.PipeReadResult l { l.initial with external := c.mem } { l.initial with external := outF.store }
            (Fgets.dest c) (word outF.values 0) (phase.remaining l) nextPhase :=
          .line (pipeInputWindow_of_ext rfl gw.entryWindow) hSplitLine hLineF retDestF hWinF'
        have hDf21 : z21[22] = v[22] :=
          ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen Fgets.lookup rfl path21
        have hDfF : outF.values[22] = z21[22] :=
          Musl.Stdio.Direction.within (f := "fgets") (b := 21) (by decide)
            (by rw [Thread.enter_of_func Fgets.lookup]; rfl) runF
        have hPopF := Guide.LineCall.resume gw.args abiF st
        have hFinalCont := hCont [] outF nextPhase Public.history.empty abiF (hDfF.trans hDf21) hResF pF stdioF
          (taskEntry_of_kept_f kAll task) hSpentF hSentF hFbkF
          (by rw [eqAll]; rfl) (by rw [eqAll])
        simp only [callsObserved, List.flatMap_nil, List.append_nil] at hFinalCont
        obtain ⟨kF, wF, bndF, stepsF, lastF⟩ := runF.under rfl (Guide.readFrames site st)
        have seg21 : CallsSegment L l.tid obs Q (16 + b) acc
            (Fgets.block 21 Img.Fn.fgets.b21 z21 m21 (Guide.readFrames site st)) :=
          (CallsInvariant.steps (fun h => h "fgets" _ 21 _ Fgets.lookup rfl)
            (stepsF.trans (.succ (lastF.trans hPopF) (.zero _))) hFinalCont).mono (by omega : kF + 1 + b ≤ 16 + b)
        obtain ⟨j21, hj21, st21⟩ := path21
        exact (CallsInvariant.steps (fun h => h "fgets" _ 17 _ Fgets.lookup rfl)
          (st21.append (Guide.readFrames site st)) seg21).mono (by rw [← hk]; omega)
      · -- Case B: `xs` has NO LF (`1 ≤ xs.length ≤ restBody.length`); copy `xs`, drain `rpos := rend`, enter `runDrained`
        have hBufExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hBuf.extent
        let d := xs.length
        have hdPos : 0 < d := by dsimp only [d]; rw [hXs]; simp
        have hdLe : d ≤ restBody.length := by omega
        let restBody' := restBody.drop d
        have hRbSplit : restBody = xs ++ restBody' := by
          have h1 := congrArg (List.take d) hBufEq
          rw [List.take_left, List.append_assoc, List.take_append_of_le_length (by omega)] at h1
          rw [h1, List.take_append_drop]
        have hNo10Xs : (10 : UInt8) ∉ xs := fun h => hNo10 (by rw [hRbSplit]; exact List.mem_append_left _ h)
        have hIdx : xs.idxOf 10 = d := idxOf_eq_length_of_not_mem hNo10Xs
        have hCap : (BitVec.ofNat 64 (511 - filled)).toNat = 511 - filled := Nat.mod_eq_of_lt (by omega)
        have hScan := fgetsScanRoom g p stdio.staticIn hBuf
        obtain ⟨w19, m19, path19, regs19, pos19, left19, found19, kept19⟩ :=
          Fgets.scanWindow hBuf hXsNe hScan hRegs hPos hLeft
        have hDf19 : w19[22] = v[22] :=
          ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen Fgets.lookup rfl path19
        have hMiss0 : word w19 0 = 0 := by
          rw [found19, hIdx]; dsimp only [d]; simp [Memchr.answer]
        have hCur19 (off : Nat) (ho : off = 8 ∨ off = 16) : field m19 stdin off 64 = field m stdin off 64 := by
          have hInHi : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases ho with rfl | rfl <;> decide
          apply kept19.load (by rcases ho with rfl | rfl <;> decide)
          intro r hr
          simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> exact p.window.injective.apart (by rcases ho with rfl | rfl <;> decide) (by dsimp only; omega) (.inl (by dsimp only; omega))
        have hCopy19 : Fgets.CopyRoom c m19 d (field m stdin 8 64) (Fgets.dest c + BitVec.ofNat 64 filled) := by
          have hC0 := fgetsCopyRoom g p stdio.staticIn hBuf (filled := filled) (n := d) hdPos (Nat.le_refl d) (by omega)
          exact ⟨hC0.injective.of_space kept19.space, kept19.readable hC0.pos, kept19.readable hC0.read,
            kept19.writable hC0.write, kept19.readable hC0.src, kept19.writable hC0.dst,
            hC0.separate, hC0.returnApart, hC0.sourceApart⟩
        have hEnd19 : field m19 stdin 16 64 = field m stdin 8 64 + BitVec.ofNat 64 d := by
          rw [hCur19 16 (.inr rfl)]
          have hExt := congrArg (BitVec.ofNat 64) hBuf.extent
          simpa only [BitVec.ofNat_toNat, BitVec.ofNat_add, BitVec.setWidth_eq] using hExt
        obtain ⟨w12, m12, path12, regs12, pos12, left12, cnt12, kept12, bytes12⟩ :=
          Fgets.copyMiss hCopy19 hdPos (by rw [hCap]; omega) (by rw [hCap]; omega)
            regs19 pos19 left19 hMiss0 (hCur19 8 (.inl rfl)) (kept19.readable (stdio.staticIn.readable.sub (by decide) (by decide)))
            hEnd19 (hDf19 ▸ hDf)
        have hDf12 : w12[22] = v[22] :=
          (ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen Fgets.lookup rfl path12).trans hDf19
        have kTo12 := kept19.trans kept12
        have hDstMissSub : Within (Fgets.dest c + BitVec.ofNat 64 filled, d) (Fgets.dest c, 512) := by
          have aEq := toNat_add_ofNat hDstB.2.2 (show filled < 512 by omega)
          unfold Within; dsimp only; rw [aEq]; omega
        have hDM1 : (Fgets.dest c).toNat ≤ (Fgets.dest c + BitVec.ofNat 64 filled).toNat := hDstMissSub.1
        have hCur12 (off : Nat) (ho : off = 8 ∨ off = 16) : field m12 stdin off 64 = field m stdin off 64 := by
          have hInHi : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases ho with rfl | rfl <;> decide
          have hStep : field m12 stdin off 64 = field m19 stdin off 64 := by
            apply kept12.load (by rcases ho with rfl | rfl <;> decide)
            intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact (p.window.injective.of_space kept19.space).apart (by rcases ho with rfl | rfl <;> decide) (by dsimp only; omega) (.inl (by dsimp only; omega))
            · exact (p.window.injective.of_space kept19.space).apart (by rcases ho with rfl | rfl <;> decide) (Nat.le_trans hDstMissSub.2 hDstB.2.2)
                (.inl (by dsimp only; omega))
          exact hStep.trans (hCur19 off ho)
        have hDrainedEnd12 : field m12 stdin 8 64 + BitVec.ofNat 64 d = field m12 stdin 16 64 := by
          rw [hCur12 8 (.inl rfl), hCur12 16 (.inr rfl)]
          have hExt := congrArg (BitVec.ofNat 64) hBuf.extent
          simpa only [BitVec.ofNat_toNat, BitVec.ofNat_add, BitVec.setWidth_eq] using hExt.symm
        obtain ⟨w28, path28, regs28, pos28, left28, df28, k28, h8_28, h16_28⟩ :=
          fgetsMissToB28 (s := Guide.readFrames site st)
            (kTo12.readable (stdio.staticIn.readable.sub (by decide) (by decide)))
            (kTo12.writable (stdio.staticIn.writable.sub (by decide) (by decide)))
            (kTo12.readable (stdio.staticIn.readable.sub (by decide) (by decide)))
            ((p.window.injective.of_space kTo12.space).apart (by decide) (by decide) (by unfold NumDisjoint; decide))
            hDrainedEnd12 (by omega) regs12 pos12 left12 cnt12
        let m28 := memStore m12 (stdin + 8) (field m12 stdin 16 64)
        have kAll := kTo12.trans k28
        have hAllW : ∀ r ∈ (Fgets.scanWrites c ++ [(Fgets.scratch c, 8), (Fgets.dest c + BitVec.ofNat 64 filled, d)]) ++ [(stdin + 8, 8)],
            ChatLocalWrite entry r ∧
            (((mainBase entry + 968).toNat - 32712 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (c.rsp - 48).toNat) ∨
              Within r (Fgets.dest c, 512) ∨ Within r (stdin, Musl.Stdio.fileBytes) ∨
              Within r (0x4177e0, 1032) ∨ Within r (0x4180ac, 4)) := by
          intro r hr
          rcases List.mem_append.mp hr with hA | hB
          · rcases List.mem_append.mp hA with h1 | h2
            · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl
              · have sf := p.belowChatSp_facts (w := (Fgets.scratch c, 8)) (k := 3440) (by decide) (by decide) (by dsimp only; decide) hScrEq
                exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
              · have sf := p.belowChatSp_facts (w := (Fgets.scratch c - 8, 8)) (k := 3448) (by decide) (by decide) (by dsimp only; decide) hScr8Eq
                exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · have sf := p.belowChatSp_facts (w := (Fgets.scratch c, 8)) (k := 3440) (by decide) (by decide) (by dsimp only; decide) hScrEq
                exact ⟨sf.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
              · exact ⟨g.destSub_localWrite p (by omega), .inr (.inl hDstMissSub)⟩
          · obtain rfl := List.mem_singleton.mp hB
            exact ⟨.inr (.inl (by unfold Within; decide)), .inr (.inr (.inl (by unfold Within; decide)))⟩
        have hFbk28 : FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) m m28 :=
          FgetsBytesKept.of_kept p kAll (fun r hr => (hAllW r hr).2) hSpB.2.2 hDstB.2.2
        have hInOther : ∀ off bits, (off = 0 ∧ bits = 32) ∨ (16 ≤ off ∧ 0 < bits / 8 ∧ off + bits / 8 ≤ Musl.Stdio.fileBytes) →
            field m28 stdin off bits = field m stdin off bits := by
          intro off bits ho
          have hFitIn : off + bits / 8 ≤ Musl.Stdio.fileBytes := by rcases ho with ⟨rfl, rfl⟩ | ⟨_, _, h⟩; decide; exact h
          have hPosIn : 0 < bits / 8 := by rcases ho with ⟨rfl, rfl⟩ | ⟨_, h, _⟩; decide; exact h
          have addr := toNat_add_ofNat (a := stdin) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
          have hInHi : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
          apply kAll.load (by rw [addr]; have : stdin.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := (by decide); omega)
          intro r hr
          rcases List.mem_append.mp hr with hA | hB
          · rcases List.mem_append.mp hA with h1 | h2
            · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl <;> exact p.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [addr]; omega))
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact p.window.injective.apart (by rw [addr]; omega) (by dsimp only; omega) (.inl (by dsimp only; rw [addr]; omega))
              · exact p.window.injective.apart (by rw [addr]; omega) (Nat.le_trans hDstMissSub.2 hDstB.2.2)
                  (.inl (by dsimp only; rw [addr]; omega))
          · obtain rfl := List.mem_singleton.mp hB
            have hDisj8 : NumDisjoint (stdin + BitVec.ofNat 64 off, bits / 8) (stdin + 8, 8) := by
              rcases ho with ⟨rfl, rfl⟩ | ⟨h16, _, _⟩
              · unfold NumDisjoint; decide
              · exact .inr (by dsimp only; rw [addr]; have : (stdin + 8 : Ptr).toNat = stdin.toNat + 8 := (by decide); omega)
            exact p.window.injective.apart (by rw [addr]; omega) (by decide) hDisj8
        have hRep28 : FileRep m28 stdin .stdin := by
          apply stdio.staticIn.ofReadWindow kAll.space (by rw [hInOther 0 32 (.inl ⟨rfl, rfl⟩)]; exact stdio.staticIn.flags)
          · rw [h8_28, h16_28, hCur12 16 (.inr rfl)]
            rcases stdio.staticIn.readBounds with ⟨h0, h1⟩ | ⟨r1, r2, r3⟩
            · left; exact ⟨h1, h1⟩
            · right; exact ⟨Nat.le_trans r1 r2, Nat.le_refl _, r3⟩
          · rintro (h | h) <;> cases h
          · intro off bits ⟨h24, hp, hf⟩; exact hInOther off bits (.inr ⟨by omega, hp, hf⟩)
        have hSent28 : Prompt.Sentinel m28 (Fgets.dest c) := by
          unfold Prompt.Sentinel
          have hD511 : (Fgets.dest c + 511).toNat = (Fgets.dest c).toNat + 511 :=
            toNat_add_ofNat hDstB.2.2 (by decide : 511 < 512)
          have hEq : memLoad m28 (Fgets.dest c + 511) 8 = memLoad m (Fgets.dest c + 511) 8 := by
            apply kAll.load (by change _ + 1 ≤ _; rw [hD511]; omega)
            intro r hr
            rcases List.mem_append.mp hr with hA | hB
            · rcases List.mem_append.mp hA with h1 | h2
              · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
                rcases h1 with rfl | rfl <;> exact p.window.injective.apart (by rw [hD511]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hD511]; omega))
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                · exact p.window.injective.apart (by rw [hD511]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [hD511]; omega))
                · have fEq := toNat_add_ofNat hDstB.2.2 (show filled < 512 by omega)
                  exact p.window.injective.apart (by rw [hD511]; omega) (Nat.le_trans hDstMissSub.2 hDstB.2.2)
                    (.inr (by dsimp only; rw [hD511, fEq]; omega))
            · obtain rfl := List.mem_singleton.mp hB
              have hIn8 : (stdin + 8 : Ptr).toNat + 8 ≤ 0x419000 := by decide
              exact p.window.injective.apart (by rw [hD511]; omega) (by decide) (.inr (by dsimp only; rw [hD511]; omega))
          exact hEq.trans hSent
        have hUsrSent28 : memLoad m28 (Alloc.sp (chatCaller entry) + 1167) 8 = 0 := by
          by_cases hSame : Fgets.dest c + 511 = Alloc.sp (chatCaller entry) + 1167
          · exact hSame ▸ hSent28
          · have hU : Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
              rw [chatCaller_sp_eq]; exact bv_sub_add_f _ 3352 1167 (by decide)
            have hUNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
              rw [hU]; exact p.window.at_ (by decide : 2185 ≤ 32712)
            have hD511 : Fgets.dest c + 511 = (mainBase entry + 968) - BitVec.ofNat 64 (dstOff - 511) := by
              rw [g.hDst]; exact bv_sub_add_f _ dstOff 511 (by omega)
            have hNot2696 : dstOff ≠ 2696 := by intro hEq; subst hEq; apply hSame; rw [hD511, hU]
            exact (hFbk28.loadAboveOutsideDest p hSpB.2.1 (by omega) (by change _ + 1 ≤ _; omega) (.inr (by omega))).trans p.userSentinel
        have hEof28 : (field m28 stdin 0 32 &&& (16 : BitVec 32)) ≠ 0 →
            Spec.Llama2c.pipeBytes { l.initial with external := m28 } l.ports.source = [] ∧
            field m28 stdin 8 64 = field m28 stdin 16 64 := by
          rw [hInOther 0 32 (.inl ⟨rfl, rfl⟩)]
          intro hNz
          have hEq := (p.stdinEof hNz).2
          have hExt := hBufExt; rw [hEq] at hExt; dsimp only [d] at hdPos; omega
        have p28 : ChatPersistent l entry m28 :=
          p.afterLocalWritesWith kAll (fun r hr => (hAllW r hr).1) hEof28 hUsrSent28
        have kAll28 : KeptBytes m m28
            ((Fgets.scanWrites c ++ [(Fgets.scratch c, 8), (Fgets.dest c + BitVec.ofNat 64 filled, d)]) ++ [(stdin + 8, 8)]) := kAll
        obtain ⟨_, eqAll28⟩ := kAll28.eq
        have hPipes28 : PipeFrame l { l.initial with external := m28 } := by
          rw [eqAll28]; exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
            stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
        have hSplit28 : phase.remaining l = (prefix_ ++ xs) ++ ((restBody' ++ [10]) ++ nextPhase.remaining l) := by
          simpa [hRbSplit, List.append_assoc] using hSplit
        have hWin28 : PipeInputWindow l { l.initial with external := m28 } ((restBody' ++ [10]) ++ nextPhase.remaining l) := by
          refine ⟨[], ⟨by rw [h8_28, h16_28]; simp, by simp, by simp⟩, ?_⟩
          rw [List.nil_append]
          have hPB : Spec.Llama2c.pipeBytes { l.initial with external := m28 } l.ports.source =
              Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.source := by
            simp [Spec.Llama2c.pipeBytes, KernelData.pipe?, eqAll28]
          rw [hPB]
          rw [hRbSplit, List.append_assoc, List.append_assoc] at hBufEq
          simpa [List.append_assoc] using List.append_cancel_left hBufEq
        obtain ⟨stdio28, hSpent28⟩ := stdioInv_of_fgetsKept p stdio hFbk28 hDstB.1 kAll.space hPipes28
          (by simp [KernelData.pipe?, eqAll28]) hRep28 (stdinWindow_of_suffix hSplit28 hWin28)
        have hFrame28 : Fgets.ExitFrame c m28 := hFrame.kept kAll (fun i hi r hr => by
          have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
            rw [g.slot_eq i]; exact p.window.at_ (by omega)
          rcases List.mem_append.mp hr with hA | hB
          · rcases List.mem_append.mp hA with h1 | h2
            · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl <;> exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
              · exact p.window.injective.apart (by omega) (Nat.le_trans hDstMissSub.2 hDstB.2.2)
                  (.inl (by dsimp only; omega))
          · obtain rfl := List.mem_singleton.mp hB
            have hIn8 : (stdin + 8 : Ptr).toNat + 8 ≤ 0x419000 := by decide
            exact p.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega)))
        have hCop28 : ∀ i (hi : i < filled + d),
            memLoad m28 (Fgets.dest c + BitVec.ofNat 64 i) 8 = ((prefix_ ++ xs)[i]'(by simp [hPrefLen]; omega)).toBitVec := by
          intro i hi
          have aEq := toNat_add_ofNat hDstB.2.2 (show i < 512 by omega)
          by_cases hlt : i < filled
          · have hEq : memLoad m28 (Fgets.dest c + BitVec.ofNat 64 i) 8 =
                memLoad m (Fgets.dest c + BitVec.ofNat 64 i) 8 := by
              apply kAll.load (by change _ + 1 ≤ _; rw [aEq]; omega)
              intro r hr
              rcases List.mem_append.mp hr with hA | hB
              · rcases List.mem_append.mp hA with h1 | h2
                · simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at h1
                  rcases h1 with rfl | rfl <;> exact p.window.injective.apart (by rw [aEq]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [aEq]; omega))
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases h2 with rfl | rfl
                  · exact p.window.injective.apart (by rw [aEq]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [aEq]; omega))
                  · have fEq := toNat_add_ofNat hDstB.2.2 (show filled < 512 by omega)
                    exact p.window.injective.apart (by rw [aEq]; omega) (Nat.le_trans hDstMissSub.2 hDstB.2.2)
                      (.inl (by dsimp only; rw [aEq, fEq]; omega))
              · obtain rfl := List.mem_singleton.mp hB
                have hIn8 : (stdin + 8 : Ptr).toNat + 8 ≤ 0x419000 := by decide
                exact p.window.injective.apart (by rw [aEq]; omega) (by decide) (.inr (by dsimp only; rw [aEq]; omega))
            rw [hEq, hCopied i hlt, List.getElem_append_left (by omega)]
          · have hKeep28 : memLoad m28 (Fgets.dest c + BitVec.ofNat 64 i) 8 =
                memLoad m12 (Fgets.dest c + BitVec.ofNat 64 i) 8 := by
              apply k28.load (by change _ + 1 ≤ _; rw [aEq]; omega)
              intro r hr; obtain rfl := List.mem_singleton.mp hr
              have hIn8 : (stdin + 8 : Ptr).toNat + 8 ≤ 0x419000 := by decide
              exact (p.window.injective.of_space kTo12.space).apart (by rw [aEq]; omega) (by decide) (.inr (by dsimp only; rw [aEq]; omega))
            rw [hKeep28]
            have hAddr : Fgets.dest c + BitVec.ofNat 64 i =
                (Fgets.dest c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 (i - filled) := by
              rw [bv_add_add_f]; congr 2; omega
            rw [hAddr]
            have hB12 := bytes12 (i - filled) (by omega)
            have hB19 : memByte m19 (field m stdin 8 64 + BitVec.ofNat 64 (i - filled)) =
                memByte m (field m stdin 8 64 + BitVec.ofNat 64 (i - filled)) := by
              have hRepM : FileRep m stdin .stdin := stdio.staticIn
              have hLB := ChatPersistent.stdinLiveByteBound hRepM (i := i - filled) (by rw [hBufExt]; omega)
              apply kept19.bytes _ (Nat.lt_of_lt_of_le (by omega) (by decide : 0x419000 ≤ Memory.userLimit))
              intro r hr
              simp only [Fgets.scanWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> exact p.apartFromStatic hLB ⟨by dsimp only; omega, by dsimp only; omega⟩
            have hLoadByte : memLoad m12 ((Fgets.dest c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 (i - filled)) 8 =
                (memByte m12 ((Fgets.dest c + BitVec.ofNat 64 filled) + BitVec.ofNat 64 (i - filled))).toBitVec := by
              simp [memLoad]
            rw [hLoadByte, hB12, hB19]
            have hViewByte := hBuf.bytes (i - filled) (by omega)
            have hMByte : (memByte m (field m stdin 8 64 + BitVec.ofNat 64 (i - filled))).toBitVec =
                (xs[i - filled]'(by omega)).toBitVec := by
              simpa [memLoad] using hViewByte
            rw [hMByte, List.getElem_append_right (by omega)]
            simp [hPrefLen]
        have hSub := runDrained (filled' := filled + d) (prefix' := prefix_ ++ xs) (restBody' := restBody')
          (v' := w28) (m' := m28)
          (by simp [restBody']; omega) (by simp [hPrefLen, d]) (by simp [restBody']; omega)
          hSplit28 (by simpa [hRbSplit, List.append_assoc] using hNo0)
          (fun h => hNo10 (by rw [hRbSplit]; exact List.mem_append_right _ h))
          hCop28 p28 stdio28 (taskEntry_of_kept_f kAll task) hFrame28 regs28 pos28 left28
          (df28.trans hDf12) (h8_28.trans h16_28.symm) hWin28 hSent28 hSpent28 hFbk28
          (by rw [eqAll28]; rfl) (by rw [eqAll28])
        obtain ⟨j19, hj19, st19⟩ := path19
        obtain ⟨j12, hj12, st12⟩ := path12
        obtain ⟨j28, hj28, st28⟩ := path28
        have hAllPath := ((st19.append (Guide.readFrames site st)).trans
          (st12.append (Guide.readFrames site st))).trans st28
        have hRbLen : restBody'.length = k - d := by simp [restBody', hk]
        exact (CallsInvariant.steps (fun h => h "fgets" _ 17 _ Fgets.lookup rfl) hAllPath hSub).mono
          (by rw [hIdx] at hj19; rw [hRbLen]; omega)

/-- Uniform instruction-step budget for any pipe-backed `fgets` call in chat
    (from `Fgets.block 17` to `Guide.LineCall.result`). -/
def fgetsPipeBudget : Nat := 127660

/-- Complete `fgets` call from `Fgets.block 17` (reached by `guideToReadLoop`)
    to `Guide.LineCall.result`, preserving `ChatPersistent`, `PipeStdioInv`,
    `CallsTaskEntry`, `Loop.pipeSpent`, `Prompt.Sentinel`, `FgetsBytesKept`,
    and the direction flag across every reachable input phase and kernel split. -/
theorem pipeReadAtGateway {l entry H c dstOff site m0 v0 st u} {phase : ChatInputPhase}
    {K : Knows} (L : Lifting Img.image K)
    {α : Type} (obs : KernelState → Decision → List α)
    {Q : List α → Thread KernelData → Prop} {acc : List α} {b : Nat}
    (g : FgetsGeom entry c dstOff)
    (gw : Guide.PipeGateway l (FileHeap.owns H) (phase.remaining l) site { l.initial with external := m0 } v0 st c u)
    (p : ChatPersistent l entry (Fgets.pushed c))
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := Fgets.pushed c })
    (task : CallsTaskEntry (Fgets.pushed c) l.tid)
    (hSent : Prompt.Sentinel (Fgets.pushed c) (Fgets.dest c))
    (hDf : (u[22]'(by decide)).get 1 = 0)
    (hCont : ∀ rs (out : CFG.Output Value KernelData Reg.count) nextPhase,
      Public.history.holds rs → c.Returns out → out.values[22] = u[22] →
      Guide.PipeReadResult l { l.initial with external := c.mem } { l.initial with external := out.store }
        (Fgets.dest c) (word out.values 0) (phase.remaining l) nextPhase →
      ChatPersistent l entry out.store →
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := out.store } →
      CallsTaskEntry out.store l.tid →
      Loop.pipeSpent l out.store = Loop.pipeSpent l (Fgets.pushed c) →
      Prompt.Sentinel out.store (Fgets.dest c) →
      FgetsBytesKept entry (c.rsp - 48) (Fgets.dest c) (Fgets.pushed c) out.store →
      out.store.currentSpace? = (Fgets.pushed c).currentSpace? →
      out.store.fileSystem = (Fgets.pushed c).fileSystem →
      CallsSegment L l.tid obs Q b (acc ++ callsObserved obs rs)
        (Guide.LineCall.result site out.values out.store st)) :
    CallsSegment L l.tid obs Q (fgetsPipeBudget + b) acc
      (Fgets.block 17 Img.Fn.fgets.b17 u (Fgets.pushed c) (Guide.readFrames site st)) := by
  have hFrame0 : Fgets.ExitFrame c (Fgets.pushed c) := by
    have hNz : ∀ x ∈ Fgets.allSpills c, x.1 ≠ 0 := by
      intro x hx
      simp only [Fgets.allSpills, Fgets.spills, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
    have hNzP : ∀ x ∈ Fgets.spills c, x.1 ≠ 0 := by
      intro x hx
      simp only [Fgets.spills, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide
    refine ⟨fun i _ => (Fgets.pushed_frame c).readable (gw.layout.room.read i), fun i hi => ?_, gw.args.canReturn.2⟩
    have h1 := StackWords.save_load c gw.layout.room i (Fgets.spills c) c.mem rfl hNzP
    have h2 : StackWords.readSaved i (Fgets.spills c) (memLoad c.mem (StackWords.slot c i) 64) =
        StackWords.readSaved i (Fgets.allSpills c) (memLoad c.mem (StackWords.slot c i) 64) := by
      have hiLt : i.val ≠ 10 := by omega
      have hNe : i ≠ (10 : Fgets.Slot) := fun he => hiLt (congrArg Fin.val he)
      simp [Fgets.allSpills, Fgets.spills, StackWords.readSaved, hNe]
    exact h1.trans h2
  have hWin0 : PipeInputWindow l { l.initial with external := Fgets.pushed c } (phase.remaining l) :=
    pipeInputWindow_of_ext rfl gw.window
  rcases phaseRemaining_decomp l phase with hEmpty | ⟨body, nextPhase, hSplit, hLen, hNo0, hNo10⟩
  · exact (pipeReadEmpty L obs g gw hEmpty p stdio task hFrame0 gw.regs gw.dest gw.capacity
      (hEmpty ▸ hWin0) hSent hCont).mono (by unfold fgetsPipeBudget; omega)
  · exact (pipeReadLoop L obs g gw body.length (filled := 0) (prefix_ := []) (restBody := body)
      rfl rfl (by omega) (by simpa using hSplit) (by simpa using hNo0) hNo10
      (fun _ hi => (Nat.not_lt_zero _ hi).elim) p stdio task hFrame0 gw.regs
      (by simpa using gw.dest) (by simpa using gw.capacity) hDf (hSplit ▸ hWin0) hSent hCont).mono
      (by unfold fgetsPipeBudget; omega)

end ProvableZdr.Llama2c.ChatLoop
