import ProvableZdr.Llama2c.Musl.Fmt.Scan.Mem
import ProvableZdr.Llama2c.Musl.Fn.CString
import ProvableZdr.Llama2c.Musl.Fn.MemchrSpan
import ProvableZdr.Llama2c.Musl.Fmt.Readable

/-! # vsscanf's string FILE

`vsscanf(s, fmt, ap)` builds a FILE on its stack with `buf = cookie = s`,
`read = string_read` and every other field zero, except `lock = -1`. The fields
the release path reads are described by `Live`; the fields that change are an
`SF`. The source string is a `Piece`: a C string at a nonzero address. `memchr`
reads whole aligned words; those are readable because readability is per page
(`Fmt.readable_aligned8`). -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

/-- `string_read` in the frozen ELF. -/
abbrev stringReadAddr : BitVec 64 := 0x40bec5

/-- The fields of the string FILE that change on the release path. -/
structure SF where
  rpos : BitVec 64
  rend : BitVec 64
  mode : BitVec 32
  cookie : BitVec 64
  shend : BitVec 64
  shlim : BitVec 64
  shcnt : BitVec 64

/-- The string FILE at `p` over the source `src` in the state `s`. -/
structure Live (m : KernelData) (p src : BitVec 64) (s : SF) : Prop where
  flags : memLoad m p 32 = 0#32
  rpos : memLoad m (p + 8#64) 64 = s.rpos
  rend : memLoad m (p + 16#64) 64 = s.rend
  wpos : memLoad m (p + 40#64) 64 = 0#64
  wbase : memLoad m (p + 56#64) 64 = 0#64
  read : memLoad m (p + 64#64) 64 = 4243141#64
  buf : memLoad m (p + 88#64) 64 = src
  size : memLoad m (p + 96#64) 64 = 0#64
  mode : memLoad m (p + 136#64) 32 = s.mode
  lock : memLoad m (p + 140#64) 32 = 4294967295#32
  cookie : memLoad m (p + 152#64) 64 = s.cookie
  shend : memLoad m (p + 184#64) 64 = s.shend
  shlim : memLoad m (p + 192#64) 64 = s.shlim
  shcnt : memLoad m (p + 200#64) 64 = s.shcnt

theorem stringReadAddr_eq : stringReadAddr = 4243141#64 := rfl

/-- The source string. -/
structure Piece (m : KernelData) (src : BitVec 64) (bs : List UInt8) : Prop where
  nonnull : 0 < src.toNat
  str : CString m src bs

theorem aligned_toNat {p : BitVec 64} (h : Memchr.aligned p) : p.toNat % 8 = 0 := by
  unfold Memchr.aligned at h
  rw [← BitVec.toNat_inj] at h
  change (p.toNat % 256 &&& (2 ^ 3 - 1)) = 0 at h
  rw [Nat.and_two_pow_sub_one_eq_mod] at h
  omega

namespace Piece
variable {m m' : KernelData} {src : BitVec 64} {bs : List UInt8}

theorem low (h : Piece m src bs) : src.toNat + (bs.length + 1) ≤ Memory.userLimit := h.str.2.1.1

/-- Byte `i` of the string (its NUL at `i = bs.length`). -/
theorem byte (h : Piece m src bs) (i : Nat) (hi : i < bs.length + 1) :
    memLoad m (src + BitVec.ofNat 64 i) 8 = ((bs ++ [0])[i]'(by simpa using hi)).toBitVec :=
  h.str.2.2 i (by simpa using hi)

theorem readByte (h : Piece m src bs) (i : Nat) (hi : i < bs.length + 1) :
    Readable m (src + BitVec.ofNat 64 i) 1 := by
  have := toNat_add_ofNat h.low hi
  exact h.str.2.1.sub (by omega) (by omega)

/-- The aligned words `memchr` reads up to the NUL. -/
theorem words (h : Piece m src bs) : ∀ j ≤ bs.length, Memchr.aligned (src + BitVec.ofNat 64 j) →
    Readable m (src + BitVec.ofNat 64 j) 8 :=
  fun j hj a => readable_aligned8 (h.readByte j (by omega)) (aligned_toNat a)

/-- The string survives writes apart from it. -/
theorem kept (h : Piece m src bs) {W : List Range} (k : KeptBytes m m' W)
    (apart : ∀ w ∈ W, Apart m src (bs.length + 1) w.1 w.2) : Piece m' src bs := by
  refine ⟨h.nonnull, ⟨h.str.1, k.readable h.str.2.1, fun i hi => ?_⟩⟩
  have hi' : i < bs.length + 1 := by simpa using hi
  have low := h.low
  have addr : (src + BitVec.ofNat 64 i).toNat = src.toNat + i := toNat_add_ofNat low hi'
  have sub : ∀ w ∈ W, Apart m (src + BitVec.ofNat 64 i) (8 / 8) w.1 w.2 := fun w hw =>
    ((apart w hw).symm.sub low (b := src + BitVec.ofNat 64 i) (k := 1) (by rw [addr]; omega)
      (by rw [addr]; omega)).symm
  rw [k.load (by rw [addr]; omega) sub]
  exact h.str.2.2 i hi

end Piece

end ProvableZdr.Llama2c.Musl.Fmt.Scan

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

/-- memchr's view of the string from offset `pos`: the NUL `min (|s| - pos) 257`
bytes on, or none in the 257 bytes searched. -/
theorem Piece.span {m : KernelData} {src : BitVec 64} {bs : List UInt8} (h : Piece m src bs) {pos : Nat}
    (hp : pos ≤ bs.length) :
    Memchr.Span m (src + BitVec.ofNat 64 pos) 257 (min (bs.length - pos) 257) 0 := by
  refine ⟨by omega, fun i hi _ => ?_, fun i hi a _ => ?_, fun i hi => ?_, fun hd => ?_⟩
  · rw [Memchr.addOffset]; exact h.readByte _ (by omega)
  · rw [Memchr.addOffset] at a ⊢; exact h.words _ (by omega) a
  · rw [Memchr.addOffset, h.byte _ (by omega)]
    have lt : pos + i < bs.length := by omega
    rw [List.getElem_append_left lt]
    intro z
    have : bs[pos + i] = 0 := UInt8.toBitVec_inj.mp (z.trans rfl)
    exact h.str.1 (this ▸ List.getElem_mem lt)
  · have e : pos + min (bs.length - pos) 257 = bs.length := by omega
    rw [Memchr.addOffset, e, h.byte _ (by omega)]
    simp

end ProvableZdr.Llama2c.Musl.Fmt.Scan

namespace ProvableZdr.Llama2c.Musl.Fmt.Region
open Scan

/-- Extend a region's footprint by a store inside it. -/
theorem keptStore {m₀ m : KernelData} {B : BitVec 64} {n : Nat} (f : Region m₀ B n)
    {W : List Range} (h : KeptBytes m₀ m W) (mem : (B, n) ∈ W) {a : BitVec 64} {w : Nat} (v : BitVec w)
    (ha : a.toNat + w / 8 ≤ n ∧ 0 < w / 8) : KeptBytes m₀ (memStore m (B + a) v) W := by
  have addr := toNat_add_ofNat f.read.1 (show a.toNat < n by omega)
  rw [ofNat_toNat64] at addr
  exact h.extend (KeptBytes.store _ _ _) mem (by omega) (by omega) f.read.1

theorem keptStore0 {m₀ m : KernelData} {B : BitVec 64} {n : Nat} (f : Region m₀ B n)
    {W : List Range} (h : KeptBytes m₀ m W) (mem : (B, n) ∈ W) {w : Nat} (v : BitVec w)
    (ha : w / 8 ≤ n ∧ 0 < w / 8) : KeptBytes m₀ (memStore m B v) W := by
  have := f.keptStore h mem (a := 0) v (by simpa using ha)
  simpa using this

end ProvableZdr.Llama2c.Musl.Fmt.Region

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

/-- A load in a region apart from a one-range footprint. -/
theorem _root_.ProvableZdr.Llama2c.KeptBytes.loadL {m₀ m : KernelData} {x : BitVec 64} {len : Nat} (k : KeptBytes m₀ m [(x, len)])
    {B : BitVec 64} {n : Nat} (f : Region m₀ B n) (sep : Apart m₀ x len B n) {a : BitVec 64} {w : Nat}
    (h : a.toNat + w / 8 ≤ n ∧ 0 < w / 8) : memLoad m (B + a) w = memLoad m₀ (B + a) w := by
  have r := f.rdL (a := a) rfl ⟨h.1, h.2⟩
  refine k.load r.1 (fun r' hr => ?_)
  rw [List.mem_singleton] at hr; subst hr
  have := f.apartOut sep a.toNat (w / 8) h.1 h.2
  rw [ofNat_toNat64] at this
  exact this.symm

theorem _root_.ProvableZdr.Llama2c.KeptBytes.loadL0 {m₀ m : KernelData} {x : BitVec 64} {len : Nat} (k : KeptBytes m₀ m [(x, len)])
    {B : BitVec 64} {n : Nat} (f : Region m₀ B n) (sep : Apart m₀ x len B n) {w : Nat}
    (h : w / 8 ≤ n ∧ 0 < w / 8) : memLoad m B w = memLoad m₀ B w := by
  have := k.loadL f sep (a := 0) (w := w) (by simpa using h)
  simpa using this

/-- Every range of `W` lies in a range of `W'`. -/
theorem _root_.ProvableZdr.Llama2c.KeptBytes.widen {m₀ m : KernelData} {W W' : List Range} (h : KeptBytes m₀ m W)
    (sub : ∀ w ∈ W, ∃ w' ∈ W', w'.1.toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ w'.1.toNat + w'.2 ∧
      w'.1.toNat + w'.2 ≤ Memory.userLimit) : KeptBytes m₀ m W' :=
  (KeptBytes.refl m₀ W').absorb h sub

/-- Stores into the regions of `W`, outermost first. -/
macro "kept_chain " f:term : tactic => `(tactic|
  repeat' (first
    | exact KeptBytes.refl _ _
    | assumption
    | refine Region.keptStore $f ?_ (by simp) _ (by decide)
    | refine Region.keptStore0 $f ?_ (by simp) _ (by decide)))

macro "kept_chain2 " f:term "," g:term : tactic => `(tactic|
  repeat' (first
    | exact KeptBytes.refl _ _
    | assumption
    | refine Region.keptStore $f ?_ (by simp) _ (by decide)
    | refine Region.keptStore0 $f ?_ (by simp) _ (by decide)
    | refine Region.keptStore $g ?_ (by simp) _ (by decide)
    | refine Region.keptStore0 $g ?_ (by simp) _ (by decide)))

end ProvableZdr.Llama2c.Musl.Fmt.Scan

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

/-- A load in a frame, past a footprint made of the FILE and frame ranges apart
from the load. -/
theorem _root_.ProvableZdr.Llama2c.KeptBytes.loadFrame {m₀ m : KernelData} {W : List Range} (k : KeptBytes m₀ m W)
    {B p : BitVec 64} {N : Nat} (s : Sep m₀ p 232 B N) {a : BitVec 64} {r : Nat}
    (ha : a.toNat + r / 8 ≤ N ∧ 0 < r / 8)
    (hW : ∀ w ∈ W, w = (p, 232) ∨ ∃ o : BitVec 64, w.1 = B + o ∧ o.toNat + w.2 ≤ N ∧
      (a.toNat + r / 8 ≤ o.toNat ∨ o.toNat + w.2 ≤ a.toNat)) :
    memLoad m (B + a) r = memLoad m₀ (B + a) r := by
  have rd := s.right.rdL (a := a) rfl ha
  refine k.load rd.1 (fun w hw => ?_)
  rcases hW w hw with rfl | ⟨o, ho, hb, hd⟩
  · have := s.right.apartOut s.apart.symm.symm a.toNat (r / 8) ha.1 ha.2
    rw [ofNat_toNat64] at this; exact this.symm
  · rw [ho]
    by_cases z : w.2 = 0
    · intro i _ j hj; omega
    · have := s.right.apartAt a.toNat (r / 8) o.toNat w.2 ha.1 hb ha.2 (by omega) hd
      rwa [ofNat_toNat64, ofNat_toNat64] at this

end ProvableZdr.Llama2c.Musl.Fmt.Scan
