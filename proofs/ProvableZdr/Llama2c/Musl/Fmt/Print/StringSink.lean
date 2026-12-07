import ProvableZdr.Llama2c.Musl.Fmt.Print.StringDirect
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringFitting
import ProvableZdr.Llama2c.Musl.Fmt.Print.VsnprintfFile

/-! # The string FILE as a byte sink

Inside the emitting `printf_core`, vsnprintf's FILE lives at `B+848` in the
sprintf scratch frame `B = rsp-1320`. Its cookie is at `B+832` and the
temporary buffer installed by vfprintf at `B+512`. The logical stream is the
committed destination prefix followed by the pending buffer bytes. -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

abbrev snBuffer (B : BitVec 64) := B+512#64

/-- Committed destination bytes followed by the pending buffer span. The
cookie cursor is read through the FILE's cookie field. -/
def snBytes (D F : BitVec 64) (m : KernelData) : List UInt8 :=
  chunk m D (memLoad m (field m F 152 64) 64-D).toNat ++
    chunk m (field m F 56 64) (field m F 40 64-field m F 56 64).toNat

def stringSink (D : BitVec 64) : FileSink where
  Emits F bs m m' := snBytes D F m'=snBytes D F m++bs
  nil _ _ := (List.append_nil _).symm
  append first next := by rw [next,first,List.append_assoc]

/-- The string FILE between writer calls: `k` bytes committed to the
destination, `q` pending in the 80-byte buffer, and room for all `L`
payload bytes and the NUL. -/
structure SnFile (B D : BitVec 64) (L k q : Nat) (m : KernelData) : Prop where
  frame : Region m B 1328
  out : Region m D (L+1)
  apart : Apart m D (L+1) B 1328
  fit : k+q≤L
  small : q≤80
  bound : L<2147483647
  wend : field m (stringFile B) 32 64=snBuffer B+80#64
  wpos : field m (stringFile B) 40 64=snBuffer B+u64 q
  wbase : field m (stringFile B) 56 64=snBuffer B
  write : field m (stringFile B) 72 64=snWritePC
  buf : field m (stringFile B) 88 64=snBuffer B
  lbf : field m (stringFile B) 144 32=0xffffffff#32
  cookie : field m (stringFile B) 152 64=stringCookie B
  flags : Towrite.denied (memLoad m (stringFile B) 32)=false
  cursor : memLoad m (stringCookie B) 64=D+u64 k
  room : memLoad m (stringCookie B+8#64) 64=u64 (2147483646-k)

/-- Everything a string writer call may change: its stack below the
formatter frame, the buffer, cookie, FILE and destination. -/
abbrev snWriterWrites (B D : BitVec 64) (L : Nat) : List Range :=
  [(B,56),(snBuffer B,80),(stringCookie B,16),(stringFile B,232),(D,L+1)]

theorem SnFile.bytes {B D L k q m} (h : SnFile B D L k q m) :
    snBytes D (stringFile B) m=chunk m D k++chunk m (snBuffer B) q := by
  have lowD := h.out.low
  have lowB := h.frame.low
  have fit := h.fit; have small := h.small; have bound := h.bound
  have k' : (D+u64 k-D).toNat=k := by
    rw [show D+u64 k-D=u64 k by bv_omega]; unfold u64; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have q' : (snBuffer B+u64 q-snBuffer B).toNat=q := by
    rw [show snBuffer B+u64 q-snBuffer B=u64 q by bv_omega]; unfold u64; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  unfold snBytes; rw [h.cookie,h.cursor,h.wpos,h.wbase,k',q']

/-- The committed and pending lengths are determined by the memory. -/
theorem SnFile.unique {B D L L' k k' q q' m} (h : SnFile B D L k q m) (h' : SnFile B D L' k' q' m) : k=k' ∧ q=q' := by
  have a := h.cursor.symm.trans h'.cursor
  have b := h.wpos.symm.trans h'.wpos
  have f := h.fit; have f' := h'.fit; have s := h.small; have s' := h'.small
  have bd := h.bound; have bd' := h'.bound
  constructor
  · have := congrArg BitVec.toNat (show u64 k=u64 k' by bv_omega); unfold u64 at this
    simp only [BitVec.toNat_ofNat] at this; rwa [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
  · have := congrArg BitVec.toNat (show u64 q=u64 q' by bv_omega); unfold u64 at this
    simp only [BitVec.toNat_ofNat] at this; rwa [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this

end ProvableZdr.Llama2c.Musl.Fmt.Print
