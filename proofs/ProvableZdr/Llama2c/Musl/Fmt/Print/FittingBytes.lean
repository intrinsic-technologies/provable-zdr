import ProvableZdr.Llama2c.Musl.Fmt.Print.DirectiveMemory
import ProvableZdr.Llama2c.Musl.Fmt.Print.WriteProgram
import ProvableZdr.Llama2c.Musl.Fmt.Print.WriterBytes
import ProvableZdr.Llama2c.Musl.Fmt.Print.FittingWriter
import ProvableZdr.Llama2c.Musl.Fmt.Print.Writes

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio Stdio.Fwritex

theorem chunkAppend (m : KernelData) (p : BitVec 64) (a b : Nat) :
    chunk m p (a+b)=chunk m p a++chunk m (p+u64 a) b := by
  unfold chunk WriteRequest.chunk
  rw [List.ofFn_add]
  congr 1
  apply congrArg List.ofFn; funext i
  change (⟨memLoad m (BitVec.ofNat 64 p.toNat+u64 (a+i.val)) 8⟩ : UInt8)=
    ⟨memLoad m (BitVec.ofNat 64 (p+u64 a).toNat+u64 i.val) 8⟩
  simp only [u64,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.ofNat_add,BitVec.add_assoc]

/-- Geometric facts about the window used by a fitting write. Installing
a fresh buffer may change its base when the original pending length is zero. -/
structure FittingWindow (c : Call) (o : Output) : Prop where
  start : currentPos c=field o.store (fp c) 56 64+u64 (pending c.mem (fp c))
  low : (field o.store (fp c) 56 64).toNat+pending c.mem (fp c)+(count c).toNat≤Memory.userLimit
  base : field o.store (fp c) 56 64=field c.mem (fp c) 56 64 ∨ pending c.mem (fp c)=0
  prefix_ : Away c.mem (field c.mem (fp c) 56 64) (pending c.mem (fp c)) (fittingWrites c)

/-- On the memcpy branch, the sink's logical bytes grow by the actual
source span. Even a zero-length write retains the prior pending bytes. -/
theorem fittingEmits {c o} (s : Session) (post : FittingPost c o) (g : FittingWindow c o) :
    (fileSink s).Emits (fp c) (chunk c.mem (src c) (count c).toNat) c.mem o.store := by
  let n := pending c.mem (fp c)
  let base := field o.store (fp c) 56 64
  have low : base.toNat+n+(count c).toNat≤Memory.userLimit := g.low
  have start : currentPos c=base+u64 n := g.start
  have cap : base.toNat+n+(count c).toNat<2^64 :=
    Nat.lt_of_le_of_lt low (by decide : Memory.userLimit<2^64)
  have upto : pending o.store (fp c)=n+(count c).toNat := by
    change (writePos c o.store).toNat-base.toNat=_
    rw [post.cursor,start]; unfold u64
    bv_omega
  have old : chunk o.store base n=chunk c.mem (field c.mem (fp c) 56 64) n := by
    rcases g.base with eq|z
    · change base=_ at eq
      rw [eq] at low ⊢
      have small : (field c.mem (fp c) 56 64).toNat+n≤Memory.userLimit := by omega
      exact chunkKept (p:=field c.mem (fp c) 56 64) (n:=n) post.frame small g.prefix_
    · change n=0 at z
      simp only [z,chunkZero]
  have data : chunk o.store (base+u64 n) (count c).toNat=chunk c.mem (src c) (count c).toNat := by
    rw [←start]
    unfold chunk WriteRequest.chunk
    congr 1; funext i
    have h := post.bytes i.val i.isLt
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simpa [memLoad] using h
  obtain ⟨_,eq⟩ := post.frame.eq
  have tty : o.store.tty? s.pty=c.mem.tty? s.pty := by rw [eq]; rfl
  change _ ++ chunk o.store base (pending o.store (fp c))=
    (_ ++ chunk c.mem (field c.mem (fp c) 56 64) n) ++ _
  rw [upto,chunkAppend,old,data,tty,List.append_assoc]

end ProvableZdr.Llama2c.Musl.Fmt.Print
