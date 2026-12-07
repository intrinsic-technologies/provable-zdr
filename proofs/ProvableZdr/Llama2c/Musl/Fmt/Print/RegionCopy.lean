import ProvableZdr.Llama2c.Musl.Fn.Memcpy
import ProvableZdr.Llama2c.Musl.Fmt.Region

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- Memory geometry for a guarded memcpy call made by either string writer.
The link store precedes the copy and must preserve its input bytes. -/
structure CopyWindow (m : KernelData) (src dst len slot : BitVec 64) : Prop where
  injective : Injective m (fun x => dst.toNat≤x ∧ x<dst.toNat+len.toNat)
  source : Readable m src len.toNat
  dest : Writable code m dst len.toNat
  separate : Apart m src len.toNat dst len.toNat
  linkRead : Readable m slot 8
  linkWrite : Writable code m slot 8
  linkDest : Apart m slot 8 dst len.toNat
  linkSource : Apart m slot 8 src len.toNat

theorem CopyWindow.move {m n src dst len slot} (r : CopyWindow m src dst len slot)
    {ws} (k : KeptBytes m n ws) : CopyWindow n src dst len slot := by
  refine ⟨?_,k.readable r.source,k.writable r.dest,Apart.of_space' k.space r.separate,k.readable r.linkRead,
    k.writable r.linkWrite,Apart.of_space' k.space r.linkDest,Apart.of_space' k.space r.linkSource⟩
  unfold Injective; rw [k.space]; exact r.injective

structure CopyActivation (c : Call) (m : KernelData) (src dst len slot pc : BitVec 64) : Prop where
  memory : c.mem=memStore m slot pc
  sp : c.rsp=slot
  source : word c.args 6=src
  dest : word c.args 7=dst
  amount : word c.args 2=len

theorem CopyActivation.ret {c m src dst len slot pc} (a : CopyActivation c m src dst len slot pc)
    (r : CopyWindow m src dst len slot) : c.ret=pc := by
  unfold Call.ret; rw [a.sp,a.memory]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ r.linkWrite

theorem CopyActivation.pre {c m src dst len slot pc} (a : CopyActivation c m src dst len slot pc)
    (r : CopyWindow m src dst len slot) (df : c.args[22].get 1=0) (user : pc.toNat<Memory.userLimit) :
    (memcpyRegionSpec image.code).pre c c.args c.mem := by
  have kept : KeptBytes m c.mem [(slot,8)] := a.memory ▸ KeptBytes.store _ _ _
  have g := r.move kept
  refine ⟨⟨rfl,rfl⟩,?_,df,?_,?_,?_,?_,?_⟩
  · rw [a.dest,a.amount]; exact g.injective
  · rw [a.source,a.amount]; exact g.source
  · rw [a.dest,a.amount,image_code]; exact g.dest
  · rw [a.source,a.dest,a.amount]; exact g.separate
  · exact ⟨a.sp ▸ g.linkRead,a.ret r ▸ user⟩
  · rw [a.sp,a.dest,a.amount]; exact g.linkDest

/-- Fold the link and the destination into the enclosing footprint. Source
bytes in the public result refer to the memory before the CALL. -/
theorem CopyActivation.copied {c m src dst len slot pc o} (a : CopyActivation c m src dst len slot pc)
    (r : CopyWindow m src dst len slot) (h : (memcpyRegionSpec image.code).post c o) :
    KeptBytes m o.store [(slot,8),(dst,len.toNat)] ∧
    ∀ i<len.toNat, memByte o.store (dst+BitVec.ofNat 64 i)=memByte m (src+BitVec.ofNat 64 i) := by
  obtain ⟨_,_,_,kept,bytes⟩ := h
  have push : KeptBytes m c.mem [(slot,8)] := a.memory ▸ KeptBytes.store _ _ _
  rw [a.dest,a.amount] at kept
  refine ⟨push.trans kept,?_⟩
  intro i hi
  have b := bytes i (a.amount ▸ hi)
  rw [a.dest,a.source] at b
  have low := r.source.1
  have addr := toNat_add_ofNat low hi
  apply b.trans (push.bytes _ (by omega) ?_)
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  exact (r.linkSource.sub low (by omega) (by omega)).symm

end ProvableZdr.Llama2c.Musl.Fmt.Print
