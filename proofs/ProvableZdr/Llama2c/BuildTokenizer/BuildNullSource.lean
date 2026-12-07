import ProvableZdr.Llama2c.BuildTokenizer.BuildNullGeometry
import ProvableZdr.Llama2c.ReadCheckpoint.RefillState

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng
open Llama2c.ReadCheckpoint (FreadFileRoom RegularRefillState regularBuf callbackPositions readDestination)
open ReadRequest ReadFileVector

/-- The readv ReadCheckpoint.source on fd 4 still has the frozen inode and offset. The
    kernel's right iovec is the live FILE buffer, even if its left iovec
    begins on the unmapped zero page. -/
theorem nullCallbackSourceCurrent {c d v m above id pages bytes}
    (h : FreadFileRoom c above .tokenizer) (child : Fread.DataChild c 0 v m d)
    (sys : HeapSys d.mem) (sameSpace : Memory.space d.mem = Memory.space c.mem)
    (bufWrite : Writable Img.code d.mem (regularBuf c) 1024)
    (image : Llama2c.ReadCheckpoint.FileImage d.mem id pages bytes) (unmapped : Llama2c.ReadCheckpoint.UnmappedFile (Memory.space d.mem) id)
    (pos : 0<(Fread.size c).toNat) (small : (Fread.size c).toNat≤28) (null : Fread.dst c=0)
    (file : requested d ≤ 1051 → ∃ f : File d d.mem, f.file.descriptor = 4 ∧ f.file.file = id)
    (buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit)
    (hole : (Memory.space d.mem).mappingAt? 0=none) (policy : VectorNull.ZeroProtection d.mem (Memory.space d.mem)) :
    ∃ sp, ∃ src : NullCallback.Source d (regularBuf c) 4 sp bytes.length pages d.mem,
      src.file.file.file=id := by
  obtain ⟨sp,cur,_⟩ := sys.space
  have view : Memory.space d.mem=sp := by simp [Memory.space,cur]
  have bound : (Fread.dst c).toNat+(Fread.size c).toNat≤Memory.userLimit := by
    rw [null]; change 0+(Fread.size c).toNat≤Memory.userLimit
    have : 28≤Memory.userLimit := by decide
    omega
  obtain ⟨_,num,direct,_⟩ := callbackPositions child bound pos
  change (word d.args 2).toNat=(Fread.size c).toNat-0 at num
  change directLength d=(Fread.size c).toNat-0-1 at direct
  have dst : word d.args 6=0 := by rw [child.dest,null]; rfl
  have req : requested d≤1051 := by unfold requested; omega
  obtain ⟨f,fd,origin⟩ := file req
  have known : Llama2c.ReadCheckpoint.FileImage d.mem f.file.file pages bytes := origin ▸ image
  have fresh : Llama2c.ReadCheckpoint.UnmappedFile sp f.file.file := origin ▸ view ▸ unmapped
  have inj := h.window.injective.of_space sameSpace
  have right := readDestination (n:=1024) sys inj cur bufWrite
  have buf : (regularBuf c).toNat=(Fread.fp c).toNat+240 := toNat_add_ofNat h.allocated.1 (by decide : 240<allocationBytes)
  have range {p n : Nat} (b : p+n≤AddressSpace.userAddressLimit) : AddressSpace.isUserRange p n=true := by
    simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq]; omega
  have vectorPos : (vector d).toNat=c.rsp.toNat-136 := by
    unfold vector; rw [child.sp,BitVec.sub_sub]; exact h.window.at_ (by decide : 136≤2208)
  refine ⟨sp,⟨f,fd,known.contents,right,range (by omega),?_,?_,
    Nat.le_trans req (by decide),fun r => fresh.vector r,fresh.scalar _,sys.ready.kvm,view ▸ policy,view ▸ hole,dst,?_,?_⟩,origin⟩
  · intro _; apply range; rw [dst]; change 0+directLength d≤AddressSpace.userAddressLimit
    exact Nat.le_trans (by omega : 0+directLength d≤28) (by decide)
  · intro _; have := h.window.low; omega
  · intro notOne
    have neq : (word d.args 2).toNat≠1 := fun e => notOne (BitVec.eq_of_toNat_eq e)
    omega
  · intro _
    exact VectorNull.nullPages (view ▸ hole) (Nat.le_trans (by omega : directLength d ≤ 28) (by decide))

theorem nullCallbackSource {c d v m above initial id pages bytes}
    (h : FreadFileRoom c above .tokenizer) (child : Fread.DataChild c 0 v m d)
    (live : RegularRefillState c above .tokenizer initial id pages bytes d.mem)
    (pos : 0<(Fread.size c).toNat) (small : (Fread.size c).toNat≤28) (null : Fread.dst c=0)
    (file : Spec.Llama2c.FileIs initial id bytes) (cap : bytes.length+1051≤maxFileOffset)
    (buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit)
    (hole : (Memory.space d.mem).mappingAt? 0=none) (policy : VectorNull.ZeroProtection d.mem (Memory.space d.mem)) :
    ∃ sp, ∃ src : NullCallback.Source d (regularBuf c) 4 sp bytes.length pages d.mem,
      src.file.file.file=id := by
  apply nullCallbackSourceCurrent h child live.sys live.view live.file.bufWrite live.image live.fresh pos small null
    _ buffer stack hole policy
  intro req
  obtain ⟨offset,limit,desc⟩ := live.position
  obtain ⟨f,fd,origin,_⟩ := desc.file live.tree file (c:=d) (Nat.le_trans (Nat.add_le_add limit req) cap)
  exact ⟨f,fd,origin⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
