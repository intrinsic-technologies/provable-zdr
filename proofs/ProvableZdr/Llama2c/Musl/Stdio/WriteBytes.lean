import ProvableZdr.Llama2c.Musl.Stdio.WriteIovecs
import LinuxUserProofs.VM.Writev
import LinuxUserProofs.VM.UserMemory

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

/-- Concatenated source bytes, in kernel vector order. -/
inductive Contents (k : KernelData) (space : AddressSpace) : List Iovec → List UInt8 → Prop where
  | nil : Contents k space [] []
  | cons {v vs bs tail} : bs.length=v.length → (space.readPrefix k.backing .read v.address v.length).bytes=bs →
      Contents k space vs tail → Contents k space (v::vs) (bs++tail)

theorem Contents.full {k space vs bs} (h : Contents k space vs bs) :
    iovecsAccessible space k .read vs=bs.length ∧ readIovecBytes space k vs bs.length=bs := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons v vs bs tail length copied _ ih =>
    constructor
    · simp only [iovecsAccessible,copied,length,Nat.lt_irrefl,↓reduceIte,ih.1,List.length_append]
    · rw [List.length_append]
      cases eq : bs.length+tail.length with
      | zero =>
        have a : bs=[] := List.length_eq_zero_iff.mp (by omega)
        have b : tail=[] := List.length_eq_zero_iff.mp (by omega)
        rw [a,b]; rfl
      | succ count =>
        simp only [readIovecBytes]
        rw [show min (count+1) v.length=v.length by omega,copied,show count+1-v.length=tail.length by omega,ih.2]

/-- Byte-for-byte connection between a lifted memory operand and a kernel
vector. Allocation of its backing pages makes the entire prefix readable. -/
theorem bufferBytes {k : KernelData} {sp a bs} (selected : k.currentSpace?=some sp)
    (low : a.toNat+bs.length≤AddressSpace.userAddressLimit)
    (mapped : ∀ i<bs.length, ∃ m, sp.mappingAt? (a.toNat+i)=some m ∧ m.pagePermissions.allows .read=true ∧
      m.backing.any k.backing.allocated=true)
    (mem : ∀ i (h : i<bs.length), memLoad k (a+BitVec.ofNat 64 i) 8=bs[i].toBitVec) :
    (sp.readPrefix k.backing .read a.toNat bs.length).bytes=bs :=
  (readPrefix_of_memLoad selected low mapped mem).2

def emitted (k : KernelData) (id : TtyId) (bs : List UInt8) := k.modifyTty id fun tty => tty.writeOutput bs

/-- For a blocking release tty with accessible, unclamped buffers, a completed
transfer either reports ENOMEM or appends every requested byte in order. -/
theorem ttyOutcome {k out table raw} {ctx : Writev.TtyTarget.Context k table} {bs}
    (blocking : ctx.openFile.hasFlag OpenFlags.O_NONBLOCK=false)
    (contents : Contents k ctx.space ctx.iovecs.buffers bs) (total : ctx.iovecs.request=bs.length)
    (cap : bs.length≤maxRwCount) (outcome : WritevTtyOutcome k ctx raw out) :
    (raw=Errno.ENOMEM.result ∧ out=k ∧ bs≠[]) ∨ (raw=BitVec.ofNat 64 bs.length ∧ out=emitted k ctx.ttyId bs) := by
  obtain ⟨accessible,copied⟩ := contents.full
  have bound : ctx.bound=bs.length := by
    rw [ctx.bound_eq,ctx.readablePrefix_eq,accessible,total,blocking]
    simp [Files.ttyWriteBound,Files.ttyWriteCount,Nat.min_eq_left cap]
  cases outcome with
  | noMemory nonempty => exact .inl ⟨rfl,rfl,fun eq => nonempty (total.trans (eq ▸ rfl))⟩
  | unreadable nonempty none => exact False.elim (nonempty (by omega))
  | written _ =>
    rw [bound,copied]; exact .inr ⟨rfl,rfl⟩

theorem emitted_output {k id tty bs} (found : k.tty? id=some tty) :
    (emitted k id bs).tty? id=some {tty with output:=tty.output++bs} ∧
    (emitted k id bs).backing=k.backing ∧ (emitted k id bs).fileSystem=k.fileSystem ∧
    (emitted k id bs).currentFileTable?=k.currentFileTable? := by
  refine ⟨?_,rfl,rfl,rfl⟩
  simp only [emitted,KernelData.modifyTty,KernelData.tty?] at found ⊢
  change (k.ttys.modify id _)[id]?=_
  rw [Std.TreeMap.getElem?_modify_self,show k.ttys[id]?=some tty from found]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
