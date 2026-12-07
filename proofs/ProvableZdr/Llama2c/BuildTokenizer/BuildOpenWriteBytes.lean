import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenFlush
import ProvableZdr.Llama2c.Musl.Fmt.Print.WriterBytes

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Llama2c.Calls
open Vfprintf (stream coreSlot)

def openPending (f : Ptr) (m : KernelData) := Musl.Fmt.Print.chunk m (field m f 56 64) (pending m f)

/-- The temporary FILE's pending bytes survive both the callback return-address
    push and the callback's own spill and iovec stores. -/
theorem OpenFlush.payload {c mid inner} (h : OpenFlush c mid.store) (call : Vfprintf.FlushAt c mid inner)
    (upper : (coreSlot c).toNat+200≤Memory.userLimit) (nz : pending mid.store (stream c)≠0) :
    (WriteRequest.buffered inner).toNat=pending mid.store (stream c) ∧
      (WriteRequest.entries inner).flatMap (WriteRequest.chunk (WriteRequest.prepared inner))=openPending (stream c) mid.store := by
  have guard : InWindow (coreSlot c) 112 8 (coreSlot c,8) :=
    ⟨0,by decide,by change 8≤0+8; decide,by simp⟩
  have fileOut : Outside (coreSlot c) 112 8 (stream c) fileBytes := by
    rw [h.stderr]; exact ⟨by decide,.inl h.floor⟩
  have far := (h.stack.outApart fileOut guard).symm
  have file : WriteRequest.file inner=stream c := call.file
  have b : WriteRequest.base inner=field mid.store (stream c) 56 64 := by
    unfold WriteRequest.base; rw [file]; exact call.field h.call.file far 56 64 (by decide) (by decide)
  have p : WriteRequest.pos inner=field mid.store (stream c) 40 64 := by
    unfold WriteRequest.pos; rw [file]; exact call.field h.call.file far 40 64 (by decide) (by decide)
  have pos : (field mid.store (stream c) 56 64).toNat<(field mid.store (stream c) 40 64).toNat := by
    unfold pending at nz; omega
  have ne : WriteRequest.pos inner≠WriteRequest.base inner := by
    rw [p,b]; exact fun eq => (Nat.ne_of_lt pos) (congrArg BitVec.toNat eq.symm)
  have count : (WriteRequest.buffered inner).toNat=pending mid.store (stream c) := by
    unfold WriteRequest.buffered pending; rw [p,b,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt pos))]
  refine ⟨count,?_⟩
  have scratch : (Vfprintf.scratchBuffer c).toNat=(coreSlot c).toNat+120 := by
    have eq : Vfprintf.scratchBuffer c=coreSlot c+BitVec.ofNat 64 120 := by
      unfold Vfprintf.scratchBuffer coreSlot; bv_omega
    rw [eq]; exact toNat_add_ofNat upper (by decide : 120<200)
  have outside : Outside (coreSlot c) 112 8 (field mid.store (stream c) 56 64) (pending mid.store (stream c)) := by
    rcases h.window.bounds with ⟨base,position,_⟩|⟨lower,_,end_,last⟩
    · rw [base,position] at pos; exact (Nat.lt_irrefl _ pos).elim
    · rw [scratch] at lower last
      unfold Outside pending; exact ⟨by omega,.inr (by omega)⟩
  have push : KeptBytes mid.store inner.mem [(coreSlot c,8)] := call.memory ▸ KeptBytes.store _ _ _
  have saved := StackWords.save_kept inner (WriteRequest.spills inner) inner.mem
  have kept := Musl.Fmt.Print.chunkKept (push.trans saved) outside.1 (by
    intro r hr
    rcases List.mem_append.mp hr with one|many
    · obtain rfl := List.mem_singleton.mp one; exact h.stack.outApart outside guard
    · exact h.stack.outApart outside (slotsIn inner call.sp (by decide) (by decide) _ r many))
  have zero : WriteRequest.chunk (WriteRequest.prepared inner) (WriteRequest.callerVec inner)=[] := by
    unfold WriteRequest.callerVec WriteRequest.chunk; rw [show WriteRequest.count inner=0 from call.count]; rfl
  rw [WriteRequest.entries,ite_eq_right ne,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,zero,List.nil_append,List.append_nil]
  change Musl.Fmt.Print.chunk _ (WriteRequest.base inner) (WriteRequest.buffered inner).toNat=_
  rw [b,count]; exact kept

end ProvableZdr.Llama2c.BuildTokenizer.Build
