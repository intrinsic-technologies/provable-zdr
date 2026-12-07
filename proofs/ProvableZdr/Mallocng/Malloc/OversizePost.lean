import ProvableZdr.Mallocng.ScratchDepth.MallocSpec
import ProvableZdr.Mallocng.Malloc.Oversize
import ProvableZdr.Mallocng.ScratchPost

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word KeptBytes ExecWithin)

/-- Exact public malloc postcondition on the excessive-size branch. -/
theorem oversize_post_at_depth {depth : Nat} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) {Rule} {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem)
    (large : requestMax < (word c.call.args 7).toNat) :
    ∃ o, ExecWithin image 64 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) o ∧ (ScratchDepth.mallocSpecAt depth Rule).post c o [] := by
  obtain ⟨o,run,returns,store,ax,df⟩ := oversize_run hp large
  have narrow := ScratchDepth.pre_at_depth hp upper
  let W := ProvableZdr.Llama2c.StackWords.ranges c.call (AllocSlot.spills c.call) ++ [(c.call.rsp-80,8)]
  have kb : KeptBytes c.call.mem (errnoPush c.call) W :=
    (ProvableZdr.Llama2c.StackWords.save_kept c.call (AllocSlot.spills c.call) c.call.mem).trans
      (KeptBytes.store (AllocSlot.saved c.call) (c.call.rsp-80) errnoPC)
  have slots (w) (hw : w ∈ W) : Within w (scratchBase c depth,depth) := by
    rcases List.mem_append.mp hw with saved | pushed
    · exact ScratchDepth.saved_sites_at_depth narrow (by omega) saved
    · obtain rfl := List.mem_singleton.mp pushed
      exact stack_within narrow (by decide) lower
  have all := kb.trans (KeptBytes.store (errnoPush c.call) (errnoAddr c.tp) (12 : BitVec 32))
  have writes (w) (hw : w∈W++[(errnoAddr c.tp,4)]) : ∃ b∈scratch c depth, Within w b := by
    rcases List.mem_append.mp hw with h | h
    · exact ⟨_,by simp [scratch],slots w h⟩
    · obtain rfl := List.mem_singleton.mp h; exact ⟨_,by simp [scratch],Nat.le_refl _,Nat.le_refl _⟩
  obtain ⟨post,users⟩ := narrow.scratchPost returns df (store ▸ all) writes
  exact ⟨o,run,⟨by constructor <;> simp,c.H,post,users,.inl ⟨ax,rfl⟩⟩⟩

/-- Excessive requests return ENOMEM under the original public contract. -/
theorem oversize_post {Rule} {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem)
    (large : requestMax < (word c.call.args 7).toNat) :
    ∃ o, ExecWithin image 64 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) o ∧ (mallocSpec Rule).post c o [] :=
  oversize_post_at_depth (by decide) (Nat.le_refl _) hp large

/-- Timer expiration at a return keeps the malloc postcondition for either result. -/
theorem post_expiry (Rule : KernelState × Decision → Prop) (c : HeapCall) (rs : List (KernelState × Decision))
    (o : CFG.Output Value KernelData Reg.count) : ExpiryKeeps (fun k => (mallocSpec Rule).post c {o with store:=k} rs) := by
  rintro k file opened state deadline time hf ht hd ⟨trace,H,h,bytes,result⟩
  refine ⟨trace,H,⟨h.returns,h.inv.expired,AllInjective.expired h.inj,h.errno.expired,h.keep,
    ⟨h.frame.mappings,h.frame.bytes,h.frame.files,h.frame.kernel.expiredKernel time hf ht hd⟩,
    h.sys.expiredKernel time hf ht hd,h.dataBase,fun a ha => ⟨(h.keepAfterAtLeastOne a ha).1,readable_expired (h.keepAfterAtLeastOne a ha).2⟩,h.df,h.charge,h.cold⟩,
    bytes,?_⟩
  rcases result with h | ⟨nz,alloc,rd,wr⟩
  · exact .inl h
  · exact .inr ⟨nz,alloc,readable_expired rd,writable_expired wr⟩

end ProvableZdr.Mallocng.Malloc
