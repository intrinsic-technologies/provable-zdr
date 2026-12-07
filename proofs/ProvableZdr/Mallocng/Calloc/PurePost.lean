import ProvableZdr.Mallocng.Calloc.Overflow
import ProvableZdr.Mallocng.ScratchPost

/-! Caller-visible postcondition on the overflow branch, including timer expiry at return. -/

namespace ProvableZdr.Mallocng.Calloc

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Range NumDisjoint KeptBytes ExecWithin)

theorem post_expiry (Rule : KernelState × Decision → Prop) (c : HeapCall) (rs : List (KernelState × Decision))
    (o : CFG.Output Value KernelData Reg.count) : ExpiryKeeps (fun k => (callocSpec Rule).post c {o with store := k} rs) := by
  rintro k file opened state deadline time hf ht hd ⟨trace,J,h,bytes,result⟩
  refine ⟨trace,J,⟨h.returns,h.inv.expired,AllInjective.expired h.inj,h.errno.expired,h.keep,
    ⟨h.frame.mappings,h.frame.bytes,h.frame.files,h.frame.kernel.expiredKernel time hf ht hd⟩,
    h.sys.expiredKernel time hf ht hd,h.dataBase,fun a ha => ⟨(h.keepAfterAtLeastOne a ha).1,readable_expired (h.keepAfterAtLeastOne a ha).2⟩,h.df,h.charge,h.cold⟩,
    bytes,?_⟩
  rcases result with h | ⟨bound,nz,alloc,read,write⟩
  · exact .inl h
  · exact .inr ⟨bound,nz,alloc,readable_expired read,writable_expired write⟩

theorem overflow_post {Rule} {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (overflow : ¬ count c.call < 2^64) :
    ∃ o, ExecWithin image 24 (blk 0 Fn.calloc.b0 c.call.args c.call.mem []) o ∧ (callocSpec Rule).post c o [] := by
  obtain ⟨o,run,returns,z,store,df⟩ := overflow_run hp overflow
  obtain ⟨W,kb,slots⟩ := entry_saves hp errnoPC
  let p := errnoAddr c.tp
  have one := KeptBytes.store (pushed c.call errnoPC) p (12 : BitVec 32)
  have all := kb.trans one
  have writes (w) (hw : w ∈ W ++ [(p,4)]) : ∃ b ∈ scratch c callocScratch, Within w b := by
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨i,nz,rfl⟩ := slots w h; exact ⟨_,by simp [scratch],slot_sub hp i nz⟩
    · obtain rfl := List.mem_singleton.mp h; exact ⟨_,by simp [scratch,p],Nat.le_refl _,Nat.le_refl _⟩
  obtain ⟨post,users⟩ := hp.scratchPost returns df (store ▸ all) writes
  exact ⟨o,run,⟨by constructor <;> simp,c.H,post,users,.inl ⟨z,rfl⟩⟩⟩

end ProvableZdr.Mallocng.Calloc
