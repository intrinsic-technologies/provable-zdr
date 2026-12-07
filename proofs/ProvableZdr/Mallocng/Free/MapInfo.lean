import ProvableZdr.Mallocng.ReleaseRegion
import ProvableZdr.Mallocng.Free.Release
import ProvableZdr.Llama2c.Musl.Mman.Munmap.Contract
import ProvableZdr.Mallocng.AllocMeta.PageEffect

/-! Identify the released mapping and connect its exact bytes to the kernel's rounded pages. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory
open ProvableZdr.Llama2c (Regs word AllInjective)
open ProvableZdr.Llama2c.Musl.Mman.Unmap (munmapArgs MunmapRaw MunmapOutcome)
open ProvableZdr.Llama2c.Basic.Space (Outside Allocated FilesApart RegionsOk)

def InRegion (r : Region) (x : Nat) := r.base.toNat ≤ x ∧ x < r.base.toNat + r.len

structure UnmapRegion (r : Region) (mi : BitVec 64 × BitVec 64) : Prop where
  base : r.base = mi.1
  size : r.len = mi.2.toNat
  aligned : r.base.toNat % 4096 = 0
  whole : r.len % 4096 = 0
  positive : 0 < r.len
  low : r.base.toNat + r.len ≤ Memory.userLimit

theorem release_region {E H H' g idx mi} (rel : NtfRel H g idx H' mi)
    (entry : HeapWF E H) (after : HeapWF E H') (nz : mi.2 ≠ 0) :
    ∃ r ∈ H'.regions, UnmapRegion r mi ∧ (∃ a, r.kind = .group a) ∧
      HeapWF E (H'.unmapGroup r) ∧ (H'.unmapGroup r).dataPages = H'.dataPages := by
  obtain ⟨r, hr, base, len, kind, wf, charge⟩ := rel.unmapGroup entry after nz
  obtain ⟨x, member, mapped, ptr, bytes, gone⟩ := rel.releasedMeta nz
  obtain ⟨⟨prov,range⟩,aligned,_⟩ := (entry.groupOk x member).2.1 mapped
  have low := entry.regionsLow _ range
  change x.group.toNat + x.maplen * 4096 ≤ Memory.userLimit at low
  have n : (BitVec.ofNat 64 (x.maplen * 4096)).toNat = x.maplen * 4096 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]; unfold Memory.userLimit at low; omega
  exact ⟨r,hr,⟨base,len,by rw [base,ptr]; exact aligned,by rw [len,bytes,n]; omega,
    after.regionsPos r hr,after.regionsLow r hr⟩,kind,wf,charge⟩

theorem UnmapRegion.outside {r mi} (h : UnmapRegion r mi) (x : Nat) :
    Outside (mi.1.toNat / 4096) (Range.pageCount mi.2) x ↔ ¬ InRegion r x := by
  have aligned := h.aligned; have whole := h.whole
  simp only [Outside,BackingStore.pageSize,Range.pageCount,BackingStore.pageCount,← h.base,← h.size,InRegion]
  omega

theorem effect_pages {s k' : KernelData} {raw : RawArguments} {mi : BitVec 64 × BitVec 64} {r value}
    (target : UnmapRegion r mi) (args : Munmap.Arguments.decode raw = ⟨mi.1,mi.2⟩)
    (out : MunmapOutcome s raw value k') (space : ∃ sp, s.currentSpace? = some sp ∧ RegionsOk sp)
    (allocated : Allocated s) (inj : AllInjective s) (files : FilesApart s) :
    AM.PageEffect s k' (mi.1.toNat / 4096) (Range.pageCount mi.2) ∧
      (if value = 0 then ∀ x, InRegion r x → (Memory.space k').mappingAt? x = none
       else ∀ x, (Memory.space k').mappingAt? x = (Memory.space s).mappingAt? x) := by
  obtain ⟨task,ch,current,rfl,rfl⟩ := out
  obtain ⟨sp,hs,ok⟩ := space
  have found : s.space? task.space = some sp := by simpa only [KernelData.currentSpace?,current,Option.bind_some] using hs
  have msp : Memory.space s = sp := by simp [Memory.space,hs]
  have idle : AM.PageEffect s s (mi.1.toNat / 4096) (Range.pageCount mi.2) :=
    ⟨CallMem.refl ⟨sp,hs⟩ _ _,⟨sp,hs,ok,msp ▸ rfl,msp ▸ Nat.le_refl _⟩,allocated,inj,files⟩
  cases ch with
  | released =>
    by_cases valid : Munmap.valid ⟨mi.1,mi.2⟩ = true
    · simp only [ProvableZdr.Llama2c.Musl.Mman.Unmap.eff,args,Munmap.effect,valid,ite_true,Effect.returning]
      obtain ⟨eff,removed⟩ := AM.effect_unmap current found ok allocated inj files (mi.1.toNat / 4096) (Range.pageCount mi.2)
      exact ⟨eff,fun x hx => removed x (fun o => (target.outside x).mp o hx)⟩
    · simp only [ProvableZdr.Llama2c.Musl.Mman.Unmap.eff,args,Munmap.effect,ite_eq_right valid,Effect.returning,
        ite_eq_right (ProvableZdr.Llama2c.Basic.Space.errno_result_ne_zero Errno.EINVAL)]
      exact ⟨idle,fun _ => trivial⟩
  | failed err =>
    by_cases valid : Munmap.valid ⟨mi.1,mi.2⟩ = true
    · simp only [ProvableZdr.Llama2c.Musl.Mman.Unmap.eff,args,Munmap.effect,valid,ite_true,Effect.returning,
        ite_eq_right (ProvableZdr.Llama2c.Basic.Space.errno_result_ne_zero err)]
      exact AM.effect_split current found ok allocated inj files _ _
    · simp only [ProvableZdr.Llama2c.Musl.Mman.Unmap.eff,args,Munmap.effect,ite_eq_right valid,Effect.returning,
        ite_eq_right (ProvableZdr.Llama2c.Basic.Space.errno_result_ne_zero err)]
      exact ⟨idle,fun _ => trivial⟩

end ProvableZdr.Mallocng.Free
