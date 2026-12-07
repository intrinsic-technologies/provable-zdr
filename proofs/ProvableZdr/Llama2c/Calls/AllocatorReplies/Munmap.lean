import ProvableZdr.Llama2c.Calls.AllocatorReplies.Frame
import ProvableZdr.Llama2c.Musl.Mman.Munmap.Kernel

namespace ProvableZdr.Llama2c.Calls.AllocatorReplies
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM

private theorem modifySpace {k : KernelData} {t : Task} {sp : AddressSpace}
    (cur : k.currentTask?=some t) (sel : k.space? t.space=some sp) (f : AddressSpace → AddressSpace) :
    Memory.space (k.modifySpace t.space f)=f sp := by
  have curr : (k.modifySpace t.space f).currentTask?=some t := cur
  simp only [Memory.space,KernelData.currentSpace?,curr,Option.bind_some,Musl.Mman.modify_space_some sel f,Option.getD_some]

private theorem afterRegions {k : KernelData} {t : Task} {sp : AddressSpace} {ckpt}
    (cur : k.currentTask?=some t) (sel : k.space? t.space=some sp) (ok : Basic.Space.RegionsOk sp)
    (policy : RegionFiles ckpt sp) (a : Munmap.Arguments) (ch : Munmap.Choice sp a) :
    RegionFiles ckpt (Memory.space (Musl.Mman.Unmap.eff k t a ch).kernel) := by
  have before : Memory.space k=sp := by simp [Memory.space,KernelData.currentSpace?,cur,sel]
  cases ch with
  | released =>
    by_cases valid : Munmap.valid a=true
    · simp only [Musl.Mman.Unmap.eff,Munmap.effect,valid,ite_true,Effect.returning,KernelData.unmapPages,modifySpace cur sel]
      exact policy.unmap ok _ _
    · simpa only [Musl.Mman.Unmap.eff,Munmap.effect,ite_eq_right valid,Effect.returning,before] using policy
  | failed err bad =>
    by_cases valid : Munmap.valid a=true
    · simp only [Musl.Mman.Unmap.eff,Munmap.effect,valid,ite_true,Effect.returning,modifySpace cur sel]
      exact policy.splitRange _ _
    · simpa only [Musl.Mman.Unmap.eff,Munmap.effect,ite_eq_right valid,Effect.returning,before] using policy

/-- An accepted munmap can remove mappings, or split VMAs on failure. It
    preserves every surviving mapping, including its execute permission, and
    every physical file page, including file pages with no virtual mapping. -/
theorem munmap {k dest : KernelData} {task sp raw answers cpu val ckpt}
    (cur : k.currentTask?=some task) (sel : k.currentSpace?=some sp) (clean : NoKvm k)
    (ok : Basic.Space.RegionsOk sp) (policy : RegionFiles ckpt sp) (alloc : Basic.Space.Allocated k)
    (ran : Syscalls.execute k Munmap.number raw answers cpu=.ok ⟨.returns val,dest,[]⟩) :
    MemoryReply ckpt k dest ∧ (Basic.Space.FilesApart k → Basic.Space.FilesApart dest) := by
  have found : k.space? task.space=some sp := by simpa only [KernelData.currentSpace?,cur,Option.bind_some] using sel
  rcases Musl.Mman.Unmap.execute_every k task sp raw cpu cur sel clean answers with ⟨_,bad⟩|⟨ch,done_⟩
  · rw [ran] at bad; contradiction
  rw [ran] at done_
  cases done_
  let a := Munmap.Arguments.decode raw
  let eff := Musl.Mman.Unmap.eff k task a ch
  have fr := Basic.Space.munmap cur found ok a ch
  have keep {x mp} (at_ : (Memory.space eff.kernel).mappingAt? x=some mp) : (Memory.space k).mappingAt? x=some mp := by
    by_cases failed : eff.value≠0
    · exact (Musl.Mman.Unmap.effect_failed_mapping cur found ok a ch failed x).symm.trans at_
    by_cases outside : Basic.Space.Outside (a.address.toNat/BackingStore.pageSize) (Range.pageCount a.length) x
    · exact (fr.mappings x outside).symm.trans at_
    have gone := Musl.Mman.Unmap.effect_released_mapping cur found ok a ch (Classical.not_not.mp failed) x outside
    rw [show (Memory.space eff.kernel).mappingAt? x=none from gone] at at_; contradiction
  have bk := Musl.Mman.Unmap.effect_backing k task a ch
  refine ⟨⟨afterRegions cur found ok policy a ch,fun _ mp hm hx => ⟨mp,keep hm,hx⟩,
    ⟨?_,?_⟩,fr.tree,fun pg member => fr.backing pg (alloc.files pg member)⟩,Basic.Space.munmap_filesApart cur found ok a ch⟩
  · intro p hp
    rw [bk]
    exact alloc.files p (fr.tree ▸ hp)
  · intro x p off h
    change Memory.location (Memory.space eff.kernel) x=some (p,off) at h
    cases hm : (Memory.space eff.kernel).mappingAt? x with
    | none => simp only [Memory.location,AddressSpace.resolve,hm] at h; contradiction
    | some mp =>
      have old : Memory.location (Memory.space k) x=some (p,off) := by
        simpa only [Memory.location,AddressSpace.resolve,keep hm,hm] using h
      rw [bk]
      exact alloc.mapped _ _ _ old

end ProvableZdr.Llama2c.Calls.AllocatorReplies
