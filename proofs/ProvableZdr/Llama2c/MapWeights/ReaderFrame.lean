import ProvableZdr.Llama2c.MapWeights.KernelFrame
import ProvableZdr.Llama2c.MapWeights.FaultResources
import ProvableZdr.Llama2c.Calls.SlotLayout
import ProvableZdr.Llama2c.Musl.Stdio.HeapMemory

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

/-- Observable mapping facts that compose across every malloc and mapper store.
    The upper part of a reader's stack can be writable even when the mapper
    only needs read access there. The caller can transport either permission. -/
structure Permissions (E : HeapEnv) (m next : KernelData) : Prop where
  zero : (Memory.space next).mappingAt? 0 = (Memory.space m).mappingAt? 0
  foreign : ∀ {p n}, FileHeap.Foreign E p n → ∀ i<n,
    (Memory.space next).mappingAt? (p.toNat+i) = (Memory.space m).mappingAt? (p.toNat+i)
  code : ∀ a∈E.code, (Memory.space next).mappingAt? a.1.toNat = (Memory.space m).mappingAt? a.1.toNat

  fileMappings : FileMappingsKept m next
  pipes : next.pipes = m.pipes
  fault : ∀ {l}, FaultFrame l m → FaultFrame l next

theorem Permissions.kept {E m next W} (h : KeptBytes m next W) : Permissions E m next := by
  refine ⟨?_, ?_, ?_, FileMappingsKept.of_mappings (fun _ => by rw [h.space]), ?_, fun f => f.stores h⟩
  all_goals first | (intros; rw [h.space]) | (obtain ⟨b,rfl⟩ := h.eq; rfl)

theorem Permissions.heap {c o H depth request} (inv : HeapInv c.E c.call.mem c.H)
    (h : HeapPost c o H depth request) : Permissions c.E c.call.mem o.store := by
  refine ⟨h.mappingAt_pageZero inv.1 (by decide),fun f i hi => h.frame.mappings _ (FileHeap.offHeap inv h f i hi),?_,h.fileMappings,h.frame.pipes,fun f => f.heap h.frame.kernel⟩
  intro a ha
  apply h.frame.mappings
  intro r hr
  exact (List.mem_append.mp hr).elim (fun old => inv.1.regionsCode r old a ha)
    (fun new_ => h.inv.1.regionsCode r new_ a ha)

theorem Permissions.trans {E m n k} (h : Permissions E m n) (j : Permissions E n k) : Permissions E m k :=
  ⟨j.zero.trans h.zero,fun f i hi => (j.foreign f i hi).trans (h.foreign f i hi),
   fun a ha => (j.code a ha).trans (h.code a ha),h.fileMappings.trans j.fileMappings,j.pipes.trans h.pipes,fun f => j.fault (h.fault f)⟩

theorem Permissions.readable {E m next p n} (h : Permissions E m next) (f : FileHeap.Foreign E p n)
    (rd : Readable m p n) : Readable next p n := by
  refine ⟨rd.1,?_⟩
  intro i hi
  obtain ⟨mp,at_,perm⟩ := rd.2 i hi
  exact ⟨mp,(h.foreign f i hi).trans at_,perm⟩

theorem Permissions.writable {E m next p n} (h : Permissions E m next) (f : FileHeap.Foreign E p n)
    (wr : Writable E.code m p n) : Writable E.code next p n := by
  refine ⟨wr.1,?_,?_⟩
  · intro i hi
    obtain ⟨mp,at_,perm⟩ := wr.2.1 i hi
    exact ⟨mp,(h.foreign f i hi).trans at_,perm⟩
  · intro a ha i hi j hj cell src
    obtain rfl : i=0 := by omega
    have same (x : Nat) (e : (Memory.space next).mappingAt? x=(Memory.space m).mappingAt? x) :
        Memory.location (Memory.space next) x=Memory.location (Memory.space m) x := by
      simp only [Memory.location,AddressSpace.resolve,e]
    have atCode : a.1+BitVec.ofNat 64 0=a.1 := by simp
    have codeLoc := same _ (h.code a ha)
    have dataLoc := same _ (h.foreign f j hj)
    have addr := toNat_add_ofNat wr.1 hj
    rw [atCode,codeLoc] at src
    rw [addr,dataLoc,←addr]
    exact wr.2.2 a ha 0 (by decide) j hj cell (by simpa only [BitVec.add_zero] using src)

/-- Transport the caller's own stack window, including any writable portion above
    mapper entry RSP, for the tail transfer to malloc_run_state. -/
theorem Permissions.window {E m next rsp lo hi} (h : Permissions E m next)
    (codeEq : E.code=Img.code) (f : FileHeap.Foreign E (rsp-BitVec.ofNat 64 lo) (lo+hi))
    (w : Window m rsp lo hi) (inj : AllInjective next) : Window next rsp lo hi := by
  have lower : FileHeap.Foreign E (rsp-BitVec.ofNat 64 lo) lo := by
    obtain ⟨r,hr,a,b⟩ := f
    exact ⟨r,hr,a,by omega⟩
  exact ⟨w.low,w.high,h.readable f w.read,codeEq ▸ h.writable lower (codeEq ▸ w.write),inj⟩

end ProvableZdr.Llama2c.MapWeights
