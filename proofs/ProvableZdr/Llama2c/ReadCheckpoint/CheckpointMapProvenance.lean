import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MmapFile
import ProvableZdr.Llama2c.ReadCheckpoint.MappedResult

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open Musl.Mman Mmap.MmapFile Mmap

private theorem roundedRead {sp base m} (place : Placement sp base)
    (read : Readable m base Spec.Llama2c.ckptLen) : Readable m base 7160352768 := by
  refine ⟨place.low,?_⟩
  intro i hi
  by_cases within : i<Spec.Llama2c.ckptLen
  · exact read.2 i within
  · obtain ⟨mp,hit,perm⟩ := read.2 7160348927 (by decide)
    refine ⟨mp,?_,perm⟩
    have len : Spec.Llama2c.ckptLen=7160348928 := by decide
    have align := place.aligned
    have same : (base.toNat+i)/4096=(base.toNat+7160348927)/4096 := by omega
    unfold AddressSpace.mappingAt? at hit ⊢
    simpa only [BackingStore.pageSize,same] using hit

/-- The mmap candidate and its entire rounded VMA at a successful native return. -/
theorem checkpointMapProvenance {a : Activation} {o rs E H}
    (r : ReadyWith a True) (post : timerFileSpec.post a o rs)
    (heap : Mallocng.HeapInv E a.caller.mem H) (ok : word o.values 0≠ -1) :
    let p := word o.values 0
    p.toNat % 4096=0 ∧ p.toNat+7160352768≤Memory.userLimit ∧
      (∀ r∈E.foreign, NumDisjoint (p,7160352768) r) ∧
      (∀ r∈H.regions, NumDisjoint (p,7160352768) r.range) ∧ Readable o.store p 7160352768 := by
  obtain ⟨_,s,_,_,_,cur,_,before,_,effect,_,rax,_,after_,_⟩ := post
  obtain ⟨t,sp,ct,sel,d,choice,file,rfl,rfl⟩ := effect
  have entry := before.space (fun _ => rfl)
  have actual : Memory.space s.external=sp := by simp only [Memory.space,sel,Option.getD_some]
  have input := entry.symm.trans actual
  have found : s.external.space? t.space=some sp := by
    simpa only [KernelData.currentSpace?,ct,Option.bind_some] using sel
  have valid := r.valid sp ((before.currentSpace cur).symm.trans sel)
  have output := after_.space (fun _ => rfl)
  let raw := (chosenEffect s.external t.space d.file.file choice).value
  have good : ¬Musl.ErrorResult (mmapFix a.caller.args raw) := fun err => ok (rax.trans (ite_eq_left err))
  have fixed : mmapFix a.caller.args raw=raw := by
    unfold mmapFix at good ⊢
    split
    · rename_i h; rw [ite_eq_left h] at good; exact (good (by decide)).elim
    · rfl
  have base := rax.trans ((ite_eq_right good).trans fixed)
  rw [fixed] at good
  cases choice with
  | failed e => exact (good (Musl.errorResult_result e)).elim
  | failedAfterUnmap _ replaces => exact ((by decide : fileArgs.replaces≠true) replaces).elim
  | allocated addr =>
    obtain ⟨place,addrEq⟩ := placementOfCandidate addr.property
    change word o.values 0=BitVec.ofNat 64 addr.val at base
    have old : Placement (Memory.space a.caller.mem) (BitVec.ofNat 64 addr.val) := by rw [input]; exact place
    obtain ⟨foreign,regions⟩ := old.roundedHeap heap
    obtain ⟨read,_⟩ := installedBytes (fd:=3) ct found valid place d.contents d.dense
    have large := roundedRead place read
    unfold installed at large
    rw [addrEq] at large
    dsimp only
    rw [base]
    refine ⟨place.aligned,place.low,foreign,regions,large.1,?_⟩
    intro i hi
    obtain ⟨mp,hit,perm⟩ := large.2 i hi
    exact ⟨mp,by rw [output]; exact hit,perm⟩

/-- Recover the rounded VMA for any heap represented at mapper entry.
    Its regions cannot overlap even the padding of the final file page. -/
theorem checkpointMapperProvenance {a : Activation} {o rs} {E : Mallocng.HeapEnv} {H} {k : KernelData}
    (ready : ReadyWith a True) (post : timerFileSpec.post a o rs) (ok : word o.values 0 ≠ -1)
    (foreign : Mallocng.RangesMapped a.caller.mem E.foreign)
    (tree : a.caller.mem.fileSystem = k.fileSystem) (space : Memory.space k = Memory.space o.store)
    (heap : Mallocng.HeapInv E k H) :
    let p := word o.values 0
    p.toNat % 4096 = 0 ∧ p.toNat + 7160352768 ≤ Memory.userLimit ∧
      (∀ r ∈ E.foreign, NumDisjoint (p, 7160352768) r) ∧
      (∀ r ∈ H.regions, NumDisjoint (p, 7160352768) r.range) ∧ Readable k p 7160352768 := by
  let p := word o.values 0
  obtain ⟨place, read, bytes⟩ := (mmapResultWith ready post).2 ok
  have large := roundedRead place read
  refine ⟨place.aligned, place.low, fun r hr => place.roundedApart (foreign r hr).1 (foreign r hr).2, ?_,
    large.1, Accessible.of_space' space large.2⟩
  intro r hr
  change p.toNat + 7160352768 ≤ r.base.toNat ∨ r.base.toNat + r.len ≤ p.toNat
  apply Classical.byContradiction
  intro overlap
  let x := max p.toNat r.base.toNat
  have ax : p.toNat ≤ x := Nat.le_max_left ..
  have rx : r.base.toNat ≤ x := Nat.le_max_right ..
  have rpos := heap.regionPos hr
  have top : x < p.toNat + 7160352768 := by dsimp [x]; omega
  have region : x < r.base.toNat + r.len := by dsimp [x]; omega
  let i := min (x - p.toNat) 7160348927
  have len : Spec.Llama2c.ckptLen = 7160348928 := by decide
  have small : i < Spec.Llama2c.ckptLen := by dsimp [i]; omega
  obtain ⟨mp, pg, hit, back, index⟩ := bytes i small
  have align : p.toNat % 4096 = 0 := place.aligned
  have same : x / 4096 = (p.toNat + i) / 4096 := by dsimp [i]; omega
  have mapped : (Memory.space k).mappingAt? x = some mp := by
    rw [space]; change (Memory.space o.store).mapping? (x / 4096) = _
    rw [same]; exact hit
  apply heap.2.2.noFile r hr x rx region pg _ (Memory.location_of_mapping _ _ _ _ mapped back)
  rw [← tree]
  apply List.mem_flatMap.mpr
  refine ⟨(_, _), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr a.src.contents, ?_⟩
  exact List.mem_map.mpr ⟨(_, _), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr index, rfl⟩

end ProvableZdr.Llama2c.ReadCheckpoint
