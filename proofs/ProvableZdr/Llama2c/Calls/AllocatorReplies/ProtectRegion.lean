import ProvableZdr.Llama2c.Calls.AllocatorReplies.Updates
import ProvableZdr.Mallocng.ScratchDepth.Interior.ProtectInterior

namespace ProvableZdr.Llama2c.Calls.AllocatorReplies
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Memory.Regions

private def splitFor (sp : AddressSpace) (first : Nat) (perm : AddressSpace.Permissions) :=
  if (sp.region? first).any (fun (_,r) => ({r with permissions:=perm} : AddressSpace.Region)!=r)
  then sp.splitAt first else sp

private theorem splitFacts {sp ckpt} (f : RegionFiles ckpt sp) (ok : Basic.Space.RegionsOk sp) (first : Nat)
    (perm : AddressSpace.Permissions) : let next := splitFor sp first perm
    RegionFiles ckpt next ∧ Basic.Space.RegionsOk next ∧ ∀ q, next.mapping? q=sp.mapping? q := by
  dsimp only [splitFor]
  split
  · exact ⟨f.splitAt _,ok.splitAt _,(Basic.Space.Regions.splitAt _ _ ok.2).2.2⟩
  · exact ⟨f,ok,fun _ => rfl⟩

/-- The first page of a file region has the region's own file identity. -/
private theorem startFile {sp : AddressSpace} {r : AddressSpace.Region} {start pg}
    (ok : Basic.Space.RegionsOk sp) (entry : (start,r)∈sp.regions.toList)
    (exists_ : ∃ m, sp.mapping? start=some m) (file : r.kind.filePage?=some pg) :
    ∃ m p, sp.mapping? start=some m ∧ m.kind.filePage?=some p := by
  obtain ⟨m,mapped⟩ := exists_
  have pos := ok.1 _ entry
  have h := region?_of_mem sp ok.2 (start,r) entry start ⟨Nat.le_refl _,by dsimp only at pos ⊢; omega⟩
  refine ⟨m,pg,mapped,?_⟩
  unfold AddressSpace.mapping? at mapped
  cases data : sp.pages.get? start with
  | none => rw [data] at mapped; contradiction
  | some d =>
    simp only [data,h,Option.pure_def] at mapped
    cases Option.some.inj mapped
    cases kind : r.kind <;> simp only [kind,AddressSpace.BackingKind.filePage?] at file <;> try contradiction
    all_goals simpa only [AddressSpace.Region.mapping,kind,AddressSpace.BackingKind.advance,AddressSpace.BackingKind.filePage?,Nat.sub_self,Nat.add_zero] using file

theorem RegionFiles.protectOne {ckpt sp start n} (files : RegionFiles ckpt sp) (ok : Basic.Space.RegionsOk sp)
    (small : n≤1) (present : ∃ m, sp.mapping? start=some m)
    (outside : ∀ {m f}, sp.mapping? start=some m → m.kind.filePage?=some f → False)
    (perm : AddressSpace.Permissions) : RegionFiles ckpt (sp.protectPages start n perm) := by
  let a := splitFor sp start perm
  let b := splitFor a (start+n) perm
  have ha := splitFacts files ok start perm
  have hb := splitFacts ha.1 ha.2.1 (start+n) perm
  have unchanged (q : Nat) : b.mapping? q=sp.mapping? q := (hb.2.2 q).trans (ha.2.2 q)
  unfold AddressSpace.protectPages AddressSpace.modifyRegions
  dsimp only
  split
  · exact files
  · let f := fun (key : Nat) (r : AddressSpace.Region) =>
      if start≤key && key<start+n then {r with permissions:=perm} else r
    change RegionFiles ckpt {b with regions:=b.regions.map f}
    intro key modified found
    have em : (key,modified)∈(b.regions.map f).toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
    rw [Std.TreeMap.toList_map] at em
    obtain ⟨⟨base,orig⟩,old,eqn⟩ := List.mem_map.mp em
    cases eqn
    have src := hb.1 base orig (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp old)
    by_cases affected : start≤base ∧ base<start+n
    · have atStart : base=start := by omega
      subst base
      rw [show f start orig={orig with permissions:=perm} by simp [f,affected.2]]
      intro pg file
      have live : ∃ m, b.mapping? start=some m := by rw [unchanged]; exact present
      obtain ⟨m,p,hm,hp⟩ := startFile hb.2.1 old live file
      exact (outside ((unchanged start).symm.trans hm) hp).elim
    · simpa only [f,Bool.and_eq_true,decide_eq_true_eq,ite_eq_right affected] using src

/-- The concrete mprotect receipt gives a present anonymous page throughout
    the request and excludes a file page at its first aligned address. -/
theorem protectRegions {ckpt k raw sp n} (policy : RegionFiles ckpt sp) (ok : Basic.Space.RegionsOk sp)
    (sel : Memory.space k=sp) (page : Mallocng.HeapProtectPage k raw) (small : n≤1)
    (perm : AddressSpace.Permissions) : RegionFiles ckpt (sp.protectPages (raw.arg1.toNat/BackingStore.pageSize) n perm) := by
  obtain ⟨mp,mapped,_,_⟩ := page.mapped 0 (by decide)
  rw [Nat.add_zero,sel] at mapped
  apply policy.protectOne ok small ⟨mp,mapped⟩ _ perm
  intro m p hm hp
  have m0 : (Memory.space k).mappingAt? raw.arg1.toNat=some m := by rw [sel]; exact hm
  have no := Mallocng.ScratchDepth.Interior.protect_file_outside page m0 hp
  rw [page.length] at no
  change raw.arg1.toNat<raw.arg1.toNat ∨ raw.arg1.toNat+4096≤raw.arg1.toNat at no
  omega

end ProvableZdr.Llama2c.Calls.AllocatorReplies
