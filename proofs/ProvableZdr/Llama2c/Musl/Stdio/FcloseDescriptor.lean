import ProvableZdr.Llama2c.Musl.Stdio.FcloseRetained

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img

private theorem ftCompare (a b : FileTableId) : compare a b=compare a.val b.val := by
  cases a; cases b; simp [compare,instOrdFileTableId.ord]

local instance : Std.TransCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_swap := by intros; simp only [ftCompare]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by intros; simp only [ftCompare] at *; exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

local instance : Std.LawfulEqCmp (compare : FileTableId → FileTableId → Ordering) where
  eq_of_compare := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg FileTableId.mk ((Std.compare_eq_iff_eq).mp ((ftCompare _ _).symm.trans h))

private theorem held {k : KernelData} {table id fd entry} (nt : k.fileTables.get? id=some table)
    (atFd : table.descriptors.get? fd=some entry) : k.openFileHeld entry.openFileId=true := by
  have tab : (id,table)∈k.fileTables.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr nt
  have slot : (fd,entry)∈table.descriptors.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr atFd
  have anySlot : table.descriptors.toList.any (fun x => x.2.openFileId==entry.openFileId)=true :=
    List.any_eq_true.mpr ⟨_,slot,by simp⟩
  have anyTab : k.fileTables.toList.any (fun x => x.2.descriptors.toList.any (fun y => y.2.openFileId==entry.openFileId))=true :=
    List.any_eq_true.mpr ⟨_,tab,anySlot⟩
  simp [KernelData.openFileHeld,KernelData.openFileHeldByDescriptorOrWait,anyTab]

private theorem eraseOther {t : OpenFileTable} {id keep f} (ne : id≠keep) (seen : t.openFiles.get? keep=some f)
    (target : Mallocng.StaticTarget f.target) : (t.erase id).openFiles.get? keep=some f := by
  unfold OpenFileTable.erase OpenFileTable.mapEpolls
  simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map,Std.TreeMap.getElem?_erase] at seen ⊢
  have cmp : compare id keep≠.eq := fun e => ne (Std.compare_eq_iff_eq.mp e)
  simp only [cmp,↓reduceIte,seen,Option.map_some]
  rcases target with ⟨_,t⟩|⟨_,t⟩|t <;> simp only [t, OpenTarget.testEpoll]

/-- Closing a regular FILE preserves the description for every surviving
static target, including another descriptor that refers to the same open file. -/
theorem releaseOther {k : KernelData} {id opened inode target next table ft fd entry}
    (old : k.openFiles.openFiles.get? id=some opened) (regular : opened.target=.file inode)
    (seen : k.openFiles.openFiles.get? entry.openFileId=some next) (type_ : next.target=target) (static : Mallocng.StaticTarget target)
    (tableFound : k.fileTables.get? ft=some table) (slot : table.descriptors.get? fd=some entry) (nk : NoKvm k) :
    (if k.openFileHeld id then k else releasedFileResources k id).openFiles.openFiles.get? entry.openFileId=some next := by
  split
  · exact seen
  · rename_i unheld
    have ne : id≠entry.openFileId := by intro eq; subst id; exact unheld (held tableFound slot)
    simp only [releasedFileResources, releaseDriver_noKvm nk id, old, regular, OpenTarget.testPipe]
    exact eraseOther ne seen (type_ ▸ static)

theorem descriptorAfterClose {k dst : KernelData} {args : RawArguments} {fd target inode}
    (eff : CloseOutcome k args 0 dst) (nk : NoKvm k) (ready : CloseReady k args)
    (live : DescriptorIs k (args.arg1.setWidth 32).toNat (.file inode))
    (other : DescriptorIs k fd target) (different : fd≠(args.arg1.setWidth 32).toNat) (static : Mallocng.StaticTarget target) :
    DescriptorIs dst fd target := by
  obtain ⟨t,e,op,tab,closed,opened,kind⟩ := live
  obtain ⟨u,d,f,ut,atFd,found,targetEq⟩ := other
  have tabEq := Option.some.inj (ut.symm.trans tab)
  subst t
  have table := Close.erased ready eff
  cases eff with
  | @closed task actual erased current selected selectedFd _ _ =>
    have eqTab := Option.some.inj (selected.symm.trans ut)
    subst actual
    have eqEntry := Option.some.inj (selectedFd.symm.trans closed)
    subst erased
    let removed := (args.arg1.setWidth 32).toNat
    have start : k.fileTables[task.fileTable]?=some u := by simpa [KernelData.currentFileTable?,current,KernelData.fileTable?] using ut
    let next := k.modifyFileTable task.fileTable (·.erase removed)
    have keptTab : next.fileTables.get? task.fileTable=some (u.erase removed) := by
      change (k.fileTables.modify task.fileTable (·.erase removed))[task.fileTable]?=_
      rw [Std.TreeMap.getElem?_modify_self,start]; rfl
    have slot : (u.erase removed).descriptors.get? fd=some d := by
      change (u.descriptors.erase removed)[fd]?=_
      rw [Std.TreeMap.getElem?_erase]; split
      · rename_i eq; exact False.elim (different (Std.compare_eq_iff_eq.mp eq).symm)
      · exact atFd
    have ok : NoKvm next := ⟨nk.files,nk.vms⟩
    exact ⟨u.erase removed,d,f,table.trans (by rw [ut]; rfl),slot,
      releaseOther (k:=next) opened kind found targetEq static keptTab slot ok,targetEq⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
