import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketClose
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeRows
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameLayout

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Receive

/-- A scalar copy into the launch buffers can change their backing bytes. The mappings,
allocator and inode pages are preserved, as are all bytes on pages outside PID 1's BSS. -/
structure CopyMemory (before after : KernelData) : Prop where
  spaces : after.spaces = before.spaces
  cursor : after.backing.nextPage = before.backing.nextPage
  files : after.fileSystem = before.fileSystem
  outside : ∀ p, (∀ sp, before.space? ⟨0⟩ = some sp → ∀ a, Pid1BssAddress a →
    VM.backingPage sp a ≠ some p) → ∀ off < BackingStore.pageSize, after.backing.read p off = before.backing.read p off

theorem CopyMemory.same {k u : KernelData} (spaces : u.spaces = k.spaces) (back : u.backing = k.backing)
    (files : u.fileSystem = k.fileSystem) : CopyMemory k u := by
  refine ⟨spaces,congrArg BackingStore.nextPage back,files,?_⟩
  intro p _ off _; rw [back]

theorem CopyMemory.trans {k u v} (first : CopyMemory k u) (last : CopyMemory u v) : CopyMemory k v := by
  refine ⟨last.spaces.trans first.spaces,last.cursor.trans first.cursor,last.files.trans first.files,?_⟩
  intro p away n bound
  exact (last.outside p (fun sp row => away sp (by simpa only [KernelData.space?,first.spaces] using row)) n bound).trans
    (first.outside p away n bound)

theorem CopyMemory.copy {k u : KernelData} {a bytes} (ready : BssSpaceReady k)
    (inside : ∀ i < bytes.length, Pid1BssAddress (a+i)) (copy : k.copyToUser a bytes = some u) : CopyMemory k u := by
  obtain ⟨rel,_,_⟩ := ReadParts.bss_copyToUser_krel (buf := a) (count := bytes.length) ready copy inside
    (fun i bound => ⟨i,bound,rfl⟩)
  exact ⟨rel.bss.spaces,rel.bss.nextPage,rel.bss.fileSystem,rel.extra.bssPages⟩

theorem CopyMemory.layout {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (frame : CopyMemory e.before.external e.after.external)
    (home : ∀ t, e.after.external.task? pid1 = some t → t.space = ⟨0⟩) :
    Control.ImageLayout (h ++ [e]) e.after ∧ Control.PrivateBacking e.after ∧ Control.PrivateWrites e.after.external := by
  have m := inv.endpoint.refined.machine
  have space : e.after.external.space? ⟨0⟩ = e.before.external.space? ⟨0⟩ := by simp only [KernelData.space?,frame.spaces]
  refine ⟨⟨home,?_⟩,m.backingPages.of_frame space (Nat.le_of_eq frame.cursor.symm),?_⟩
  · obtain ⟨arg,cfg,choice,sp,boot,vm,bound,contents⟩ := m.images.source
    refine ⟨arg,cfg,choice,sp,by cases h <;> exact boot,space.trans vm,frame.cursor ▸ bound,?_⟩
    intro seg member off short
    obtain ⟨mapped,bytes⟩ := contents seg member off short
    refine ⟨mapped,fun ro file => Eq.trans ?_ (bytes ro file)⟩
    apply (privconst% ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameLayout ProvableZdr.Gate.Proof.ReadParts.readByte?_of_pages)
    intro p atRead off' limit
    apply frame.outside p _ off' limit
    intro vm' same a bss atCopy
    cases Option.some.inj (same.symm.trans vm)
    have loc {x} (page : VM.backingPage sp x = some p) :
        LinuxUserProofs.Memory.location sp x = some (p,x % BackingStore.pageSize) := by
      rw [VM.location_eq_backingPage,page]; rfl
    exact (privconst% ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameLayout ProvableZdr.Gate.Proof.ReadParts.loaded_page_not_bss)
      member file bss ((m.backingPages sp vm).unique _ _ _ (VM.location_backing_page (loc atCopy))
        (VM.location_backing_page (loc atRead)))
  · exact ⟨fun sp row => m.privateWrites.anonymous sp (space ▸ row),
      fun sp row a mp pb found wr back mem => m.privateWrites.disjoint sp (space ▸ row) a mp pb found wr back (frame.files ▸ mem)⟩

/-- The scalar target is fully mapped before the first native copy. -/
theorem bss_access {k : KernelData} (ready : BssSpaceReady k) {a n}
    (inside : ∀ i < n, Pid1BssAddress (a+i)) : VM.AccessOk k .write a n := by
  obtain ⟨t,found,home⟩ := ready.task
  obtain ⟨sp,vm,pages,_⟩ := ready.space
  apply VM.AccessOk.of_full (space := sp)
  · simp [KernelData.currentSpace?,KernelData.currentTask?,ready.cur,found,home,vm]
  · apply (privconst% ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel ProvableZdr.Gate.Proof.ReadParts.bss_accessiblePrefix) _ inside
    intro x bss
    obtain ⟨mp,bp,atM,back,_,write,alloc⟩ := pages x bss
    exact ⟨mp,bp,atM,back,write,alloc⟩

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
