import ProvableZdr.Gate.Contracts.Cleanup.TerminalScrub

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Control Loader

private theorem initial_page {sp : AddressSpace} {a m p}
    (mapped : sp.mappingAt? a = some m) (back : m.backing = some p) :
    (sp.pages[a / BackingStore.pageSize]?).bind (·.backing) = some p := by
  obtain ⟨page,atPage,kind⟩ := VM.backingPage_page
    (show VM.backingPage sp a = some p by simp [VM.backingPage,mapped,back])
  rw [Std.TreeMap.get?_eq_getElem?] at atPage
  rw [atPage]
  exact kind

/-- When two segment mappings still agree with the boot image, different
write permissions imply different physical pages. -/
theorem loaded_pages_separate {arg config choice} {a b : Nat} {m v : AddressSpace.Mapping} {p q}
    (left : (Loader.image Qemu.image arg config choice).space.mappingAt? a = some m)
    (right : (Loader.image Qemu.image arg config choice).space.mappingAt? b = some v)
    (lp : m.backing = some p) (rp : v.backing = some q)
    (rwPage : m.permissions.write = true) (roPage : v.permissions.write = false) : p ≠ q := by
  rintro rfl
  have same := VM.image_page_backing_injective Qemu.image arg config choice _ _ _
    (initial_page left lp) (initial_page right rp)
  unfold AddressSpace.mappingAt? at left right
  rw [same] at left
  cases Option.some.inj (left.symm.trans right)
  rw [rwPage] at roPage
  contradiction

/-- Each terminal byte store retains the mappings of all twelve loaded
segments and the exact original bytes of every immutable segment. -/
theorem terminal_scrub_images {h s w u} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x4000a7) (i : StepInputs)
    (step : Engine.step P s (.run i) = .next u []) :
    ImageLayout (h ++ [⟨s,.run i,u,[]⟩]) u := by
  let layout := inv.endpoint.refined.machine.images
  obtain ⟨arg,config,choice,sp,boot,vm,extent,segments⟩ := layout.source
  obtain ⟨n,after,inside,_,run,_,_,_,_,_,_,store,_⟩ := terminal_scrub_iteration inv active pc i
  cases (Step.Result.next.inj (run.symm.trans step)).1
  obtain ⟨ref,_,spaceId⟩ := inv.endpoint.refined.machine.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have selected : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?,active.1,task,spaceId,vm]
  let bss : LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩
  have bssIn : bss ∈ Qemu.image.loads :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  obtain ⟨dstSpace,m,p,found,atDst,mback,mperm,_,_⟩ := layout.segment bssIn (show n < bss.memsz from inside)
  cases Option.some.inj (found.symm.trans vm)
  change sp.mappingAt? (0x408000+n) = some m at atDst
  have origDst := (segments bss bssIn n inside).1.symm.trans atDst
  have writable : m.permissions.write = true := by
    rw [mperm]
    decide
  rw [Memory.writeByte_eq,selected,LinuxUserProofs.Memory.writeByte,
    Memory.location_of_mapping _ _ _ _ atDst mback] at store
  refine ⟨?_,arg,config,choice,sp,?_,?_,?_,?_⟩
  · intro t existsTask
    exact layout.taskSpace _ (by simpa only [store, KernelData.task?] using existsTask)
  · cases h <;> exact boot
  · rw [store]; exact vm
  · rw [store]; exact extent
  · intro seg present off bound
    obtain ⟨same,bytes⟩ := segments seg present off bound
    refine ⟨same,?_⟩
    intro ro file
    rw [← bytes ro file,store]
    obtain ⟨other,v,q,otherVm,atSrc,vback,vperm,_,_⟩ := layout.segment present bound
    cases Option.some.inj (otherVm.symm.trans vm)
    have apart := loaded_pages_separate origDst (same.symm.trans atSrc) mback vback writable (vperm ▸ ro)
    simp [AddressSpace.readByte?,AddressSpace.resolve,atSrc,vback,Memory.read_write,
      Nat.mod_lt _ (show 0 < BackingStore.pageSize by decide),apart]

/-- The REP either repeats or falls through to pause. Neither PC is a dispatcher
stack cut. The store changes only backing bytes, preserving private-page separation. -/
theorem terminal_scrub_dispatcher_private {h s w u} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x4000a7) (i : StepInputs)
    (step : Engine.step P s (.run i) = .next u []) :
    DispatcherFrame u ∧ PrivateWrites u.external := by
  obtain ⟨n,after,_,_,run,rip,_,_,_,_,_,store,_⟩ := terminal_scrub_iteration inv active pc i
  cases (Step.Result.next.inj (run.symm.trans step)).1
  rw [Memory.writeByte_eq] at store
  have selected : u.external.current = some pid1 := by rw [store]; exact active.1
  have user : (u.external.task? pid1).any (fun t => t.phase.isUser) = true := by
    rw [store]; exact active.2
  have context := Control.activeContext selected user
  have sites : u.RIP = 0x4000a7 ∨ u.RIP = 0x4000a9 := by rw [rip]; split <;> simp
  have cut {ctx} (found : scrubContext u = some ctx) :
      ctx.RIP = 0x4000a7 ∨ ctx.RIP = 0x4000a9 := by
    cases Option.some.inj (found.symm.trans context)
    exact sites
  constructor
  · constructor
    · intro ctx found pos
      rcases cut found with here | here <;> rw [here] at pos <;>
        exact (of_decide_eq_false (by decide) pos).elim
    · intro ctx found pos
      rcases cut found with here | here <;> rw [here] at pos <;>
        exact (of_decide_eq_false (by decide) pos).elim
    · intro ctx found target ret pos
      have member := List.mem_map_of_mem (f := Prod.fst) pos
      change ctx.RIP.toNat ∈ ReleasePC.cryptoCalls.map Prod.fst at member
      rcases cut found with here | here <;> rw [here] at member <;>
        exact (of_decide_eq_false (by decide +kernel) member).elim
    all_goals
      intro ctx found site
      rcases cut found with here | here <;> rw [here] at site <;> contradiction
  · rw [store]
    exact ⟨inv.endpoint.refined.machine.privateWrites.anonymous,
      inv.endpoint.refined.machine.privateWrites.disjoint⟩

end ProvableZdr.Gate.Proof.Cleanup
