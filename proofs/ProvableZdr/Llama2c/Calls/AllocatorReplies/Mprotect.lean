import ProvableZdr.Llama2c.Calls.AllocatorReplies.ProtectRegion

namespace ProvableZdr.Llama2c.Calls.AllocatorReplies
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM

private theorem protectEffect {k : KernelData} {task sp raw ckpt}
    (cur : k.currentTask?=some task) (sel : k.space? task.space=some sp)
    (facts : SpaceFacts ckpt k) (page : Mallocng.HeapProtectPage k raw)
    (choice : RangeChoice (Mprotect.availablePages sp (.decode raw)) (Mprotect.mayFailWith (.decode raw))) :
    let out := (Mprotect.effect k task.space sp (.decode raw) choice).kernel
    Update ckpt k out ∧ (Basic.Space.FilesApart k → Basic.Space.FilesApart out) := by
  let a := Mprotect.Arguments.decode raw
  let eff := Mprotect.effect k task.space sp a choice
  change Update ckpt k eff.kernel ∧ (Basic.Space.FilesApart k → Basic.Space.FilesApart eff.kernel)
  have before : Memory.space k=sp := by simp [Memory.space,KernelData.currentSpace?,cur,sel]
  have ok : Basic.Space.RegionsOk sp := before ▸ facts.ordered
  have files : RegionFiles ckpt sp := before ▸ facts.regions
  have nx : a.permissions.execute=false := by
    change (raw.arg3 &&& PROT_EXEC != 0)=false
    rw [page.protection]; decide
  have length : a.length=4096 := page.length
  have one : Range.pageCount a.length=1 := by rw [length]; rfl
  have positive : (a.length==0)=false := by rw [length]; rfl
  cases valid : Mprotect.validate a with
  | some errno =>
    simp only [eff,Mprotect.effect,valid,Effect.returning]
    exact ⟨Update.refl facts,id⟩
  | none =>
    obtain ⟨next,curr,dst,order,wp,br,store,rel,outside,_⟩ := Basic.Space.mprotect_space cur sel ok (eff:=eff) (choice:=choice) rfl valid positive one
    have region : RegionFiles ckpt (Memory.space eff.kernel) := by
      obtain ⟨n,split_,bound,eqn,_⟩ := Basic.Space.mprotect_normal (eff:=eff) (choice:=choice) rfl valid positive
      rw [one] at bound
      let first := a.address.toNat / BackingStore.pageSize
      let sp' := sp.protectPages first n a.permissions
      have kept : RegionFiles ckpt sp' := protectRegions files ok before page bound _
      have at_ := Basic.Space.space_modify cur sel (·.protectPages first n a.permissions)
      have cur' : (Mprotect.protect k task.space a n).currentTask?=some task := cur
      have sel' : (Mprotect.protect k task.space a n).space? task.space=some sp' := by
        simpa only [KernelData.currentSpace?,cur',Option.bind_some] using (show (Mprotect.protect k task.space a n).currentSpace?=some sp' from at_.2)
      rw [eqn]
      cases split_ with
      | false => exact at_.1.symm ▸ kept
      | true =>
        have ds := (Basic.Space.space_modify cur' sel' (·.splitRange first (Range.pageCount a.length))).1
        exact ds.symm ▸ kept.splitRange _ _
    have backing : eff.kernel.backing=k.backing := by rw [store]
    have tree : eff.kernel.fileSystem=k.fileSystem := by rw [store]
    refine ⟨?_,?_⟩
    rotate_left
    · intro apart x mp q mapped writable backed
      change (Memory.space eff.kernel).mappingAt? x=some mp at mapped
      change q ∉ eff.kernel.fileSystem.pages
      rw [dst] at mapped
      rw [tree]
      have old (same : next.mappingAt? x=sp.mappingAt? x) : q ∉ k.fileSystem.pages :=
        apart x mp q (by rw [before]; exact same.symm.trans mapped) writable backed
      by_cases out : Basic.Space.Outside (a.address.toNat / BackingStore.pageSize) 1 x
      · exact old (outside x out)
      rcases rel x with same|perms
      · exact old same
      rw [perms] at mapped
      obtain ⟨original,found,rfl⟩ := Option.map_eq_some_iff.mp mapped
      have aligned := page.aligned
      change ¬(x/4096 < raw.arg1.toNat/4096 ∨ raw.arg1.toNat/4096+1 ≤ x/4096) at out
      apply page.noFile x (by omega) (by rw [page.length]; change x < raw.arg1.toNat + 4096; omega) original q
      · rwa [before]
      · exact backed
    refine ⟨⟨region,?_,⟨fun p member => backing ▸ facts.allocated.files p (tree ▸ member),?_⟩,
      tree,fun _ _ _ _ => by rw [backing]⟩,dst.symm ▸ order⟩
    · intro x m mapped exec
      change (Memory.space eff.kernel).mappingAt? x=some m at mapped
      rw [dst] at mapped
      rw [before]
      rcases rel x with same|perms
      · exact ⟨m,same.symm.trans mapped,exec⟩
      · rw [perms] at mapped
        obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp mapped
        exact ⟨old,found,by change a.permissions.execute=true at exec; rw [nx] at exec; contradiction⟩
    · intro x p off located
      change Memory.location (Memory.space eff.kernel) x=some (p,off) at located
      rw [dst] at located
      rw [backing]
      apply facts.allocated.mapped x p off
      rw [before]
      rcases rel x with same|perms
      · simpa only [Memory.location,AddressSpace.resolve,same] using located
      · cases old : sp.mappingAt? x with
        | none => simp [Memory.location,AddressSpace.resolve,perms,old] at located
        | some mp =>
          cases cell : mp.backing <;>
            simpa [Memory.location,AddressSpace.resolve,perms,old,cell] using located

/-- An accepted allocator mprotect changes permissions on at most the one
    certified anonymous page. Even a partial failure cannot make an inode
    region writable or introduce executable memory. -/
theorem mprotect {k dest : KernelData} {task sp raw answers cpu val ckpt}
    (cur : k.currentTask?=some task) (sel : k.currentSpace?=some sp) (clean : NoKvm k)
    (page : Mallocng.HeapProtectPage k raw) (facts : SpaceFacts ckpt k)
    (ran : Syscalls.execute k Mprotect.number raw answers cpu=.ok ⟨.returns val,dest,[]⟩) :
    Update ckpt k dest ∧ (Basic.Space.FilesApart k → Basic.Space.FilesApart dest) := by
  let a := Mprotect.Arguments.decode raw
  have nx : a.permissions.execute=false := by
    change (raw.arg3 &&& PROT_EXEC != 0)=false
    rw [page.protection]; decide
  by_cases supported : Mprotect.supported sp a=true
  · obtain ⟨_,bad⟩|⟨choice,eff,eqn,done_⟩ := Basic.Space.mprotect_every k task sp raw answers cpu cur sel clean nx supported
    · rw [ran] at bad; contradiction
    subst eff
    rw [ran] at done_
    cases done_
    have found : k.space? task.space=some sp := by simpa only [KernelData.currentSpace?,cur,Option.bind_some] using sel
    exact protectEffect cur found facts page choice
  · have apic := Basic.Space.apicOverlaps_noKvm clean task.space a.address.toNat (Range.byteLength a.length)
    have bad : (Outcome.returns <$> Mprotect.execute a).run ⟨k,answers,[],none,cpu⟩=.error .unsupported := by
      simp [Mprotect.execute,KernelData.driverProtects,apic,nx,supported,getCurrentTask,getAddressSpace,
        cur,sel,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,
        Except.bind,Except.pure,Functor.map,StateT.map]
      rfl
    change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> Mprotect.execute a)) cpu=_ at ran
    rw [runOutcome_release_error _ _ _ _ bad] at ran; contradiction

end ProvableZdr.Llama2c.Calls.AllocatorReplies
