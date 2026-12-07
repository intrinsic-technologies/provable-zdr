import ProvableZdr.Llama2c.ReadCheckpoint.SingleSpace
import ProvableZdr.Llama2c.ReadCheckpoint.CallbackSpace
import ProvableZdr.Llama2c.ReadCheckpoint.FreshLaunch
import ProvableZdr.Mallocng.LaunchSys
import ProvableZdr.Llama2c.ReadCheckpoint.OpenedFile

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserPrelude (LoadedWith)
open Musl.Stdio Img Llama2c.Calls Mallocng

namespace SingleSpaceId

theorem onlyCurrent {m} (h : SingleSpaceId m) : OnlyCurrentSpace m := by
  obtain ⟨task,now,only⟩ := h
  intro sid sp found
  obtain rfl := only sid sp found
  simpa only [KernelData.currentSpace?,now,Option.bind_some] using found

theorem phase {m k t} (h : SingleSpaceId m) (ph : PhaseChanged m k t) (cur : m.current=some t) :
    SingleSpaceId k := by
  obtain ⟨task,active,only⟩ := h
  obtain ⟨old,state,present,_,_,rfl⟩ := ph
  obtain rfl : old=task := Option.some.inj (present.symm.trans (by simpa [KernelData.currentTask?,cur] using active))
  exact ⟨{old with phase:=state},by simp [KernelData.currentTask?,cur,task?_setTask],only⟩

theorem reply {a tid e raw m} (h : SingleSpaceId (Fopen.input a.caller)) (r : Fopen.Reply a tid e raw m) :
    SingleSpaceId m := by
  obtain ⟨k,ret,back⟩ := r.result
  apply SingleSpaceId.phase (m:=k) _ back ((Fopen.memory ret).1.trans r.current)
  have before := h.phase r.before (r.before.current.symm.trans r.current)
  rcases ret with ⟨_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩ <;> exact before

/-- A's heap frame keeps other address-space keys absent, even when
malloc replaces the current space or releases an old heap region. -/
theorem afterHeap {c o H depth request} (pre : SingleSpaceId c.call.mem) (post : HeapPost c o H depth request) :
    SingleSpaceId o.store := by
  obtain ⟨task,cur,only⟩ := pre
  obtain ⟨t,phase,old,now⟩ := post.frame.kernel.currentTask
  obtain rfl := Option.some.inj (old.symm.trans cur)
  exact ⟨_,now,fun _ _ found => post.spaceDomain cur only found⟩

end SingleSpaceId

private theorem freshOfSpace {sp next inode} (h : UnmappedFile sp inode) (eq : next=sp) : UnmappedFile next inode := eq ▸ h

theorem spaceAndTaskAfterOpen {a : Fopen.Context} {tid o rs H inode}
    (observed : Fopen.HeapAt a tid o rs H) (nz : word o.values 0≠0)
    (one : SingleSpaceId a.caller.mem) (fresh : UnmappedFile (Memory.space a.caller.mem) inode) :
    SingleSpaceId o.store ∧ UnmappedFile (Memory.space o.store) inode ∧ o.store.current=some tid ∧
      (HeapWF a.E a.H → (Memory.space o.store).mappingAt? 0=(Memory.space a.caller.mem).mappingAt? 0) := by
  cases observed with
  | denied _ _ no => exact (nz no).elim
  | failed _ _ _ _ _ _ _ no => exact (nz no).elim
  | @opened e m v inner mid ans H r saved child _ ended nonzero _ store =>
    have spills := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
    have req : SingleSpaceId (Fopen.input a.caller) := one.kept spills
    have domain := (((req.reply r).kept child.frame).kept (Fdopen.prefixFrame inner))
    have same := Llama2c.Calls.reply r (r.before.current.symm.trans r.current)
    have view : Memory.space (OpenEntry.callMem inner true)=Memory.space a.caller.mem := (Fdopen.prefixFrame inner).space.trans (child.frame.space.trans (same.1.mspace.trans spills.space))
    have pre : UnmappedFile (Memory.space (OpenEntry.callMem inner true)) inode := freshOfSpace fresh view
    obtain ⟨args,allocated,A,_,fail|done_⟩ := ended
    · exact (nonzero fail.1).elim
    obtain ⟨_,fr,_⟩ := done_.frame
    have currentOf {m k W} (f : KeptBytes m k W) : k.current=m.current := by obtain ⟨_,rfl⟩ := f.eq; rfl
    obtain ⟨kernel,ret,back⟩ := r.result
    have atHeap : (OpenEntry.callMem inner true).current=some tid := (currentOf (Fdopen.prefixFrame inner)).trans
      ((currentOf child.frame).trans (back.current.trans ((Fopen.memory ret).1.trans r.current)))
    rw [store]
    exact ⟨(SingleSpaceId.afterHeap (c:=((a.wrap inner).heap args)) domain A.heap).kept fr,
      freshOfSpace (HeapPost.fileFresh A.heap pre) fr.space,(currentOf fr).trans (A.heap.frame.kernel.current.trans atHeap),
      fun wf => (congrArg (fun s : AddressSpace => s.mappingAt? 0) fr.space).trans
        ((A.heap.mappingAt_pageZero wf (by decide : 0<BackingStore.pageSize)).trans
          (congrArg (fun s : AddressSpace => s.mappingAt? 0) view))⟩

theorem spacesAfterOpen {a : Fopen.Context} {tid o rs H inode}
    (observed : Fopen.HeapAt a tid o rs H) (nz : word o.values 0≠0)
    (one : SingleSpaceId a.caller.mem) (fresh : UnmappedFile (Memory.space a.caller.mem) inode) :
    SingleSpaceId o.store ∧ UnmappedFile (Memory.space o.store) inode := by
  obtain ⟨space,unmapped,_,_⟩ := spaceAndTaskAfterOpen observed nz one fresh
  exact ⟨space,unmapped⟩

/-- The open syscall can install a descriptor and malloc can change
mappings. The loader's unique space ID and unmapped checkpoint survive both. -/
theorem AtEntry.openedSpace {c initial entryTid body s E H tp above phase tid v m rs}
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nonzero : word v 0≠0) (one : SingleSpaceId c.mem) (fresh : UnmappedFile (Memory.space c.mem) s.ckpt) :
    SingleSpaceId m ∧ UnmappedFile (Memory.space m) s.ckpt := by
  obtain ⟨_,H',observed,_⟩ := opened
  exact spacesAfterOpen observed nonzero (one.kept (entryFrame c)) (freshOfSpace fresh (entryFrame c).space)

end ProvableZdr.Llama2c.ReadCheckpoint
