import ProvableZdr.Gate.Proof.Machine.Extra.IoScalarWrite
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationPlain

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.ExecIsolation.IsolationProof Sub.PhaseWindows Sub.ChildExecPath KernelFrame

/-- Read and write operands in an address space with no file-backed regions
cannot encounter a mapped page past EOF, including after stack growth. -/
def FileFree (sid : AddressSpaceId) (k : KernelData) : Prop :=
  ∃ sp, k.space? sid = some sp ∧ NoFileRegions sp

theorem FileFree.of_eq {sid k u} (safe : FileFree sid k) (eq : u.space? sid = k.space? sid) :
    FileFree sid u := by obtain ⟨sp,found,regions⟩ := safe; exact ⟨sp,eq.trans found,regions⟩

theorem FileFree.grow {sid id k start n stack} (safe : FileFree sid k)
    (upper : k.mappingAt? id ((start+n)*BackingStore.pageSize) = some stack) :
    FileFree sid (StackGrowth.grow k id start n stack.permissions stack.kind) := by
  by_cases here : id = sid
  · subst id
    obtain ⟨sp,found,regions⟩ := safe
    have kind : stack.kind.filePage? = none := by
      simp only [KernelData.mappingAt?,found,Option.bind_some,AddressSpace.mappingAt?] at upper
      exact ParentBssValid.mapping_noFile regions upper
    by_cases zero : n = 0
    · subst n
      simpa only [StackGrowth.grow,beq_self_eq_true,ite_true] using (show FileFree sid k from ⟨sp,found,regions⟩)
    rw [Quiet.Handlers.grow_eq k sid start n _ _ zero]
    refine ⟨Quiet.Handlers.growMerge start n (sp.mapPages start k.backing.nextPage n stack.permissions stack.kind true),
      ?_,noFile_growMerge _ _ (noFile_mapRegion _ _ _ kind regions)⟩
    simp only [KernelData.space?,KernelData.modifySpace] at found ⊢
    simp [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self] at found ⊢
    simp [found]
  · apply safe.of_eq
    unfold StackGrowth.grow
    split
    · rfl
    · rw [TwoProcessFrame.modifySpace_peer _ here _]
      exact TwoProcessFrame.modifySpace_peer _ here _

private theorem FileFree.stores {sid k u} (safe : FileFree sid k) (trace : StoreEdits k u) :
    FileFree sid u := by
  induction trace with
  | refl => exact safe
  | backing => exact safe
  | trans _ _ first rest => exact rest (first safe)
  | @page k u id n copy =>
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨sp,found,⟨replacement,store⟩,_,rfl⟩ := copy
    by_cases here : id = sid
    · subst id
      obtain ⟨sp',row,nf⟩ := safe
      cases Option.some.inj (found.symm.trans row)
      refine ⟨sp.setPage n (.ofMapping replacement),?_,nf⟩
      simp only [KernelData.space?,KernelData.modifySpace,Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_modify_self] at found ⊢
      simp [found]
    · exact safe.of_eq (TwoProcessFrame.modifySpace_peer _ here _)

private instance (sid : AddressSpaceId) : ExactWalk.BodyCore (FileFree sid) where
  tables safe _ spaces _ _ _ _ _ _ := safe.of_eq (by simp only [KernelData.space?,spaces])
  task safe _ _ _ _ _ := safe
  stores := FileFree.stores
  queue _ _ safe := safe
  fatal {k} pid proc status safe _ _ _ := safe.of_eq (by
    have stored := Stored.groupExit k pid proc status (k.threadsInOrder pid)
    simp only [KernelData.space?,stored.spaces])

theorem FileFree.range {sid k} (safe : FileFree sid k) (ac : AddressSpace.Access) (addr len : Nat) :
    k.pastEndStop? sid ac addr len = none := by
  obtain ⟨sp,found,nf⟩ := safe
  simp only [KernelData.pastEndStop?,found]
  generalize amount : sp.accessiblePrefix k.backing ac addr len = n
  by_cases short : n < len
  · cases hit : sp.mappingAt? (addr+n) with
    | none => simp [amount,short,hit,guard,bind,Option.bind,pure,Pure.pure]
    | some m =>
      have no := ParentBssValid.mapping_noFile nf hit
      simp [amount,short,hit,KernelData.pastEndMayBeMapped,no,guard,bind,Option.bind,pure,Pure.pure,failure,Alternative.failure]
  · simp [amount,short,guard,bind,Option.bind,pure,Pure.pure,failure,Alternative.failure]

theorem writerSpaceAfter {h} {s : KernelState} {w tid} {c : KernelData.PendingSyscall s.external tid}
    {a b t wait} (site : BodyAt .write (h := h) (w := w) c a b t wait)
    (safe : FileFree c.task.space s.external) : FileFree t.space b.kernel := by
  obtain ⟨cur,src,_⟩ := pendingSyscall_lookup c
  obtain ⟨_,_,v,row,_,space,_⟩ := site.rows.caller _ _ cur src
  cases Option.some.inj (site.row.symm.trans row)
  rw [space]
  have stable := site.growth.induct_state safe (fun _ _ _ _ _ upper prior => prior.grow upper)
  have frame := CopyGrowth.kernel_after_growth site.growth
  have ready := Proof.Files.DeliveryReady.of_process site.machine.pid1.pid1Process site.machine.defaultActions
  have prepared : ExactWalk.State (FileFree c.task.space) a.kernel := by
    refine ⟨stable,?_,?_,site.vsocks⟩
    · rw [frame]; exact ⟨ready.root,ready.init,ready.actions⟩
    · rw [frame]; exact ⟨site.machine.pid1.noKvm.files,site.machine.pid1.noKvm.vms⟩
  obtain ⟨table,d,start,tab,fd,same,_,methods⟩ := writeMethods site
  have initial : ExactWalk.State (FileFree c.task.space) start.kernel := same ▸ prepared
  rcases methods with ⟨p,_,run⟩ | ⟨sid,_,run⟩
  · exact ((privconst% ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIODispatch
      ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIO.pipeWrite) _ _ _ _ _ initial run).1
  · exact (ExactIO.socketSend _ _ initial run).1

theorem writePipeAt {h} {s : KernelState} {w tid} {c : KernelData.PendingSyscall s.external tid}
    {a b t file addr count doneBytes}
    (site : BodyAt .write (h := h) (w := w) c a b t (.pipeWrite file addr count doneBytes))
    (spaces : (tid = pid1 ∨ childExecutable s tid ≠ some 4) → FileFree c.task.space s.external) :
    ParkFacts s tid c.entry b.kernel t (.pipeWrite file addr count doneBytes) := by
  obtain ⟨_,d,start,tab,fd,same,_,methods⟩ := writeMethods site
  rcases methods with ⟨p,target,run⟩ | ⟨sid,target,run⟩
  · obtain ⟨address,n,done,shape,flag,total⟩ := site.saved (scalar_pipe_write_accounted _ _ _ _ _ run)
    cases shape
    obtain ⟨f,hit,status,_⟩ := site.descriptions.kept _ _ (site.inputFile d tab).2
    refine ⟨?_,trivial,?_⟩
    · intro id mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨f,hit,fun _ _ => by simpa only [OpenFile.hasFlag,status] using flag⟩
    · intro scope
      have pages := writerSpaceAfter site (spaces scope)
      refine ⟨⟨total ▸ Nat.min_le_right ..,fun _ _ _ _ _ => pages.range ..⟩,?_,fun _ => site.number⟩
      exact fun _ => .inr ⟨site.number,_,_,_,_,rfl⟩
  · have shape := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SendFirstFile
        ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession.transfer_first) _ (same ▸ site.vsocks) run
    obtain ⟨_,bad,_⟩ := site.saved shape
    cases bad

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
