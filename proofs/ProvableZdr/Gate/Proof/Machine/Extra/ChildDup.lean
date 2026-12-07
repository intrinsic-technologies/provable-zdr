import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsCore
import ProvableZdr.Gate.Proof.Machine.Extra.RetainedPipe

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The inherited status writer fits in the saved 32-bit word and is never
one of the three descriptors overwritten by the child's dup2 calls. -/
theorem statusFd_bounds {s : KernelState} {p : AttemptChannels} (mi : MachineInv s)
    (status : descriptorFile? s pid1 p.statusFd = some (Llama2c.pipeFile p.status 1))
    (input : descriptorFile? s pid1 2 = some (Llama2c.pipeFile p.input 0)) :
    3 ≤ p.statusFd ∧ p.statusFd < 8 := by
  have zero : p.statusFd ≠ 0 := by
    intro eq
    have hit := eq ▸ status
    rcases mi.fds.1.1 with empty | ⟨file,found,target⟩
    · rw [hit] at empty; contradiction
    · cases Option.some.inj (found.symm.trans hit)
      rcases target with bad | bad <;> cases bad
  have one : p.statusFd ≠ 1 := by
    intro eq
    have hit := eq ▸ status
    rcases mi.fds.1.2.1 with empty | ⟨file,found,sock,target⟩
    · rw [hit] at empty; contradiction
    · cases Option.some.inj (found.symm.trans hit)
      cases target
  have two : p.statusFd ≠ 2 := by
    intro eq
    rw [eq,input] at status
    exact (by decide : (0 : BitVec 32) ≠ 1) (congrArg OpenFile.status (Option.some.inj status))
  have upper := mi.fds.1.2.2.2.2.2.2.2.2 p.statusFd
  refine ⟨by omega,?_⟩
  by_cases over : 8 ≤ p.statusFd
  · rw [upper over] at status; contradiction
  · omega

/-- The insertion used by the successful kernel replacement advances precisely
one slot of the child's table. Each of the three source slots is read in the
table that exists immediately before that replacement. -/
theorem setupTable_insert {s : KernelState} {tid : Tid} {j : Nat} {task : Task} {tab : FileTable}
    {entry : DescriptorEntry} (progress : SetupTable s tid j) (more : j < 3)
    (found : s.external.task? tid = some task) (tableAt : s.external.fileTable? task.fileTable = some tab)
    (src : tab.descriptors.get? (dup2Src j) = some entry) :
    SetupTable {s with external := s.external.modifyFileTable task.fileTable (·.insert j ⟨entry.openFileId,false⟩)}
      tid (j+1) := by
  obtain ⟨t,table,i,o,a,b,fi,fo,ht,lookup,hi,ti,si,ho,to_,so,diff,_,flags,x0,x1,x2,sourceI,sourceO⟩ := progress
  cases Option.some.inj (ht.symm.trans found)
  cases Option.some.inj (lookup.symm.trans tableAt)
  let next := tab.insert j ⟨entry.openFileId,false⟩
  refine ⟨task,next,i,o,a,b,fi,fo,found,?_,hi,ti,si,ho,to_,so,diff,by omega,?_,?_⟩
  · simp [fileTable?_modifyFileTable,tableAt,next]
  · intro fd e slot
    change (tab.insert j _).descriptors.get? fd = some e at slot
    rw [descriptors_insert] at slot
    split at slot
    · rename_i same
      cases Option.some.inj slot
      simp [same]
    · rename_i ne
      change fd ≠ j at ne
      have strict : (fd < j) ↔ fd < j+1 :=
        ⟨Nat.lt_succ_of_lt,fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne⟩
      exact (flags fd e slot).trans strict
  · change (0 < j+1 → (tab.insert j _).descriptors.get? 0 = _) ∧
      (1 < j+1 → (tab.insert j _).descriptors.get? 1 = _) ∧
      (2 < j+1 → (tab.insert j _).descriptors.get? 2 = _) ∧
      (j+1 < 3 → (tab.insert j _).descriptors.get? 2 = _) ∧
      (tab.insert j _).descriptors.get? 5 = _
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases casesJ with rfl | rfl | rfl
    · change tab.descriptors.get? 2 = some entry at src
      cases Option.some.inj ((sourceI (by decide)).symm.trans src)
      simp only [descriptors_insert]
      simp [-Std.TreeMap.get?_eq_getElem?,sourceI,sourceO]
    · change tab.descriptors.get? 5 = some entry at src
      cases Option.some.inj (sourceO.symm.trans src)
      simp only [descriptors_insert]
      simp [-Std.TreeMap.get?_eq_getElem?,x0,sourceI,sourceO]
    · change tab.descriptors.get? 5 = some entry at src
      cases Option.some.inj (sourceO.symm.trans src)
      simp only [descriptors_insert]
      simp [-Std.TreeMap.get?_eq_getElem?,x0,x1,sourceO]

/-- Both pipe descriptions still have a descriptor at each table stage, even
after the third dup replaces the input end formerly in slot 2. -/
theorem setupTable_release {s : KernelState} {u : KernelData} {tid j closing es}
    (old : SetupTable s tid j) (clean : VM.NoKvm s.external) (sockets : OnlyVsockSockets s.external)
    (released : s.external.releaseOpenFileCheckedE closing = .ok (u,es)) :
    SetupTable {s with external := u} tid j := by
  obtain ⟨t,table,i,o,a,b,fi,fo,found,tab,hi,ti,si,ho,to_,so,diff,le,flags,x0,x1,x2,srcI,srcO⟩ := old
  have keep := Quiet.releaseChecked sockets released
  have openedI : u.openFiles.openFiles.get? i = some fi := by
    by_cases begun : 0 < j
    · exact releaseChecked_pipe clean sockets released tab (x0 begun) hi ti
    · exact releaseChecked_pipe clean sockets released tab (srcI (by omega)) hi ti
  have openedO := releaseChecked_pipe clean sockets released tab srcO ho to_
  refine ⟨t,table,i,o,a,b,fi,fo,?_,?_,openedI,ti,si,openedO,to_,so,diff,le,flags,x0,x1,x2,srcI,srcO⟩
  · simpa only [KernelData.task?,keep.tasks] using found
  · simpa only [KernelData.fileTable?,keep.tables] using tab

/-- The successful replacement in the syscall body updates the actual table
at the selected child, including a final release of the old target slot. -/
theorem setupTable_replaced {s : KernelState} {u : KernelData} {tid j}
    (old : SetupTable s tid j) (more : j < 3) (current : s.external.current = some tid)
    (clean : VM.NoKvm s.external) (sockets : OnlyVsockSockets s.external)
    (placed : Installs.Replaced s.external u (dup2Src j) j false) :
    SetupTable {s with external := u} tid (j+1) := by
  obtain ⟨tab,task,d,tableAt,caller,src,change⟩ := placed
  have found : s.external.task? tid = some task := by simpa [KernelData.currentTask?,current] using caller
  have atTab : s.external.fileTable? task.fileTable = some tab := by
    simpa [KernelData.currentFileTable?,caller] using tableAt
  have next := setupTable_insert old more found atTab (src ▸ d.descriptorPresent)
  rcases change with rfl | ⟨id,events,released⟩
  · exact next
  · let mid := s.external.modifyFileTable task.fileTable (·.insert j ⟨d.entry.openFileId,false⟩)
    exact setupTable_release (s := {s with external := mid}) next ⟨clean.files,clean.vms⟩ sockets released

open LinuxUser.Syscalls LinuxUser.Syscalls.Files in
/-- Invert the full dispatcher, including the return-time driver sweep. Its
result identifies either an unchanged kernel and errno or the actual table replacement. -/
theorem dup2_dispatch_result {k : KernelData} {raw : LinuxUser.Syscalls.RawArguments} {answers cpu r j}
    (clean : VM.NoKvm k) (sockets : OnlyVsockSockets k) (more : j < 3)
    (source : (raw.arg1.setWidth 32).toNat = dup2Src j)
    (dest : (raw.arg2.setWidth 32).toNat = j)
    (ran : Syscalls.execute k 33 raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ ((v.msb = true ∧ r.kernel = k) ∨
      (v = BitVec.ofNat 64 j ∧ Installs.Replaced k r.kernel (dup2Src j) j false)) := by
  have which : catalog.lookup 33 = some (Handler.returning fun a => Dup2.execute (Dup2.Arguments.decode a)) := rfl
  obtain ⟨v,last,space,post,body,out,sweep,result⟩ := ProvableZdr.Gate.Proof.Files.dispatch_return which ran
  let args := Dup2.Arguments.decode raw
  have different : args.oldDescriptor ≠ args.newDescriptor := by
    intro eq
    have both : dup2Src j = j := source.symm.trans ((congrArg BitVec.toNat eq).trans dest)
    unfold dup2Src at both
    split at both <;> omega
  have rawResult := Installs.dup2_distinct_result args different body
  change (v.msb = true ∧ last.kernel = k) ∨
    v = args.newDescriptor.signExtend 64 ∧ Installs.Replaced k last.kernel _ _ false at rawResult
  have src : args.oldDescriptor.toNat = dup2Src j := source
  have dst : args.newDescriptor.toNat = j := dest
  rw [src,dst] at rawResult
  have lastClean : VM.NoKvm last.kernel := by
    rcases rawResult with ⟨_,eq⟩ | ⟨_,tab,task,d,_,_,_,eq | ⟨id,events,released⟩⟩
    · exact eq ▸ clean
    · rw [eq]; exact ⟨clean.files,clean.vms⟩
    · let mid := k.modifyFileTable task.fileTable (·.insert j ⟨d.entry.openFileId,false⟩)
      exact (ForkHistory.Pid1FdsEq.releaseOpenFileChecked (k := mid)
        ⟨clean.files,clean.vms⟩ sockets released).2.1
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ lastClean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  refine ⟨v,out,?_⟩
  rw [result]
  rcases rawResult with err | ⟨val,placed⟩
  · exact .inl err
  · apply Or.inr
    refine ⟨val.trans ?_,placed⟩
    have fd : args.newDescriptor = BitVec.ofNat 32 j := by rw [← dst]; simp
    rw [fd]
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases casesJ with rfl | rfl | rfl <;> decide

end ProvableZdr.Gate.Proof.Extra.ChildTrack
