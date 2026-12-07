import ProvableZdr.Llama2c.Main.Cleanup.CloseRegular
import ProvableZdr.Llama2c.Free.Timers

namespace ProvableZdr.Llama2c.Main.Cleanup.Close
open X86 LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl

private theorem eraseTimer {tab : OpenFileTable} {closed id opened timer}
    (found : (tab.erase closed).openFiles.get? id=some opened) (target : opened.target=.timerfd timer) :
    tab.openFiles.get? id=some opened := by
  unfold OpenFileTable.erase OpenFileTable.mapEpolls at found
  simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map,Std.TreeMap.getElem?_erase] at found
  split at found
  · contradiction
  · obtain ⟨f,get,eqn⟩ := Option.map_eq_some_iff.mp found
    split at eqn
    · cases eqn; cases target
    · exact eqn ▸ get
    · exact eqn ▸ get

private theorem rawTimer {k dst args inode id opened timer}
    (effect : CloseOutcome k args 0 dst) (nk : NoKvm k)
    (regular : Musl.Stdio.DescriptorIs k (args.arg1.setWidth 32).toNat (.file inode))
    (found : dst.openFiles.openFiles.get? id=some opened) (target : opened.target=.timerfd timer) :
    k.openFiles.openFiles.get? id=some opened := by
  obtain ⟨table,entry,f,selected,slot,file,kind⟩ := regular
  cases effect with
  | @closed task actual e taskAt tableAt atFd _ _ =>
    obtain rfl := Option.some.inj (tableAt.symm.trans selected)
    obtain rfl := Option.some.inj (atFd.symm.trans slot)
    let mid := k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
    have safe : NoKvm mid := ⟨nk.files,nk.vms⟩
    have seen : mid.openFiles.openFiles.get? e.openFileId=some f := file
    change (if mid.openFileHeld e.openFileId then mid else releasedFileResources mid e.openFileId).openFiles.openFiles.get? id=some opened at found
    split at found
    · exact found
    · simp only [releasedFileResources,releaseDriver_noKvm safe e.openFileId,seen,kind,OpenTarget.testPipe] at found
      exact eraseTimer (tab:=mid.openFiles) (closed:=e.openFileId) found target

private def currentFd (k : KernelData) (fd : Nat) : Option OpenFile := do
  let table ← k.currentFileTable?
  let slot ← table.descriptors.get? fd
  k.openFiles.openFiles.get? slot.openFileId

private theorem currentFd_eq {s : KernelState} {tid} (cur : s.external.current=some tid) (fd : Nat) :
    descriptorFile? s tid fd=currentFd s.external fd := by
  simp only [descriptorFile?,currentFd,KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some]
  cases s.external.task? tid <;> rfl

theorem rawQuiet {s : KernelState} {tid dst args inode} (cur : s.external.current=some tid)
    (effect : CloseOutcome s.external args 0 dst) (nk : NoKvm s.external)
    (regular : Musl.Stdio.DescriptorIs s.external (args.arg1.setWidth 32).toNat (.file inode))
    (quiet : ReachableTimersQuiet s tid) : ReachableTimersQuiet {s with external:=dst} tid := by
  intro fd opened timer dl lookup tgt arm
  apply quiet fd opened timer dl _ tgt arm
  rw [currentFd_eq cur]
  rw [currentFd_eq ((effect.kept nk).1.trans cur)] at lookup
  unfold currentFd at lookup ⊢
  change (do let tab ← dst.currentFileTable?; let e ← tab.descriptors.get? fd; dst.openFiles.openFiles.get? e.openFileId)=some opened at lookup
  rw [Musl.Stdio.Close.erased (Musl.Stdio.Close.readyOfFile regular nk) effect] at lookup
  cases selected : s.external.currentFileTable? with
  | none => simp [selected] at lookup
  | some table =>
    rw [selected] at lookup
    change ((table.descriptors.erase (args.arg1.setWidth 32).toNat).get? fd).bind
      (fun e => dst.openFiles.openFiles.get? e.openFileId)=some opened at lookup
    change (table.descriptors.get? fd).bind (fun e => s.external.openFiles.openFiles.get? e.openFileId)=some opened
    simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase] at lookup
    split at lookup
    · contradiction
    · cases atFd : table.descriptors[fd]? with
      | none => simp [atFd] at lookup
      | some slot =>
        simp only [atFd,Option.bind_some] at lookup
        simp only [Std.TreeMap.get?_eq_getElem?,atFd,Option.bind_some]
        exact rawTimer effect nk regular lookup tgt

private theorem phaseQuiet {s : KernelState} {k tid} (ph : PhaseChanged s.external k tid)
    (quiet : ReachableTimersQuiet s tid) : ReachableTimersQuiet {s with external:=k} tid := by
  obtain ⟨task,phase,found,_,_,rfl⟩ := ph
  intro fd f st dl seen
  apply quiet fd f st dl
  have same : descriptorFile? {s with external:=s.external.setTask tid {task with phase}} tid fd=descriptorFile? s tid fd := by
    simp only [descriptorFile?,task?_setTask,found] <;> rfl
  exact same ▸ seen

private theorem storedQuiet {s : KernelState} {k tid W} (stores : KeptBytes s.external k W)
    (quiet : ReachableTimersQuiet s tid) : ReachableTimersQuiet {s with external:=k} tid := by
  obtain ⟨_,rfl⟩ := stores.eq
  exact quiet

/-- Removing the regular checkpoint descriptor creates no reachable armed
    timer. The actual close path may expire unrelated timers between stores. -/
theorem RegularSteps.timers {s : KernelState} {v k tid inode} (steps : RegularSteps v s.external k inode)
    (cur : s.external.current=some tid) (quiet : ReachableTimersQuiet s tid) : ProvableZdr.Llama2c.Free.ReturnTimers k tid := by
  obtain ⟨t,cp,initial,site,dst,resume,middle,cpCur,pre,before,issue,nk,regular,out,back,after_,last,stored,times⟩ := steps
  have here : cp.current=s.external.current := by obtain ⟨_,rfl⟩ := pre.eq; rfl
  obtain rfl := Option.some.inj (cpCur.symm.trans (here.trans cur))
  have start := storedQuiet pre quiet
  have init := Musl.Stdio.expiredReachableTimers (s:={s with external:=cp}) before start
  have issued := phaseQuiet (s:={s with external:=initial}) issue init
  have raw := rawQuiet (s:={s with external:=site}) (issue.current.trans (before.memory.2.2.1.trans cpCur)) out nk regular issued
  have returned := phaseQuiet (s:={s with external:=dst}) back raw
  have mid := Musl.Stdio.expiredReachableTimers (s:={s with external:=resume}) after_ returned
  have saved_ := storedQuiet (s:={s with external:=middle}) stored mid
  exact .ofState (s:={s with external:=k}) (Musl.Stdio.expiredReachableTimers (s:={s with external:=last}) times saved_)

end ProvableZdr.Llama2c.Main.Cleanup.Close
