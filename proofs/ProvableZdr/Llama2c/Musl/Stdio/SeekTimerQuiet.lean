import ProvableZdr.Llama2c.Musl.Stdio.SeekTimerCall

namespace ProvableZdr.Llama2c.Musl.Stdio.Seek.Timer
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM

private theorem lookupCurrent {s : KernelState} {tid : Tid} (cur : s.external.current = some tid)
    (fd : DescriptorNumber) :
    descriptorFile? s tid fd = (do
      let tbl ← s.external.currentFileTable?
      let entry ← tbl.descriptors.get? fd
      s.external.openFiles.openFiles.get? entry.openFileId) := by
  simp only [descriptorFile?,KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some]
  cases s.external.task? tid <;> rfl

private theorem phaseQuiet {s : KernelState} {k tid} (phase : PhaseChanged s.external k tid)
    (cur : s.external.current = some tid) (quiet : ReachableTimersQuiet s tid) :
    ReachableTimersQuiet {s with external := k} tid := by
  intro fd f state deadline found timer
  apply quiet fd f state deadline _ timer
  rw [lookupCurrent cur, ←Close.phase_table phase cur]
  have files : k.openFiles = s.external.openFiles := by
    have eq := congrArg KernelData.openFiles phase.eq_tasks
    exact eq
  rw [←files]
  exact (lookupCurrent (s:={s with external := k}) (phase.current.trans cur) fd) ▸ found

private theorem resultingQuiet {s : KernelState} {tid} (d : Description s.external)
    (whence : BitVec 64) (quiet : ReachableTimersQuiet s tid) :
    ReachableTimersQuiet {s with external := resulting d whence} tid := by
  unfold resulting
  split
  · exact quiet
  · intro fd f state deadline found timer
    apply quiet fd f state deadline _ timer
    unfold descriptorFile? at found ⊢
    let entries := (s.external.task? tid).bind fun t =>
      (s.external.fileTable? t.fileTable).bind fun tab => tab.descriptors.get? fd
    have hit : (entries.bind fun e => (s.external.openFiles.insert d.file.entry.openFileId
        {d.file.openFile with offset := d.size}).openFiles.get? e.openFileId) = some f := by
      simpa [entries,bind,Option.bind_assoc,KernelData.setOpenFileOffset,KernelData.task?,KernelData.fileTable?] using found
    suffices old : (entries.bind fun e => s.external.openFiles.openFiles.get? e.openFileId) = some f by
      simpa [entries,bind,Option.bind_assoc] using old
    cases sel : entries with
    | none => simp [sel] at hit
    | some e =>
      simp only [sel,Option.bind_some] at hit ⊢
      by_cases same : d.file.entry.openFileId = e.openFileId
      · rw [←same] at hit
        simp [OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?] at hit
        subst f
        rw [d.file.targetIsFile] at timer
        contradiction
      · simpa [OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,same] using hit

theorem Post.reachable {a o rs} (post : Post a o rs) {s : KernelState} {tid}
    (mem : s.external = a.caller.mem) (current : s.external.current = some tid)
    (quiet : ReachableTimersQuiet s tid) : ReachableTimersQuiet {s with external := o.store} tid := by
  obtain ⟨_,_,_,before,id,args,start,elapsed,entry,cur,_,_,_,_,_,_,_,resumed,leave,tail⟩ := post
  have first : TimersExpired s.external start := mem ▸ elapsed
  have active := first.memory.2.2.1.trans current
  obtain rfl := Option.some.inj (cur.symm.trans active)
  have pending := phaseQuiet (s := {s with external := start}) entry cur (expiredReachableTimers first quiet)
  let d := (afterExpiry a.desc elapsed).afterPhase entry cur
  have sought := resultingQuiet d args.arg3 pending
  have who := (resultingMemory d args.arg3).1.trans (entry.current.trans cur)
  have resumedQuiet := phaseQuiet (s := {s with external := resulting d args.arg3}) leave who sought
  exact expiredReachableTimers (s := {s with external := resumed}) tail resumedQuiet

end ProvableZdr.Llama2c.Musl.Stdio.Seek.Timer
