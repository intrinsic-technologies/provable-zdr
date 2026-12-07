import ProvableZdr.Gate.Proof.Sub.ChildSetup.ScheduleResources
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContexts
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterContext

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 Extra ChildTrack Sub.ChildExecPath

theorem blockedAt_schedule {s u : KernelState} {pick es tid p} (mi : MachineInv s)
    (old : childExecutable s tid ≠ some 4 → BlockedAt s tid p)
    (step : Engine.step P s (.schedule pick) = .next u es) (gate : childExecutable u tid ≠ some 4) :
    BlockedAt u tid p := by
  have kernel := KernelFrame.schedule mi step
  intro task e wait found blocked
  obtain ⟨prior,was,kept⟩ := kernel.tasks.tasks tid task found
  obtain ⟨before,hit,ph⟩ := kernel.rows.waits tid e wait ⟨task,found,blocked⟩
  cases Option.some.inj (was.symm.trans hit)
  have image := childExecutable_of_task (s := s) (u := u) kernel.tasks.exe found was kept.1
  simpa only [descriptorId,found,was,Option.bind_eq_bind,Option.bind_some,kept.2.1,
    KernelData.fileTable?,kernel.rows.tables] using old (fun eq => gate (image.trans eq)) prior e wait was ph

/-- A switch can save the reporter, return from its pending wrapper, or rewind
an interrupted wrapper. Only the first case can be at the descriptor-load PC. -/
private theorem reporterContext {s u : KernelState} {tid p j r} (old : Holds rules tid p (.reporter j) s)
    (bytes : ∀ a, taskByte u tid a = taskByte s tid a) (origin : ResumeOrigin s tid r) :
    (∃ q, taskResume? s tid = some q) ∧ InRegion u tid failPcs failWrappers r ∧
    (r.pending = false → r.pc = 0x405db1 →
      (r.ctx.get .rbx).toNat = 0x44e040 ∧ taskBytes u tid 0x451094 (leBytes 4 p.statusFd)) := by
  have wrapper {e : SyscallEntry} (source : taskResume? s tid = some (entryView e)) :
      ∃ w ∈ failWrappers, ∃ ret ∈ failPcs, taskBytes s tid (e.context.get .rsp).toNat (leBytes 8 ret) ∧
        e.returnPoint.rip.toNat = w.sys + 2 := by
    rcases old.1.1.1 _ source with ⟨bad,_⟩ | ⟨w,wm,ret,rm,slot,⟨bad,_⟩ | ⟨_,pc,_⟩⟩
    · cases bad
    · cases bad
    · exact ⟨w,wm,ret,rm,slot,pc⟩
  cases origin with
  | saved shown =>
    exact ⟨⟨_,shown⟩,by simpa only [InRegion,taskBytes,bytes] using old.1.1.1 _ shown,by
      simpa only [taskBytes,bytes] using old.2.2 _ shown⟩
  | completed e val shown =>
    obtain ⟨w,wm,ret,rm,slot,pc⟩ := wrapper shown
    refine ⟨⟨_,shown⟩,.inr ⟨w,wm,ret,rm,?_,.inl ⟨rfl,?_⟩⟩,?_⟩
    · simpa only [contextView,SyscallEntry.complete,Machine.ThreadContext.get,Machine.ThreadContext.set,
        Vector.getElem_set_ne _ _ (by decide : Syntax.Reg.rax.fin.val ≠ Syntax.Reg.rsp.fin.val),taskBytes,bytes] using slot
    · change e.returnPoint.rip.toNat ∈ w.pcs
      exact pc ▸ (by decide +kernel : ∀ v ∈ failWrappers, v.sys + 2 ∈ v.pcs) w wm
    · intro _ ip
      exact ((by decide +kernel : ∀ v ∈ failWrappers, v.sys + 2 ≠ 0x405db1) w wm (pc.symm.trans ip)).elim
  | restarted t e code found phase =>
    have shown : taskResume? s tid = some (entryView e) := by simp [taskResume?,entryView,found,phase]
    obtain ⟨w,wm,ret,rm,slot,pc⟩ := wrapper shown
    have small := (by decide +kernel : ∀ v ∈ failWrappers, v.sys + 2 < 2^64) w wm
    have ip : e.returnPoint.rip = BitVec.ofNat 64 (w.sys + 2) :=
      BitVec.toNat_inj.mp (pc.trans (Nat.mod_eq_of_lt small).symm)
    have rewind : (e.returnPoint.rip - (2 : BitVec 64)).toNat = w.sys := by
      rw [ip]
      exact (by decide +kernel : ∀ v ∈ failWrappers, (BitVec.ofNat 64 (v.sys + 2) - 2).toNat = v.sys) w wm
    refine ⟨⟨_,shown⟩,.inr ⟨w,wm,ret,rm,?_,.inl ⟨rfl,?_⟩⟩,?_⟩
    · simpa only [contextView,rewindContext,SyscallEntry.complete,Machine.ThreadContext.get,Machine.ThreadContext.set,
        Vector.getElem_set_ne _ _ (by decide : Syntax.Reg.rax.fin.val ≠ Syntax.Reg.rsp.fin.val),taskBytes,bytes] using slot
    · change (e.returnPoint.rip - (2 : BitVec 64)).toNat ∈ w.pcs
      exact rewind ▸ (by decide +kernel : ∀ v ∈ failWrappers, v.sys ∈ v.pcs) w wm
    · intro _ atLoad
      exact ((by decide +kernel : ∀ v ∈ failWrappers, v.sys ≠ 0x405db1) w wm (rewind.symm.trans atLoad)).elim

theorem reporter_schedule {s u : KernelState} {pick es tid p j} (mi : MachineInv s)
    (cpu : ChildProcessor s tid) (old : Holds rules tid p (.reporter j) s)
    (step : Engine.step P s (.schedule pick) = .next u es) : Holds rules tid p (.reporter j) u := by
  have kernel := KernelFrame.schedule mi step
  have atRow {r : Extra.Resume} (saved : taskResume? u tid = some r) :
      (∃ q, taskResume? s tid = some q) ∧ InRegion u tid failPcs failWrappers r ∧
      (r.pending = false → r.pc = 0x405db1 →
        (r.ctx.get .rbx).toNat = 0x44e040 ∧ taskBytes u tid 0x451094 (leBytes 4 p.statusFd)) := by
    obtain ⟨t,found⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk
      ProvableZdr.Gate.Proof.Extra.ChildTrack.resume_found) saved
    obtain ⟨prior,was,space,_⟩ := kernel.tasks.tasks tid t found
    have bytes (a : Nat) : taskByte u tid a = taskByte s tid a := by
      simp only [taskByte,found,was,Option.bind_eq_bind,Option.bind_some,space,
        KernelData.space?,kernel.stored.spaces,kernel.stored.backing]
    exact reporterContext old bytes ((SwitchContext.schedule cpu mi step was).context saved)
  have reg : ∀ q, taskResume? u tid = some q → InRegion u tid failPcs failWrappers q := fun _ h => (atRow h).2.1
  have load : ReporterLoad u tid p := fun _ h => (atRow h).2.2
  refine ⟨⟨⟨reg,load⟩,blockedAt_schedule mi old.1.2 step⟩,?_,load⟩
  intro q h
  obtain ⟨prev,shown⟩ := (atRow h).1
  obtain ⟨_,tab,channels⟩ := (MarkerResources.schedule mi step).setup (old.2.1 _ shown).1
    (SetupChannels.of_row old.2.1 shown)
  exact ⟨tab,.inr (.inr (.inr (reg q h))),channels.cwd,channels.input,channels.output,channels.status,channels.flag⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
