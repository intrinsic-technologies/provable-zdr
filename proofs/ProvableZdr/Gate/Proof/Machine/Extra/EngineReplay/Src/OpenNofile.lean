import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadOpenSite
import ProvableZdr.Gate.Proof.Machine.Quiet.RestLifetime
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitWalkStep
import ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
import LinuxUserProofs.VM.Launch

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls.Files Sub.KfFields.ExecLimits Sub.ChildExec.ImageParts Extra.ChildTrack

private def LiveNofile (tid : Tid) (s : KernelState) : Prop :=
  ∀ p, s.external.process? tid.toProcessId = some p → Open.nofileLimit p = .known Llama2c.nofileLimit

private theorem nofileStep {h s w d u es tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (other : tid ≠ pid1) (step : Engine.step P s d = .next u es)
    (noFork : ∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False)
    (image : Outside s tid) (old : LiveNofile tid s) : LiveNofile tid u := by
  have allowed (call : KernelData.PendingSyscall s.external tid) :
      (Engine.syscallNumber call.entry.context).toNat ∈ Llama2c.allowedNumbers := by
    obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
    have exe := (image call.task row).resolve_right (fun ⟨_,exiting⟩ => by rw [phase] at exiting; cases exiting)
    exact (mi.childCalls.engine.pending _ other call exe).1.allowed
  have effect : Sub.KfFields.ExecLimits.Effect tid.toProcessId none s.external u.external := by
    by_cases replying : ∃ ans, d = .reply ans
    · obtain ⟨ans,rfl⟩ := replying
      let edge := Edge.mk s (.reply ans) u es
      have excluded : isSetter tid edge = false ∧ executed edge tid = false := by
        dsimp only [edge]
        constructor
        · apply Bool.eq_false_iff.mpr
          intro yes
          unfold isSetter at yes
          cases called : (Edge.mk s (.reply ans) u es).call with
          | none => simp [called] at yes
          | some c =>
            simp only [called,Option.any_some,Bool.and_eq_true,beq_iff_eq] at yes
            obtain ⟨ref,pending,num,_⟩ := Contracts.Attempt.call_reply rfl called
            obtain ⟨rfl,number⟩ := yes
            have bad := allowed ref
            rw [← num,number] at bad
            exact (by decide : 302 ∉ Llama2c.allowedNumbers) bad
        · by_cases cur : s.external.current = some tid
          · cases row : s.external.task? tid with
            | none => simp [executed,cur,row]
            | some t =>
              have phase := KernelFrame.noExecPhase mi row
              cases pending : s.external.pendingSyscall? tid with
              | none => simp [executed,cur,row,phase,pending]
              | some call =>
                have notExec : Engine.syscallNumber call.entry.context ≠ 59#64 := by
                  intro nr
                  have bad := allowed call
                  rw [nr] at bad
                  exact (by decide : (59 : BitVec 64).toNat ∉ Llama2c.allowedNumbers) bad
                simp [executed,cur,row,phase,pending,notExec]
          · simp [executed,cur]
      have rel := walk_effect inv mi step noFork excluded.2 (fun yes => by rw [excluded.1] at yes; cases yes)
      have noneSet : setting tid edge = none := by simp [setting,excluded.1,guard,failure,Alternative.failure]
      rwa [noneSet] at rel
    · exact Effect.of_back (other_step mi _ step (fun a same => replying ⟨a,same⟩))
  intro p found
  obtain ⟨prev,atP,same⟩ := effect p found
  change p.limits = prev.limits at same
  simpa only [Open.nofileLimit,same] using old prev atP

private theorem deployedNofile {loaded tid lim root sys user nrOpen body ports}
    (launch : Llama2c.LaunchFor engineElf loaded tid (Llama2c.deployment lim root sys user nrOpen)
      lim body sys user ports) {pid p} (row : loaded.external.process? pid = some p) :
    Open.nofileLimit p = .known Llama2c.nofileLimit := by
  let l := Llama2c.deployment lim root sys user nrOpen
  obtain ⟨exe,choice,_,_,build⟩ := launch.loaded
  -- lean-x86: `load_eq_build` names the interpreter the loader opened.
  obtain ⟨interpreter, built⟩ := VM.load_eq_build exe _ _ choice tid build
  rw [built] at row
  change ((∅ : Std.TreeMap ProcessId Process).insert tid.toProcessId _)[pid]? = some p at row
  rw [Std.TreeMap.getElem?_insert] at row
  split at row
  · cases row
    change ((l.keptLimits.limit RLIMIT_NOFILE).map (·.soft.toNat)) = _
    rw [kept_of_nonsecure l (by rfl)]
    change (((Llama2c.limits lim).limit RLIMIT_NOFILE).map (·.soft.toNat)) = _
    have atLimit : (Llama2c.limits lim).get? RLIMIT_NOFILE = some (fixedLimit Llama2c.nofileLimit) := by
      rw [Std.TreeMap.get?_eq_getElem?]
      simp only [Llama2c.limits,Std.TreeMap.getElem?_insert]
      rfl
    simp only [ResourceLimits.limit,atLimit]
    rfl
  · contradiction

private theorem archivedAfterMachine {h s w e} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (mem : e ∈ h) : MachineInv e.after := by
  obtain ⟨pre,tail,cut⟩ := List.mem_iff_append.mp mem
  have walk := (CallSetup.last_segment (e := e) (cut ▸ inv.reached)).2
  cases tail with
  | nil => cases walk; exact src.machine
  | cons next tail =>
    have before : e.after = next.before := by cases walk; rfl
    rw [before]
    exact (src.earlier (pre := pre ++ [e]) (tail := tail) (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using cut)).machine

private theorem projectedNofile {run j b req weights loaded}
    (launch : runqLaunch gateElf b req weights run loaded) (start : run.jointStart = some j)
    (mi : MachineInv j) : LiveNofile run.tid j := by
  have seed := launch.2.2
  rw [start] at seed
  obtain ⟨projected,project,view,_⟩ := seed
  obtain ⟨_,t,u,_,_,zp,sp,task,_,_,zrow,srow,limits,_⟩ := view
  have deployed := deployedNofile launch.2.1 srow
  unfold projectStart at project
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at project
  obtain ⟨_,_,jt,jtask,jp,jproc,space,_,files,_,fs,_,reader,_,rfl⟩ := project
  obtain ⟨_,procs⟩ := mi.procs
  have id := procs.leaders _ _ jtask
  change ((∅ : Std.TreeMap Tid Task).insert run.tid _)[run.tid]? = some t at task
  rw [Std.TreeMap.getElem?_insert_self] at task
  cases task
  change ((∅ : Std.TreeMap ProcessId Process).insert jt.process _)[jt.process]? = some zp at zrow
  rw [Std.TreeMap.getElem?_insert_self] at zrow
  cases zrow
  change jp.limits = sp.limits at limits
  intro proc found
  rw [← id,jproc] at found
  cases found
  simpa only [Open.nofileLimit,limits] using deployed

theorem recordedOpenNofile {run loaded j s t} (record : RecordedReplySource run loaded j s)
    (found : j.external.task? run.tid = some t) : ∀ p, j.external.process? run.tid.toProcessId = some p →
      Open.nofileLimit p = .known Llama2c.nofileLimit := by
  obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,rec,cur,launch,_⟩ := record
  obtain ⟨x,member,exec,atStart⟩ := recordedExecMember rec.projection rec.started
  have machine := archivedAfterMachine inv src (List.mem_of_mem_take (List.mem_of_mem_drop member))
  have seed := projectedNofile launch rec.started (atStart ▸ machine)
  apply livePropertyAt (LiveNofile run.tid) inv src rec.attempt cur.1 rec.channels.1 member exec (atStart ▸ seed) found
  intro h s w d u es atS facts other step noFork outside _ _ old
  exact nofileStep atS facts.machine other step noFork outside old


/-- The engine's joint process and kernel resource tables remain valid at each H0 origin. -/
theorem siteJointProcs {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e) :
    ∃ child, Procs.Facts j.external child := by
  have selected := site.joint.current
  cases site.origin with
  | source rec =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_⟩ := rec
    exact src.machine.procs
  | afterNetwork rec step =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_⟩ := rec
    obtain ⟨child,facts⟩ := src.machine.procs
    exact ⟨child,Procs.network_step step facts⟩
  | afterRun rec step _ =>
    obtain ⟨_,_,_,_,_,_,_,_,_,inv,src,rec,_⟩ := rec
    obtain ⟨child,facts⟩ := src.machine.procs
    have cur := currentBeforeRun (KernelFrame.run_edits src.machine step) selected
    have lo := ((inv.endpoint.refined.attempts.processes _ _ rec.attempt).child _ rec.channels.1).1
    have other : run.tid ≠ pid1 := fun h => by rw [h] at lo; exact Nat.lt_irrefl 1 lo
    exact ⟨child,QuietRest.run_facts src.machine facts step (by simp [CallSetup.parentInstruction,cur,other])⟩

theorem siteOpenNofile {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e)
    {p} (found : j.external.process? jt.process = some p) : Open.nofileLimit p = .known Llama2c.nofileLimit := by
  obtain ⟨_,facts⟩ := siteJointProcs site
  have id := facts.leaders _ _ site.joint.found
  rw [id] at found
  have row := site.joint.found
  cases site.origin with
  | source rec => exact recordedOpenNofile rec row p found
  | @afterNetwork before _ _ _ _ _ rec step =>
    have mi : MachineInv before := by obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_⟩ := rec; exact src.machine
    have old := recordedOpenNofile rec (by simpa only [KernelData.task?,(network_child_tables step).1] using row)
    have back := other_step mi run.tid.toProcessId step (fun _ impossible => by cases impossible)
    obtain ⟨prev,atP,same⟩ := Option.map_eq_some_iff.mp (back p.limits (by simp [found]))
    simpa only [Open.nofileLimit,← same] using old prev atP
  | @afterRun before _ _ _ _ _ rec step _ =>
    have mi : MachineInv before := by obtain ⟨_,_,_,_,_,_,_,_,_,_,src,_⟩ := rec; exact src.machine
    obtain ⟨_,old,_⟩ := taskFrame_run mi step _ row
    have back := Back.run (pid := run.tid.toProcessId) (KernelFrame.run_edits mi step)
    obtain ⟨prev,atP,same⟩ := Option.map_eq_some_iff.mp (back p.limits (by simp [found]))
    simpa only [Open.nofileLimit,← same] using recordedOpenNofile rec old prev atP

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
