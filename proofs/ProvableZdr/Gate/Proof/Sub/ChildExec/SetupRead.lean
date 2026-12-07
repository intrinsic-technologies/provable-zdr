import ProvableZdr.Gate.Proof.Sub.ChildExec.PipeSetup
import ProvableZdr.Gate.Contracts.Launch.WaitCallRegisters

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Sub.Pid1OpenSites.Launch Sub.ExecIsolation.SetupFrames

/-- While the forked child still has a task, PID 1's saved syscall lies in a fork-to-wait
span. The only scalar read wrapper lies outside every such span. -/
theorem noParentReadWhileLive {h s w tid task} {e : Edge} {c : Call}
    (inv : Invariant installed h s w) (other : tid ≠ pid1) (found : s.external.task? tid = some task)
    (before : e.before = s) (seen : e.call = some c) (who : c.tid = pid1) : c.nr ≠ 0 := by
  intro nr
  subst s
  obtain ⟨parent, entry, row, phase, number, _⟩ := pid1_call_entry seen who
  have src := inv.sourceFacts
  have measured : Coverage.MeasuredEntry entry := by
    rcases phase with pending | ⟨wait, blocked⟩
    · exact src.machine.pid1Ctx.pending row pending
    · exact src.machine.pid1Ctx.blocked row blocked
  obtain ⟨pc, ret, regs, _⟩ := measured
  have census : ∀ r ∈ Coverage.syscallRows, r.2 = 0 → r.1 = 0x4000ce := by decide
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4000ce := by
    change (entry.returnPoint.rip - 2).toNat = _
    rw [ret]; change (pc + 2 - 2).toNat = _; rw [BitVec.add_sub_cancel]
    exact census _ regs.row (number.symm.trans nr)
  have tracked := (inv.endpoint.refined.lifetime.domain.task tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left other
  have away := Sub.ChildReadEnds.forkWait_noEarly (Sub.ChildReadEnds.ForkSlot.region inv src tracked.symm found _
    (.inr ⟨parent, entry, row, phase.elim Or.inl (fun b => Or.inr (.inl b)), rfl⟩))
  rw [ip] at away
  exact away (by decide)

open Sub.HandlerWalks Extra.ChildTrack in
/-- The post-fork parent reply/retry census for setup pipes. The measured live-child
region excludes a read directly at both pending and blocked calls. -/
theorem pid1SetupCalls : Pid1SetupCalls := by
  intro pre fork past e tid p j w birth walk inv live actor kind step
  obtain ⟨s,d,u,es⟩ := e
  have machine : ∀ {h s w}, Invariant installed h s w → MachineInv s := fun src => src.sourceFacts.machine
  have hidden := @childStepHiddenParentFrame
  obtain ⟨c, call, who⟩ := pid1_call (machine inv) actor kind step
  obtain ⟨site, post⟩ := pid1SetupSite birth walk inv live actor kind step
  obtain ⟨_,_,saved,_,_⟩ := saved_of_call site call who
  have found : ∃ t, s.external.task? tid = some t := by
    obtain ⟨r, resumed⟩ := live
    cases hit : s.external.task? tid with
    | none => simp [Extra.taskResume?, hit] at resumed
    | some t => exact ⟨t, rfl⟩
  obtain ⟨task, found⟩ := found
  have other : tid ≠ pid1 := by rintro rfl; exact (by decide : ¬1 < pid1.val) birth.2.1
  have noRead := noParentReadWhileLive inv other found rfl call who
  let input := p.input
  let output := p.output
  change SetupPipeEffect ⟨s,d,u,es⟩ input output
  have num := Sub.ChildAssembly.postForkNumbers_wired inv saved post
  have retry := retry_numbers @machine hidden inv (machine inv) call who num
  rcases Contracts.Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    simp only [List.mem_cons,List.not_mem_nil,or_false] at num
    rcases num with nr | nr | nr | nr | nr | nr
    · exact (noRead nr).elim
    · exact .inr (.inl ⟨c,call,nr⟩)
    · left; simp [Quiet.edgeFootprint,call,nr,Quiet.footprint,Quiet.Footprint.kept]
    · left; simp [Quiet.edgeFootprint,call,nr,Quiet.footprint,Quiet.Footprint.kept]
    · obtain ⟨pipes,opened⟩ := Prod.mk.inj (kill_reply_pipeTables inv step call who nr)
      apply Or.inr ∘ Or.inr
      change Llama2c.pipeBytes u input = _ ∧ Llama2c.pipeBytes u output = _ ∧
        (s.external.pipeHasWriter input = false → u.external.pipeHasWriter input = false)
      change u.external.pipes = s.external.pipes at pipes
      change u.external.openFiles = s.external.openFiles at opened
      exact ⟨Sub.ExecIsolation.pipeBytes_same (by rw [pipes]), Sub.ExecIsolation.pipeBytes_same (by rw [pipes]),
        by simp only [KernelData.pipeHasWriter, opened, imp_self]⟩
    · left; simp [Quiet.edgeFootprint,call,nr,Quiet.footprint,Quiet.Footprint.kept]
  · change d = .resume c.tid a at dec
    rw [who] at dec
    subst d
    have allowed := retry pid1 a rfl
    obtain ⟨_,t,en,wait,found,phase,number,_,_⟩ := Contracts.Attempt.call_resume rfl call
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    left
    rcases allowed with nr | nr | nr
    · exact (noRead nr).elim
    · obtain ⟨_,_,_,rfl⟩ := wait4_retry_reason @machine hidden inv found phase (number.symm.trans nr)
      simp [Quiet.edgeFootprint,found,Task.heldWait,phase,Quiet.Footprint.kept]
    · obtain ⟨_,rfl⟩ := sleep_retry_reason @machine hidden inv found phase (number.symm.trans nr)
      simp [Quiet.edgeFootprint,found,Task.heldWait,phase,Quiet.Footprint.kept]

end ProvableZdr.Gate.Proof.Sub.ChildExec
