import ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerBlock
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ResourceDelivery

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack ChildExecPath

/-- A nonfatal return lands at RET in the write wrapper, with its physical
return address still pointing into the reporter. The accepted signal scan
can also stage the child's exit during this completion. -/
theorem child_marker_return {h s w u tid answers es r val} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .returns val) (done_ : Engine.completeSyscall P s tid r = .next u es)
    (step : Engine.step P s (.reply answers) = .next u es) : ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  apply child_marker_reply_of_packet inv src other gate call nr step
  intro p j held pkt _
  cases present : u.external.task? tid with
  | none => exact ⟨.retired,present,retired_of_absent present⟩
  | some task =>
    cases exiting : task.exitWork with
    | some work =>
      have phase : task.phase = .exiting work := by
        cases ph : task.phase <;> simp [Task.exitWork,ph] at exiting
        all_goals first | contradiction | (subst_vars; rfl)
      refine ⟨.killed,trivial,⟨⟨⟨task,work,present,phase⟩,?_⟩,?_⟩⟩
      · intro _ t e w hit blocked
        cases Option.some.inj (present.symm.trans hit)
        cases phase.symm.trans blocked
      · simp [taskResume?,present,phase]
    | none =>
      have mi := src.machine
      have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
      have listed : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := by rw [nr]; decide
      obtain ⟨handled,quiet⟩ := Handlers.closed ready mi.sockets (KernelFrame.callerTargets mi call)
        (KernelFrame.ioctlSite mi call) listed ran
      have readyAfter := handled.ready ready
      obtain ⟨caller, delivery⟩ := returning_delivery out done_
      let v := Engine.resumeSyscall {s with external := r.kernel} caller (Engine.returnFromSyscall caller.entry val)
      let t := {caller.task with phase := Task.Phase.user}
      have row : v.external.task? tid = some t := by simp [v,t,Engine.resumeSyscall,task?_setTask]
      obtain ⟨_,orig,issued⟩ := pendingSyscall_lookup call
      obtain ⟨_,found,calling⟩ := pendingSyscall_lookup caller
      obtain ⟨prior,source,_,_,calls,_,free⟩ := handled.replied.tasks tid caller.task found
      cases Option.some.inj (orig.symm.trans source)
      have entry : caller.entry = call.entry := Task.Phase.syscall.inj ((calls _ calling).1.symm.trans issued)
      have safe : Files.DeliveryReady v.external := (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk
        ProvableZdr.Gate.Proof.Coverage.resumed_ready) (s := s) readyAfter caller _
      have inactive (q : Task) (hit : v.external.task? tid = some q) : q.rseq = none := by
        cases Option.some.inj (row.symm.trans hit)
        exact free (mi.childCalls.rseq _ _ orig)
      have phases := (PhaseFrame.delivery safe inactive delivery).1
      obtain ⟨before,hv,phase⟩ := phases tid task present exiting
      cases Option.some.inj (row.symm.trans hv)
      have user : task.phase = .user := phase
      have overlay := (delivery_cpu safe delivery).resolve_right (by rintro ⟨_,_,bad,_⟩; cases bad)
      have cpu : Machine.ThreadContext.capture u = call.entry.complete val := by
        rw [←entry]
        exact (congrArg Machine.ThreadContext.capture overlay).trans (VM.capture_install (caller.entry.complete val) s)
      have pipe := marker_call_resources mi other gate call pkt (nr ▸ ran) (by rw [out]; nofun)
      have resumed : MarkerResources r.kernel v.external :=
        MarkerResources.setTask found t rfl
      have rows := (pipe.trans resumed).trans (MarkerResources.delivery safe inactive delivery)
      have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
      obtain ⟨_,table,channels⟩ := rows.setup (held.2.1 _ saved).1 (SetupChannels.of_row held.2.1 saved)
      have storage := KernelFrame.handler_storage_all mi call pending ran done_
      obtain ⟨spaces,back⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
        ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.marker_write_storage) mi other call gate pkt (nr ▸ ran)
      obtain ⟨mid,hm,kept⟩ := (KernelFrame.completion readyAfter quiet.1 done_).child.tasks tid task present
      obtain ⟨first,atFirst,was,_⟩ := handled.replied.tasks tid mid hm
      cases Option.some.inj (orig.symm.trans atFirst)
      have bytes (addr) : taskByte u tid addr = taskByte s tid addr := by
        simp only [taskByte,present,orig,Option.bind_eq_bind,Option.bind_some,kept.1,was,
          KernelData.space?,storage.spaces,spaces,storage.backing,back]
      have restored {q : Resume} (hit : taskResume? u tid = some q) : q = contextView (call.entry.complete val) := by
        simp only [taskResume?,present,Option.bind_eq_bind,Option.bind_some,user,cpu] at hit
        split at hit <;> cases hit
        rfl
      have region (q : Resume) (hit : taskResume? u tid = some q) : InRegion u tid failPcs failWrappers q := by
        cases restored hit
        refine .inr ⟨ChildService.write.wrapper,ChildService.write.member,0x405dd2,by decide,?_,.inl ⟨rfl,?_⟩⟩
        · have sp := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
            ProvableZdr.Gate.Proof.Extra.ChildTrack.completed_register) call.entry val .rsp (by decide)
          simpa only [contextView,sp,taskBytes,bytes] using pkt.caller
        · change call.entry.returnPoint.rip.toNat ∈ ChildService.write.wrapper.pcs
          rw [pkt.rip]; decide
      have load : ReporterLoad u tid p := by
        intro q hit _ ip
        cases restored hit
        change call.entry.returnPoint.rip.toNat = 0x405db1 at ip
        rw [pkt.rip] at ip
        cases ip
      refine ⟨.reporter j,rfl,⟨⟨⟨region,load⟩,?_⟩,⟨?_,load⟩⟩⟩
      · intro _ t e w h ph
        cases Option.some.inj (present.symm.trans h)
        cases user.symm.trans ph
      · intro q hit
        exact ⟨table,.inr (.inr (.inr (region q hit))),channels.cwd,channels.input,channels.output,channels.status,channels.flag⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
