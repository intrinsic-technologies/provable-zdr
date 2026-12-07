import ProvableZdr.Gate.Contracts.Wire.WriteResumeFault
import ProvableZdr.Gate.Contracts.Wire.ReadyResumeWait

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUser.Syscalls.Socket.Message

/-- When the ordinary send reaches its credit check, the accepted resume
either parks at the measured RET or saves the advanced iterator. The result
also accounts for a zero-credit resume and unused environmental answers. -/
theorem resumed_credit_outcome {h s w answers u es c pre issued old ch f next b j task entry iter sock peer q rest bytes}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : PendingSend installed h ⟨s,.resume pid1 answers,u,es⟩ c w pre issued old ch f next b j)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (nr : c.nr = 1)
    (archived : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (retained : WriteWaitDescriptorRetained)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.send iter))))
    (conn : Connected ⟨resumeKernel s.external task entry,answers,[],some [],Engine.cpuInfo P⟩ iter ch.socket sock peer q)
    (short : q.sendSpace < iter.remaining)
    (slice : octets bytes = f.encode.extract iter.completed (iter.completed+q.sendSpace)) :
    let n := q.sendSpace
    let advanced := if n = 0 then iter else advance iter n
    let running := resumeKernel s.external task entry
    let sent := if n = 0 then running else sentKernel running ch.socket peer q n
    let events := if n = 0 then [] else [.socketOutput ch.socket (.stream bytes)]
    (Socket.Vsock.send iter).run ⟨running,answers,[],some [],Engine.cpuInfo P⟩ =
      (waitForCredit advanced).run ⟨sent,rest,events,some [],Engine.cpuInfo P⟩ →
      WriteOutcome h pre issued ⟨s,.resume pid1 answers,u,es⟩ c ch f := by
  intro n advanced running sent events handler
  obtain ⟨t,en,it,lookup,phase,_,offset,length,_⟩ := p.iterator
  cases Option.some.inj (lookup.symm.trans found)
  cases phase.symm.trans blocked
  have number : (Engine.syscallNumber entry.context).toNat = 1 := by
    simp [Edge.call,found,blocked] at call
    exact (congrArg Call.nr call).trans nr
  obtain ⟨_,procs⟩ := mi.procs
  have off := (Contracts.Reply.blocked_write_position mi.pid1Ctx procs.tasks found blocked number).1
  have quiet := inv.endpoint.pid1Quiet.not_pending found
  let issuing := {task with phase := Task.Phase.syscall entry}
  have selected : sent.currentTask? = some issuing := by
    have first : running.currentTask? = some issuing := by
      simp [running,issuing,resumeKernel,KernelData.currentTask?,task?_setTask]
    dsimp only [sent]; split <;> exact first
  have current : sent.current = some pid1 := by dsimp only [sent]; split <;> rfl
  have before := p.bounds
  by_cases blocking : advanced.flags &&& MSG_DONTWAIT = 0
  · let finalTask := {task with phase := Task.Phase.blocked entry (.socket (.vsock (.send advanced)))}
    let final := sent.setTask pid1 finalTask
    let base := if n = 0 then s.external else sentKernel s.external ch.socket peer q n
    have endFound : final.task? pid1 = some finalTask := by simp [final,task?_setTask]
    have sameFile : advanced.file = iter.file := by dsimp only [advanced]; split <;> rfl
    have wait := block_on_credit (ctx := ⟨sent,rest,events,some [],Engine.cpuInfo P⟩) advanced current selected rfl quiet blocking
    have transfer := (quiet_resume_send s.external task entry iter answers (Engine.cpuInfo P) quiet).trans (handler.trans wait)
    obtain ⟨r,ran,_⟩ := Attempt.resume_step_run step
    have normal := write_resume_ordinary found blocked off quiet ran
    have result := resumed_send_block_result found blocked off quiet (bne_iff_ne.mpr normal)
      transfer current endFound rfl sameFile
    cases rest with
    | cons _ _ => rw [result] at ran; contradiction
    | nil =>
      have restore : ({final with current := s.external.current} : KernelData) = base.setTask pid1 finalTask := by
        dsimp only [final,sent,base]; split
        · exact setTask_setTask_of_present (k := s.external) found _ _
        · exact setTask_setTask_of_present (k := sentKernel s.external ch.socket peer q n) found _ _
      have run : Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo P) =
          .ok ⟨.returns 0,base.setTask pid1 finalTask,events⟩ := by
        rw [← restore]; exact result
      obtain ⟨state,out⟩ := accepted_resume_state run step
      obtain ⟨cut,kernel⟩ := frame_resumed_credit_block p call nr found blocked conn off short (congrArg (·.external) state)
      by_cases zero : n = 0
      · rw [show q.sendSpace = 0 from zero,Nat.add_zero] at cut
        exact .wait (by simpa only [events,zero,ite_true] using out) cut archived kernel
      · apply WriteOutcome.blocked (by simpa only [events,ite_eq_right zero] using out) cut (by omega) (by omega)
          (offset ▸ slice) archived kernel
  · have retry : (waitForCredit advanced).run ⟨sent,rest,events,some [],Engine.cpuInfo P⟩ =
        .ok (.returns (if advanced.completed == 0 then Errno.EAGAIN.result else BitVec.ofNat 64 advanced.completed),
          ⟨sent,rest,events,some [],Engine.cpuInfo P⟩) := by
      simp only [waitForCredit,bne_iff_ne.mpr blocking,ite_true]
      rfl
    have frame : sent = {running with sockets := sent.sockets} := by dsimp only [sent]; split <;> rfl
    have returned := handler.trans retry
    rw [frame] at returned
    obtain ⟨_,ret⟩ := resumed_write_return_history inv mi p step archived found blocked number retained returned
    by_cases zero : n = 0
    · simp only [advanced,events,zero,ite_true] at ret
      exact .error ret (stopped_write_short p.prepared.authorized.public (offset ▸ before) _)
    · have pos : 0 < iter.completed+n := by omega
      have count : advanced.completed = iter.completed+n := by simp only [advanced,ite_eq_right zero]; rfl
      simp only [events,ite_eq_right zero,count,beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos),Bool.false_eq_true,ite_false] at ret
      have body := public_frame_bound p.prepared.authorized.public
      have size := wire_size f
      have natCount : (BitVec.ofNat 64 (iter.completed+n)).toNat = iter.completed+n := Nat.mod_eq_of_lt (by omega)
      apply WriteOutcome.returned ret (by rw [BitVec.toInt_eq_toNat_of_lt (by rw [natCount]; omega),natCount,offset]; rfl)
        (by omega) (by omega) (offset ▸ slice)

end ProvableZdr.Gate.Contracts.Wire
