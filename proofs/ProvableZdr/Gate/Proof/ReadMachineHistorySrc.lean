import ProvableZdr.Gate.Contracts.Wire.ReadWaitChildFrame
import ProvableZdr.Gate.Contracts.Wire.ReadWaitFrame
import ProvableZdr.Gate.Proof.Machine.BlockedSend
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.HiddenPhaseSrc
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Walk
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The read-site classification at one source

`ReadMachineHistory` proves `ReadCallClassified` for every invariant state: the trace of a blocked
read (`read_wait_iterator_of_peer_frame`) takes `MachineInv` at every state
(`reached_machineInv`), and a child decision's hidden-parent phase comes from
`childStepHiddenParentFrame`, which reads `inv.sourceFacts`. Both stay inside
`Machine.HistoryInduction`.

Here the same facts are taken at one source `(h, s)` with `SourceFacts h s`. The trace walks the
prefixes of `h` only, with the source facts of each prefix from `src.past`
(`Sub.Pid1FdSources.src_at`), and a child decision keeps PID 1's phase by
`Sub.PhaseWindows.hidden_phase_src`. None of this reaches `Machine.HistoryInduction`.

* `read_wait_peer_frame_src`: `ReadWaitPeerFrame` at one source;
* `read_wait_checked_src`: the checked scalar wait of a blocked read at the read site;
* `readWaitOrigin_src`: `ReadWaitOrigin` at one source (`ReadWaitOriginAt`);
* `read_resume_classified_on`, `readCallClassified_src`: `ReadCallClassified` at one source. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire CallSetup

/-- A child decision keeps a suspended PID-1 read (`read_wait_child_call`), with the hidden
parent's phase from the source facts. -/
private theorem read_wait_child_src {h s w d u es task entry wait}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : (∃ a, d = .reply a ∧ s.external.current ≠ some pid1) ∨
      (∃ id a, d = .resume id a ∧ id ≠ pid1))
    (step : Engine.step P s d = .next u es)
    (found : u.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait) :
    ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait := by
  refine read_wait_child_call inv src.machine other step found blocked ?_
  intro _child hidden actor
  let e := Edge.mk s d u es
  have acting : ChildDecision e := by
    rcases actor with ⟨a,id,rfl,cur,away⟩ | ⟨id,a,rfl,away⟩
    · exact ⟨id,cur,away⟩
    · exact away
  exact Sub.PhaseWindows.hidden_phase_src (e := e) inv src step hidden acting

/-- `ReadWaitPeerFrame` at one source: a decision that does not handle PID 1's read keeps the
entry and wait of a suspended scalar read (`read_wait_peer_frame`). -/
theorem read_wait_peer_frame_src {h s w d u es t entry wait} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (_site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (found : u.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (zero : Engine.syscallNumber entry.context = 0)
    (missed : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 0) :
    ∃ prior, s.external.task? pid1 = some prior ∧ prior.phase = .blocked entry wait := by
  have mi := src.machine
  cases d with
  | run i => exact Coverage.WaitsKept.run mi step _ _ _ ⟨_,found,phase⟩
  | schedule tid =>
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    exact (ScheduleRows.schedule ready step).waits _ _ _ ⟨_,found,phase⟩
  | network id event =>
    have view := congrArg LinuxUserProofs.EngineProjection.EngineSocketView.machine
      (LinuxUserProofs.EngineProjection.network_view step)
    change LinuxUserProofs.EngineProjection.withoutNetworkObjects u =
      LinuxUserProofs.EngineProjection.withoutNetworkObjects s at view
    have same := congrArg (fun k : KernelState => k.external.task? pid1) view
    exact ⟨t,same ▸ found,phase⟩
  | trigger file ans => exact (Pid1Phase.trigger inv mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (Pid1Phase.reapExternal inv mi step).elim
  | reply a =>
    by_cases current : s.external.current = some pid1
    · obtain ⟨c,call,parent,nr⟩ := blocked_read_parent_reply mi current (Pid1Phase.reply inv mi step)
        found phase zero
      exact (missed c call parent nr).elim
    · exact read_wait_child_src inv src (.inl ⟨a,rfl,current⟩) step found phase
  | resume id a =>
    by_cases who : id = pid1
    · subst id
      obtain ⟨c,call,parent,nr⟩ := blocked_read_parent_resume (Pid1Phase.resume inv mi step) step
        found phase zero
      exact (missed c call parent nr).elim
    · exact read_wait_child_src inv src (.inr ⟨id,a,rfl,who⟩) step found phase

/-- The checked scalar wait of a blocked PID-1 read at the read site, traced along the prefixes of
one history (`read_wait_iterator_of_peer_frame` at one source). -/
theorem read_wait_checked_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∀ {t entry wait}, siteAt h s = .readFrame →
      s.external.task? pid1 = some t → t.phase = .blocked entry wait →
      Engine.syscallNumber entry.context = 0 →
      CheckedReadWait (Syscalls.Files.Read.Arguments.decode (Engine.syscallArguments entry.context)) wait := by
  induction inv.reached generalizing w with
  | boot ok loaded =>
    intro t entry wait _ found phase
    obtain ⟨task,lookup,user⟩ := (boot_pid1_process loaded).2
    cases Option.some.inj (lookup.symm.trans found)
    rw [phase] at user
    contradiction
  | @snoc h s d u es reach step ih =>
    let e := Edge.mk s d u es
    obtain ⟨cursor,arch⟩ := inv.prefix h.length e (by simp [e])
    have source : Invariant installed h s cursor := by simpa [e] using arch
    have sourceFacts : SourceFacts h s :=
      Sub.Pid1FdSources.src_at (pre := h) (x := e) (tail := []) src rfl
    have mi := sourceFacts.machine
    intro t entry wait site found phase zero
    have clear : enterSite u = none := by simp [enterSite,found,phase,Task.Phase.isUser]
    have before : siteAt h s = .readFrame := by
      simpa [siteAt,clear,List.foldl_append] using site
    by_cases observed : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0
    · obtain ⟨c,call,pid,nr⟩ := observed
      cases d with
      | reply a => exact read_reply_block_iterator source before step call pid nr found phase
      | resume tid a =>
        obtain ⟨who,prior,en,old,lookup,blocked,num,_,_⟩ := Contracts.Attempt.call_resume rfl call
        cases who.symm.trans pid
        have read : Engine.syscallNumber en.context = 0 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
        have first := ih source sourceFacts before lookup blocked read
        obtain ⟨rfl,rfl⟩ := read_reblock_iterator source mi before step call pid nr lookup blocked
          read first readWaitDescriptorRetained_of_fds found phase
        exact first
      | _ => cases call
    · obtain ⟨_,lookup,old⟩ := read_wait_peer_frame_src source sourceFacts before step found phase zero
        (fun c got who nr => observed ⟨c,got,who,nr⟩)
      exact ih source sourceFacts before lookup old zero

open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

/-- `ReadWaitOrigin` at one state. -/
def ReadWaitOriginAt (h : List Edge) (s : KernelState) : Prop :=
  ∀ {t entry wait}, siteAt h s = .readFrame →
    s.external.task? pid1 = some t → t.phase = .blocked entry wait → Engine.syscallNumber entry.context = 0 →
    let args := Syscalls.Files.Read.Arguments.decode (Engine.syscallArguments entry.context)
    ∃ file flags, wait = .socket (.vsock (.receive
      (Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount)))) ∧
      args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit ∧ DescriptorRetains s.external file

/-- `ReadWaitOrigin` at one source (`readWaitOrigin_of` with `read_wait_checked_src`). -/
theorem readWaitOrigin_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ReadWaitOriginAt h s := by
  intro t entry wait site found blocked nr
  have known := read_wait_checked_src inv src site found blocked nr
  obtain ⟨file,flags,shape⟩ := known.scalar
  exact ⟨file,flags,shape,known.range,
    readWaitDescriptorRetained_of_fds inv src.machine site found (shape ▸ blocked) nr⟩

/-- Copy of the private `read_resume_successor` (`Contracts/Wire/ReadCallClassification.lean`):
the accepted resume exposes the result of the saved scalar receive. -/
theorem read_resume_successor_on {h s w answers u es c task entry it file flags}
    (inv : Invariant installed h s w) (mi : MachineInv s) (site : siteAt h s = .readFrame)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    {args : Syscalls.Files.Read.Arguments}
    (shape : it = Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount))
    (range : args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit)
    (held : DescriptorRetains s.external it.file) :
    es = [] ∧ ReadResumeResult args entry it u.external := by
  have off : s.external.current ≠ some pid1 := by
    intro current
    obtain ⟨_,procs⟩ := mi.procs
    have valid := procs.tasks
    simp [KernelData.tasksValid,KernelData.currentTask?,current,found,blocked] at valid
  obtain ⟨id,sock,peer,q,conn,_⟩ := read_resume_socket inv site call pid nr found blocked answers none (Engine.cpuInfo P)
  obtain ⟨r,ran,_⟩ := Contracts.Attempt.resume_step_run step
  obtain ⟨after,events⟩ := accepted_resume_state ran step
  obtain ⟨empty,post⟩ := read_resume_dispatch found blocked off (inv.endpoint.pid1Quiet.not_pending found)
    (args := args) shape range held inv.endpoint.noKvm conn ran
  exact ⟨events.trans empty,after ▸ post⟩

/-- `read_resume_classified` from the origin at its source. -/
theorem read_resume_classified_on {h s w answers u es c} (inv : Invariant installed h s w)
    (mi : MachineInv s) (origin : ReadWaitOriginAt h s) (site : siteAt h s = .readFrame)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ReadOutcome ⟨s,.resume pid1 answers,u,es⟩ c := by
  obtain ⟨_,task,entry,wait,found,phase,number,arguments,observed⟩ := Contracts.Attempt.call_resume rfl call
  have zero : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
  obtain ⟨file,flags,shape,range,held⟩ := origin site found phase zero
  rw [← arguments] at shape range
  let args := Syscalls.Files.Read.Arguments.decode c.args
  let it := Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount)
  have blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))) := shape ▸ phase
  obtain ⟨empty,observedPost⟩ :=
    read_resume_successor_on inv mi site step call pid nr found blocked (args := args) rfl range held
  obtain ⟨t,lookup,saved | ⟨v,parked,bound,pages⟩⟩ := observedPost
  · apply ReadOutcome.waiting _ empty
    simpa [Contracts.Attempt.callValue,lookup,saved] using observed
  · have result : c.result = some v.toInt := by
      simpa [Contracts.Attempt.callValue,lookup,parked,Contracts.Attempt.complete_rax] using observed
    by_cases pos : 0 < v.toInt
    · change v.toInt.toNat ≤ c.args.arg3.toNat at bound
      change c.args.arg2.toNat + c.args.arg3.toNat ≤ _ at range
      obtain ⟨sp,mapped,_⟩ := pages 0 (by omega)
      obtain ⟨bs,copy,size⟩ := memory_of_readable_pages (a := c.args.arg2.toNat) (n := v.toInt.toNat) lookup mapped (by
        intro i hi
        obtain ⟨sp',other,read⟩ := pages i hi
        cases Option.some.inj (other.symm.trans mapped)
        exact ⟨by unfold AddressSpace.isUserAddress; simp only [decide_eq_true_eq]; omega,read⟩)
      apply ReadOutcome.data result pos _ size (size ▸ bound) empty
      simpa [returnedBytes,result,pid,show 0 ≤ v.toInt by omega,guard] using copy
    · exact .ended result (by omega) empty

/-- `ReadCallClassified` at one source: every observed PID-1 read at the read site is classified
from the source facts (`readCallClassified` at one source). -/
theorem readCallClassified_src {h s w d u es c} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ReadOutcome ⟨s,d,u,es⟩ c := by
  cases d with
  | reply => exact read_reply_classified inv site step call pid nr
  | resume tid answers =>
    obtain ⟨owner,_⟩ := Contracts.Attempt.call_resume rfl call
    cases owner.symm.trans pid
    exact read_resume_classified_on inv src.machine (readWaitOrigin_src inv src) site step call pid nr
  | _ => cases call

end ProvableZdr.Gate.Proof
