import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Assembly
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Machine.ProcessHandlers

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts

/-- Kernel table rows used by the passive attempt transport. -/
structure KernelPeers (before after : KernelData) : Prop where
  tasks : ∀ t, t ≠ pid1 → after.task? t = before.task? t
  groups : ∀ p, p ≠ .namespaceInit → after.process? p = before.process? p

theorem KernelPeers.of_tables {k g : KernelData} (tasks : g.tasks = k.tasks) (groups : g.processes = k.processes) :
    KernelPeers k g :=
  ⟨fun t _ => by simp only [KernelData.task?,tasks],fun p _ => by simp only [KernelData.process?,groups]⟩

theorem KernelPeers.trans {k g u : KernelData} (old : KernelPeers k g) (after : KernelPeers g u) : KernelPeers k u :=
  ⟨fun t diff => (after.tasks t diff).trans (old.tasks t diff),fun p diff => (after.groups p diff).trans (old.groups p diff)⟩

theorem KernelPeers.setTask {k g : KernelData} (old : KernelPeers k g) (t : Task) :
    KernelPeers k (g.setTask pid1 t) :=
  ⟨fun _ off => by rw [task?_setTask,ite_eq_right (Ne.symm off)]; exact old.tasks _ off,old.groups⟩

private theorem blocked_peers {s u : KernelState} {r : Result} {es}
    (blocked : r.outcome = .blocked) (finish : Engine.completeSyscall P s pid1 r = .next u es) :
    KernelPeers r.kernel u.external := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,blocked] at finish
  split at finish <;> try contradiction
  split at finish
  · cases finish; exact KernelPeers.of_tables rfl rfl
  · split at finish <;> try contradiction
    split at finish <;> try contradiction
    cases finish
    constructor
    · intro t off
      change (Rseq.scheduleRefreshFor r.kernel pid1).task? t = _
      simp [Rseq.scheduleRefreshFor,task?_modifyTask,Ne.symm off]
    · intro _ _; rfl

theorem kernelPeers_of_completion {s u : KernelState} {r : Result} {es}
    (shape : Sink.ReturnedOrBlocked r.outcome) (quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false)
    (finish : Engine.completeSyscall P s pid1 r = .next u es) : KernelPeers r.kernel u.external := by
  rcases shape with ⟨v,ret⟩ | blocked
  · have clear : (r.kernel.task? pid1).all (fun t => !t.signalPending) = true := by
      cases row : r.kernel.task? pid1 <;> simp_all
    have other (t : Tid) (off : t ≠ pid1) := completeSyscall_signalQuiet_other ret
      (fun same => off (Std.LawfulEqCmp.eq_of_compare same).symm) clear finish
    refine ⟨fun t off => (other t off).2,?_⟩
    have allGroups := (other ⟨0⟩ (by decide)).1
    intro p _
    simp only [KernelData.process?,allGroups]
  · exact blocked_peers blocked finish

theorem selected_of_completion {s u : KernelState} {r : Result} {es}
    (shape : Sink.ReturnedOrBlocked r.outcome) (quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false)
    (finish : Engine.completeSyscall P s pid1 r = .next u es) (current : u.external.current = some pid1) :
    Control.selected u := by
  rcases shape with ⟨v,ret⟩ | blocked
  · have ph := (Cleanup.completed_reply_value ret quiet finish).1
    obtain ⟨t,found,phase⟩ := Option.map_eq_some_iff.mp ph
    exact ⟨current,by simp [found,phase,Task.Phase.isUser]⟩
  · rw [(completeSyscall_blocked blocked finish).2.2] at current
    contradiction

/-- A PID-1 reply that leaves the parent on CPU returned it to user mode. A retry
cannot select its previously blocked caller. -/
theorem parent_call_selected {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (current : u.external.current = some pid1) : Control.selected u := by
  rcases Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    obtain ⟨p,hit,_,_,_⟩ := Attempt.call_reply rfl call
    revert p hit
    rw [who]
    intro p hit _ _
    obtain ⟨r,dispatch,finish⟩ := Attempt.reply_exec hit (mi.seccomp _ _ (Attempt.ref_task p).1) step
    have init := Fields.Pid1.replyHandler inv mi p hit dispatch
    have noExec := (Pid1Phase.handler_kept inv mi hit dispatch).2 rfl
    have quiet (t) (row : r.kernel.task? pid1 = some t) := init.facts.quiet.not_pending row
    cases out : r.outcome with
    | returns v => exact selected_of_completion (.inl ⟨v,out⟩) quiet finish current
    | blocked => exact selected_of_completion (.inr out) quiet finish current
    | exits => rw [(completeSyscall_exits out finish).2.2] at current; contradiction
    | restores ctx fp => exact (init.kept _ _ out).elim
    | executes ent stack => exact (noExec _ _ out).elim
  · change d = .resume c.tid a at dec
    rw [who] at dec
    subst d
    obtain ⟨r,run,rfl⟩ := Resume.resume_cases step
    obtain ⟨_,proc⟩ := mi.procs
    obtain ⟨_,_,_,_,_,off,kept⟩ := Resume.resume_rows
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets (proc.waits pid1) run
    exact (off (kept.current _ current)).elim

private structure SleepState (k g : KernelData) : Prop where
  current : g.current = some pid1
  peers : KernelPeers k g
  clean : VM.NoKvm g

private theorem SleepState.setTask {k g : KernelData} (state : SleepState k g) (t : Task) :
    SleepState k (g.setTask pid1 t) :=
  ⟨state.current,state.peers.setTask t,⟨state.clean.files,state.clean.vms⟩⟩

private theorem sleep_body {k : KernelData} (args : Time.Nanosleep.Arguments) :
    Execs.Outcomes (SleepState k) (fun out u => Sink.ReturnedOrBlocked out ∧ SleepState k u)
      (Time.Nanosleep.execute args) := by
  apply Procs.sleep_outcomes
  · intro v _ state; exact ⟨.inl ⟨_,rfl⟩,state⟩
  · intro ctx mid _ state ran
    obtain ⟨x,t,cur,_,eq⟩ := Attempt.modifyCurrentTask_run ran
    cases Option.some.inj (cur.symm.trans state.current)
    rw [eq]; exact state.setTask _
  · intro clock ctx mid _ state ran
    obtain ⟨tm,eq⟩ := Contracts.Sink.read_time_kernel ran
    rw [eq]
    exact ⟨state.current,⟨state.peers.tasks,state.peers.groups⟩,⟨state.clean.files,state.clean.vms⟩⟩
  · intro timer ctx last out state ran
    obtain ⟨rfl,x,t,en,sel,_,_,eq⟩ := Attempt.block_run_frame ran
    cases Option.some.inj (sel.symm.trans state.current)
    exact ⟨.inr rfl,eq ▸ state.setTask _⟩

theorem sleep_reply_rows {h s w u es c answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 230) :
    PeerRows ⟨s,.reply answers,u,es⟩ ∧ (u.external.current = some pid1 → Control.selected u) := by
  obtain ⟨p,hit,num,args,_⟩ := Attempt.call_reply rfl call
  revert p hit num args
  rw [who]
  intro p hit num args
  obtain ⟨r,dispatch,finish⟩ := Attempt.reply_exec hit (mi.seccomp _ _ (Attempt.ref_task p).1) step
  have quiet (t) (row : r.kernel.task? pid1 = some t) := (Fields.Pid1.replyHandler inv mi p hit dispatch).1.quiet.not_pending row
  rw [BitVec.eq_of_toNat_eq (num.symm.trans nr) (y := (230 : BitVec 64))] at dispatch
  have route : catalog.lookup 230 = some (fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) := rfl
  obtain ⟨mid,body,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release route dispatch
  have result := KernelFrame.stack_retries (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩)
    (Q := fun out u => Sink.ReturnedOrBlocked out ∧ SleepState s.external u) (by
      intro start last out grew actual
      apply sleep_body _ _ actual
      exact grew.induct_state (A := SleepState s.external)
        ⟨p.selected, KernelPeers.of_tables rfl rfl,inv.endpoint.noKvm⟩ (by
          intro k id n m reg hit old
          unfold StackGrowth.grow; split <;> exact ⟨old.current,⟨old.peers.tasks,old.peers.groups⟩,⟨old.clean.files,old.clean.vms⟩⟩)) body
  have peers : KernelPeers s.external u.external :=
    (release result.2.clean ▸ result.2.peers).trans (kernelPeers_of_completion result.1 quiet finish)
  exact ⟨⟨Reply.sleep_reply_events inv dispatch finish,peers.tasks,peers.groups⟩,
    selected_of_completion result.1 quiet finish⟩

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
