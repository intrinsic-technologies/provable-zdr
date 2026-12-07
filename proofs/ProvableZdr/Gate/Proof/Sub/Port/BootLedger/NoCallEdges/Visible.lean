import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Ingress
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.InputBuffer
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.FreshNetwork
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.NoCallEdges.RowCarry
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.NoCallEdges.Quiet
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.NoCallEdges.RunFrame
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.NoCallEdges.Network
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.Files.ResumeSource
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Boot ledger: edges while PID 1 carries no call and runs no instruction

With PID 1 the only task and no call outstanding, the only accepted decisions that do not run
PID 1 are a schedule of PID 1 and a network event (`visible_turn`). Both complete no call, emit no
socket output, keep PID 1's descriptors, the socket peers of its descriptors and every PID-1 byte,
and keep PID 1's call chain, so every visible boot row carries over (`bootRow_carry`). -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Machine CallSetup

namespace K1

/-- The accepted decisions that do not run PID 1 while it carries no call. -/
inductive VisibleTurn : Decision → Prop
  | schedule : VisibleTurn (.schedule pid1)
  | network (id event) : VisibleTurn (.network id event)

theorem visible_turn {s d u es} (mi : MachineInv s) (only : VM.OnlyTask s pid1)
    (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (idle : ∀ task entry, s.external.task? pid1 = some task → ¬ Coverage.Carries task.phase entry) :
    VisibleTurn d := by
  have note : s.external.notifyingChild = none := by
    obtain ⟨_, facts⟩ := mi.procs
    exact facts.noNotification
  cases d with
  | run i =>
    exfalso
    cases cur : s.external.current with
    | none => simp [Engine.step, cur, note] at step
    | some tid =>
      cases ex : s.external.userExecution? tid with
      | none => simp [Engine.step, cur, ex] at step
      | some ref =>
        have look := TaskAt.lookup ref.toTaskAt
        obtain rfl := only tid _ look
        have user := ref.user
        exact notOwn i rfl ⟨cur, by simp [look, user]⟩
  | schedule tid =>
    by_cases same : tid = pid1
    · subst same; exact .schedule
    · exfalso
      have absent : s.external.task? tid = none := by
        cases f : s.external.task? tid with
        | none => rfl
        | some t => exact (same (only tid t f)).elim
      have none' : s.external.taskAt? tid = none := by
        simp [KernelData.taskAt?, absent]
      cases cur : s.external.current with
      | none => simp [Engine.step, Engine.schedule, cur, note, none', Id.run] at step
      | some c => simp [Engine.step, Engine.schedule, cur, none', Id.run] at step
  | reply answers =>
    exfalso
    cases cur : s.external.current with
    | none => simp [Engine.step, cur, note] at step
    | some tid =>
      cases pend : s.external.pendingSyscall? tid with
      | none =>
        cases f : s.external.task? tid with
        | none => simp [Engine.step, cur, note, pend, f] at step
        | some t =>
          obtain rfl := only tid t f
          have good := (mi.pid1.settled t f).phase
          cases ph : t.phase with
          | syscall entry => exact idle t entry f (.inl ph)
          | blocked entry wait => exact idle t entry f (.inr (.inl ⟨wait, ph⟩))
          | interrupted entry code => exact idle t entry f (.inr (.inr ⟨code, ph⟩))
          | user | trapped _ | parked _ => simp [Engine.step, cur, note, pend, f, ph] at step
          | _ => rw [ph] at good; exact good.elim
      | some call =>
        obtain ⟨_, look, ph⟩ := pendingSyscall_lookup call
        obtain rfl := only tid _ look
        exact idle _ _ look (.inl ph)
  | resume tid answers =>
    exfalso
    obtain ⟨t, entry, wait, look, ph, _⟩ := Files.resumed_blocked_task step
    obtain rfl := only tid t look
    exact idle t entry look (.inr (.inl ⟨wait, ph⟩))
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (KernelFrame.accepted mi step).elim
  | trigger file answers => exact (KernelFrame.accepted mi step).elim
  | network id event => exact .network id event

/-- The ledger step for a visible-context edge. -/
theorem visible_core {h s w d u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (st : BootState h s) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (idle : ∀ task entry, s.external.task? pid1 = some task → ¬ Coverage.Carries task.phase entry) :
    BootState (h ++ [⟨s, d, u, es⟩]) u := by
  have mi := parts.machine
  obtain ⟨frame, keep⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  have calls : callers (h ++ [⟨s, d, u, es⟩]) = callers h := by
    unfold callers; rw [callStack_snoc, keep]; rfl
  have vis : ∀ ctx, Control.scrubContext u = some ctx → bootRow h s .running ctx := by
    intro ctx shown
    rcases frame.visible ctx shown with prev | ⟨old, entry, v, was, carries, _⟩
    · by_cases sel : Control.selected s
      · obtain rfl : ctx = ThreadContext.capture s :=
          Option.some.inj (prev.symm.trans (Control.activeContext sel.1 sel.2))
        exact st.rows.1 sel
      · obtain ⟨t, was, parked⟩ := Sub.Pid1Stack.parked_of_scrub prev sel
        exact (st.rows.2 t was).1 ctx parked
    · exact (idle old entry was carries).elim
  have positions (c : Carry h (h ++ [⟨s, d, u, es⟩]) s u) :
      Pid1Positions (bootRow (h ++ [⟨s, d, u, es⟩]) u) u := by
    refine ⟨fun sel => bootRow_carry c (vis _ (Control.activeContext sel.1 sel.2)),
      fun task found => ⟨fun ctx parked =>
        bootRow_carry c (vis ctx (Sub.Pid1Stack.scrub_of_parked found parked)),
        fun entry ph => ?_, fun entry wait ph => ?_, fun entry code ph => ?_⟩⟩
    · obtain ⟨old, was, carried⟩ := frame.carries task entry found (.inl ph)
      exact (idle old entry was carried).elim
    · obtain ⟨old, was, carried⟩ := frame.carries task entry found (.inr (.inl ⟨wait, ph⟩))
      exact (idle old entry was carried).elim
    · obtain ⟨old, was, carried⟩ := frame.carries task entry found (.inr (.inr ⟨code, ph⟩))
      exact (idle old entry was carried).elim
  cases visible_turn mi st.only step notOwn idle with
  | schedule =>
    obtain ⟨empty, log⟩ := ReceiveEndSilent.pid1_schedule_silent mi step
    subst empty
    have call : (Edge.mk s (.schedule pid1) u []).call = none := rfl
    obtain ⟨phase, raw⟩ :=
      (InitialRecordAction.idle call rfl).observations inv.endpoint.channels log st.phase
    have fr := KernelFrame.schedule mi step
    have same : fview u.external = fview s.external := by
      simp only [fview, Prod.mk.injEq]
      refine ⟨?_, fr.rows.tables, fr.rows.opened, fr.files.sockets, ?_⟩
      · cases hu : u.external.task? pid1 with
        | none =>
          have r := fr.rows.tasks pid1
          rw [hu] at r
          cases hs : s.external.task? pid1 with
          | none => rfl
          | some b => rw [hs] at r; cases r
        | some a =>
          obtain ⟨old, was, keeps⟩ := fr.tasks.tasks pid1 a hu
          rw [was]
          exact congrArg some keeps.2.1
      · funext t
        have r := congrArg Option.isSome (fr.rows.tasks t)
        simpa only [Option.isSome_map] using r
    refine BootState.of_rows (onlyTask_of_fview same st.only) phase (positions ⟨calls, fun x o => ?_, fun m n f hu =>
      m n f ((descriptor_of_fview same n).symm.trans hu), fun fd id o => ?_,
      fun fd o => PeerFd.transport (descriptor_of_fview same fd) (sockets_of_fview same) o,
      fr.gateByte, fun fd _ => LivePeerFd.transport (descriptor_of_fview same fd) (sockets_of_fview same),
      fun _ fresh => fresh.transport (sockets_of_fview same), fun fd =>
        PeerFd.transport (descriptor_of_fview same fd) (sockets_of_fview same)⟩)
      (raw.trans st.session) (InputBuffer.pending_snoc st.pending rfl)
    · exact holds_quiet call rfl o
    · unfold SockFd at *; rw [descriptor_of_fview same]; exact o
  | network id event =>
    have vs := mi.sockets
    have empty := network_no_events vs step
    subst empty
    have view := network_view step
    have call : (Edge.mk s (.network id event) u []).call = none := rfl
    obtain ⟨phase, raw⟩ :=
      (InitialRecordAction.idle call rfl).observations inv.endpoint.channels (view_nsm view) st.phase
    refine BootState.of_rows (fun t task f => st.only t task ((view_task view t).symm.trans f)) phase
      (positions ⟨calls, fun x o => ?_, view_marker view, fun fd id o => ?_,
        fun fd o => network_peerFd vs step o, view_byte view, fun _ _ => network_livePeerFd step,
        fun _ fresh => fresh.network step, fun _ => network_peerFd vs step⟩) (raw.trans st.session) (InputBuffer.pending_snoc st.pending rfl)
    · exact holds_quiet call rfl o
    · unfold SockFd at *; rw [view_sockId view]; exact o

end K1
end ProvableZdr.Gate.Proof.Boot
