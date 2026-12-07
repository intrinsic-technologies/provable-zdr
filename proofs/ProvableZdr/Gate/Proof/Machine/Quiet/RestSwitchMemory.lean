import ProvableZdr.Gate.Proof.Machine.Quiet.RestSwitchFetch
import ProvableZdr.Gate.Proof.Machine.Quiet.RestReplyPages
import ProvableZdr.Gate.Proof.Machine.Quiet.RestMarkerFrame
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs Sub.ParkedPid1

theorem selected_space {s : KernelState} (sel : Control.selected s)
    (home : ∀ t, s.external.task? pid1 = some t → t.space = ⟨0⟩) :
    s.external.currentSpace? = s.external.space? ⟨0⟩ := by
  obtain ⟨t, found, _⟩ := (privconst% ProvableZdr.Gate.Proof.Successor
    ProvableZdr.Gate.Proof.Successor.selected_task) sel
  simp only [KernelData.currentSpace?, KernelData.currentTask?, sel.1, Option.bind_some, found, home t found]

theorem guard_of_pages {s u : KernelState} (capture : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s)
    (before : s.external.currentSpace? = s.external.space? ⟨0⟩)
    (after : u.external.currentSpace? = u.external.space? ⟨0⟩)
    (pages : ParentGuardMemory s.external u.external) : Control.GuardFrame u s := by
  refine ⟨capture, congrArg (·.getD {}) (after.trans (pages.space.trans before.symm)), ?_⟩
  intro addr
  simp only [memByte, X86.Machine.PhysicalMemory.read, Machine.Platform.readByte, after, before, pages.space]
  cases vm : s.external.space? ⟨0⟩ with
  | none => rfl
  | some sp =>
    have same : sp.readByte u.external.backing addr.toNat = sp.readByte s.external.backing addr.toNat := by
      unfold AddressSpace.readByte AddressSpace.resolve
      cases mapped : sp.mappingAt? addr.toNat with
      | none => rfl
      | some m =>
        cases back : m.backing with
        | none => simp [back]
        | some pb => simp [back, pages.bytes sp vm addr.toNat m pb mapped back]
    simp only [same]

/-- A reply during the parent's uninterrupted parked interval changed its address
space or one of its mapped bytes. -/
def ParkedReplyChange (h : List Edge) (old : KernelState) (ctx : Machine.ThreadContext) : Prop :=
  ∃ pre first tail, h = pre ++ first :: tail ∧ first.before = old ∧
    (∀ e ∈ first :: tail, ParkedWith e.after ctx) ∧ ∃ e ∈ first :: tail,
      ∃ answers, e.decision = .reply answers ∧ ReplyMemoryChange e.before.external e.after.external answers

/-- Every stored reply is an accepted edge from its own source prefix. -/
theorem no_parked_reply_change {h s w old ctx} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ¬ ParkedReplyChange h old ctx := by
  rintro ⟨pre, first, tail, split, _, _, e, mem, ans, replied, change⟩
  have member : e ∈ h := split ▸ List.mem_append_right _ mem
  obtain ⟨past, rest, history⟩ := List.append_of_mem member
  have facts := src.earlier history
  have step := reached_edge_step inv.reached member
  rw [replied] at step
  exact no_reply_memory_change facts.machine (facts.extra.prefixData facts.machine) step change

private theorem archived_pages {h s w e ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (safe : Llama2c.PrefixConfined engineElf) (member : e ∈ h) (shown : Control.scrubContext e.before = some ctx)
    (other : CryptoBridge.Other pid1 e.before e.decision) :
    ParentGuardMemory e.before.external e.after.external := by
  obtain ⟨pre, tail, split⟩ := List.append_of_mem member
  obtain ⟨v, archive⟩ := inv.prefix pre.length e (by simp [split])
  have past := src.earlier split
  have snapshot : Invariant installed pre e.before v := by simpa [split] using archive
  have step := reached_edge_step inv.reached member
  obtain ⟨s', d, u', es⟩ := e
  cases d with
  | run i =>
    exact .peerRun past.machine (fun sel => other i rfl sel.1) past.extra.parentIsolation step
  | schedule _ => exact .schedule past.machine step
  | network _ _ => exact .network step
  | reply ans => exact parked_reply_memory snapshot past shown step
  | resume tid ans =>
    have peer : tid ≠ pid1 := by
      rintro rfl
      obtain ⟨_, _, t, en, wait, _, _, row, blocked, _⟩ := (KernelFrame.resume past.machine step).trace
      change Control.scrubContext s' = some ctx at shown
      simp [Control.scrubContext, row, blocked] at shown
    apply ParentGuardMemory.peerResume past.machine (past.extra.prefixData past.machine) peer step _ past.extra.parentIsolation
    rcases peer_retry_cases snapshot past safe peer step with ⟨t, en, found, blocked⟩ | marker
    · obtain ⟨r, ran, target⟩ := Resume.resume_cases step
      have off := Procs.blocked_off_current past.machine.procs.choose_spec.tasks found blocked
      obtain ⟨_, _, kernel, _⟩ := Extra.ChildTrack.pause_retry_kernel past.machine.pid1.noKvm found blocked off ran
      have after := (congrArg (fun st : KernelState => st.external) target).trans kernel
      change u'.external.space? ⟨0⟩ = s'.external.space? ⟨0⟩
      rw [after]
      rfl
    · obtain ⟨t, _, found, rows⟩ := marker_retry_rows snapshot past safe peer step marker
      exact rows.peers ⟨0⟩ (past.machine.peerPages.2.peers tid t peer found).1.symm
  | trigger _ _ => exact (Pid1Phase.trigger snapshot past.machine step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (Pid1Phase.reapExternal snapshot past.machine step).elim

/-- The original instruction guard survives the parking edge, the intervening peer
steps and the schedule back into PID 1. -/
theorem switchIn_location_of_capture {h s w u es old} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (safe : Llama2c.PrefixConfined engineElf) (step : Engine.step P s (.schedule pid1) = .next u es) (sel : Control.selected u)
    (saved : CapturedGateAt h s u old) :
    SwitchInLocation u := by
  obtain ⟨pre, first, tail, split, rfl, gate, capture, selected, path, before, peers⟩ := saved
  have pages := ParentGuardMemory.interval path (by
    intro e occurs
    have other := (peers e occurs).1
    have shown : Control.scrubContext e.before = some (Machine.ThreadContext.capture u) := by
      rcases List.mem_cons.mp occurs with rfl | later
      · exact capture ▸ Control.activeContext selected.1 selected.2
      · obtain ⟨t, found, phase⟩ := before e later
        exact Sub.Pid1Stack.scrub_of_parked found phase
    exact archived_pages inv src safe (split ▸ List.mem_append_right _ occurs) shown other)
  obtain ⟨v, archive⟩ := inv.prefix pre.length first (by simp [split])
  have start := selected_space selected archive.endpoint.refined.machine.images.taskSpace
  have layout := (schedule_memory src.machine step).image (d := .schedule pid1) (es := es)
    inv.endpoint.refined.machine.images
  have frame := guard_of_pages capture start (selected_space sel layout.taskSpace)
    (pages.trans (.schedule src.machine step))
  obtain ⟨loc, found, guards⟩ := gate.location_of_frame frame
  intro atPC row
  cases Option.some.inj (found.symm.trans row)
  exact guards

theorem switchIn_location {h s w u es old} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (safe : Llama2c.PrefixConfined engineElf) (step : Engine.step P s (.schedule pid1) = .next u es) (sel : Control.selected u)
    (saved : CapturedGateAt h s u old) (_kept : ¬ ParkedReplyChange h old (Machine.ThreadContext.capture u)) :
    SwitchInLocation u :=
  switchIn_location_of_capture inv src safe step sel saved

end ProvableZdr.Gate.Proof.QuietRest
