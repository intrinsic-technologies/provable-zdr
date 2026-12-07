import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.ChildLifetime
import ProvableZdr.Gate.Contracts.CallSetup.InstructionHistory
import ProvableZdr.Gate.Contracts.CallSetup.SlotStores
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerReply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ParentSlot
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ParentIsolation
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Child steps against the parked or hidden parent

The two frame facts of `Contracts/Coverage/StackOwn.lean` (`ChildStepParentFrame` and the
hidden-parent counterpart), stated here against a state-local `MachineInv`. Both have two
halves:

* the context half is a task frame: a step that is not a PID-1 instruction leaves PID 1's
  visible context, or its hidden saved phase, as it was;
* the slot half says the step writes no byte of PID 1's stack, which is the cross-task page
  isolation (`peerPages`), not a child field.

`Sub.PhaseWindows.ParentFrames` proves both statements from the archived parent-page isolation.
`hiddenContextInstall` (`HiddenContextInstall`) is proved from
coverage's context frames (`Pid1Phase`). The frames of the child fields (`ChildKept`, `ChildReplied`) are over `KernelData`
and do not read PID 1's registers or its parked context, so the context half needs the
`KernelState`-level frame that the `pid1Ctx` step cases prove. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The decision acts for a task other than PID 1: a run or a reply while another task is
selected, or the resume or scheduling of another task. -/
def ChildDecision (e : Edge) : Prop :=
  match e.decision with
  | .run _ | .reply _ => ∃ t, e.before.external.current = some t ∧ t ≠ pid1
  | .resume t _ | .schedule t => t ≠ pid1
  | _ => False

/-- `ChildStepParentFrame`, with the machine invariant of the state before: with a
child outstanding and the parent's context visible, a decision that is not a PID-1 instruction
keeps that context and every saved CALL slot. -/
def ChildStepParentFrame' : Prop :=
  ∀ {h : List Edge} {w : Cursor} {e : Edge} {ctx : Machine.ThreadContext} (f : CallFrame),
    Invariant installed h e.before w → MachineInv e.before →
    Engine.step P e.before e.decision = .next e.after e.events →
    outstandingChild h ≠ none → Control.scrubContext e.before = some ctx →
    parentInstruction e = none →
    Control.scrubContext e.after = Control.scrubContext e.before ∧
      (SlotSaved e.before f → SlotSaved e.after f)

/-- The hidden-parent counterpart: with a child outstanding and the parent's context hidden (PID 1
is inside a call), a child's step, including the group-exit kill and signal delivery it may run,
keeps PID 1's phase, with the context it saved, and every saved CALL slot. -/
def ChildStepHiddenParentFrame : Prop :=
  ∀ {h : List Edge} {w : Cursor} {e : Edge} (f : CallFrame),
    Invariant installed h e.before w → MachineInv e.before →
    Engine.step P e.before e.decision = .next e.after e.events →
    outstandingChild h ≠ none → Control.scrubContext e.before = none → ChildDecision e →
    (∀ t, e.before.external.task? pid1 = some t →
      ∃ t', e.after.external.task? pid1 = some t' ∧ t'.phase = t.phase) ∧
      (SlotSaved e.before f → SlotSaved e.after f)

/-- A decision that executes no PID-1 instruction frames the source of its visible PC. -/
theorem peerContextFrame {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (mi : MachineInv e.before) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (idle : ∀ i, e.decision = .run i → ¬Control.selected e.before) :
    Coverage.CtxFrame e.before e.after := by
  have ran := step
  cases decision : e.decision with
  | run i => rw [decision] at ran; exact Pid1Phase.run_other inv mi (idle _ decision) ran
  | reply answers => rw [decision] at ran; exact Pid1Phase.reply inv mi ran
  | resume tid answers => rw [decision] at ran; exact Pid1Phase.resume inv mi ran
  | schedule tid => rw [decision] at ran; exact Pid1Phase.schedule inv mi ran
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => rw [decision] at ran; exact (Pid1Phase.reapExternal inv mi ran).elim
  | trigger file answers => rw [decision] at ran; exact (Pid1Phase.trigger inv mi ran).elim
  | network id event =>
    rw [decision] at ran
    have view := congrArg EngineProjection.EngineSocketView.machine
      (EngineProjection.network_view ran)
    change EngineProjection.withoutNetworkObjects e.after =
      EngineProjection.withoutNetworkObjects e.before at view
    refine Coverage.CtxFrame.of_same ?_ ?_ ?_
    · have tasks := congrArg (fun z : KernelState => z.external.task? pid1) view
      exact tasks
    · have same := congrArg (fun z : KernelState => z.external.current) view
      simpa [EngineProjection.withoutNetworkObjects, KernelData.task?] using same
    · have same := congrArg Machine.ThreadContext.capture view
      exact same

/-- A peer decision cannot install a new PC at a target outside the measured continuations. -/
theorem parentAt_of_peer {h w} {e : Edge} {target : BitVec 64}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (quiet : parentInstruction e = none) (arrived : parentAt e.after target)
    (entry : savedContinuation target.toNat = false) : parentAt e.before target := by
  have frame := peerContextFrame inv mi step (fun i run selected => by
    simp [parentInstruction, run, selected.1, selected.2] at quiet)
  rcases frame.arrival mi.pid1Ctx arrived with prior | saved
  · exact prior
  · simp [entry] at saved

/-- `HiddenContextInstall`, with the machine invariant of the state before: a step
from a state that hides PID 1's context to one that shows it installs the completion of a measured
call, whose program counter is two bytes after a measured `SYSCALL`. The hidden source already
excludes an instruction of PID 1, so `parentInstruction e = none` is not needed. -/
theorem hiddenContextInstall {h : List Edge} {w : Cursor} {e : Edge} {ctx : Machine.ThreadContext}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (hidden : Control.scrubContext e.before = none)
    (shown : Control.scrubContext e.after = some ctx) :
    ∃ pc ∈ syscallPCs, ctx.RIP = BitVec.add pc 2 := by
  have idle : ¬ Control.selected e.before := fun selected => by
    have live := Control.activeContext selected.1 selected.2
    rw [hidden] at live
    cases live
  have unparked : ∀ task saved, e.before.external.task? pid1 = some task →
      task.phase ≠ .parked saved := by
    intro task saved found phase
    simp [Control.scrubContext, found, phase, bind, Option.bind, pure] at hidden
  have measured : ∀ {held : Machine.ThreadContext}, Coverage.Source e.before held →
      ∃ pc ∈ syscallPCs, held.RIP = BitVec.add pc 2 := by
    rintro held (⟨selected, _⟩ | ⟨task, found, phase⟩ | ⟨task, entry, v, found, carries, rfl⟩)
    · exact (idle selected).elim
    · exact (unparked task held found phase).elim
    · obtain ⟨pc, ret, regs, _, _⟩ :=
        Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 task found) carries
      exact ⟨pc, regs.site, ret⟩
  have frame := peerContextFrame inv mi step (fun _ _ => idle)
  cases lookup : e.after.external.task? pid1 with
  | none => simp [Control.scrubContext, lookup] at shown
  | some task =>
    cases phase : task.phase with
    | user =>
      by_cases current : e.after.external.current = some pid1
      · have user : (e.after.external.task? pid1).any (fun t => t.phase.isUser) = true := by
          simp [lookup, phase, Task.Phase.isUser]
        have live := Control.activeContext (s := e.after) current user
        obtain rfl : Machine.ThreadContext.capture e.after = ctx :=
          Option.some.inj (live.symm.trans shown)
        obtain ⟨held, source, rip, _⟩ := frame.live ⟨current, user⟩
        obtain ⟨pc, site, ret⟩ := measured source
        exact ⟨pc, site, rip.trans ret⟩
      · simp [Control.scrubContext, lookup, phase, current, guard, bind, Option.bind] at shown
    | parked saved =>
      have eq : saved = ctx := by
        simpa [Control.scrubContext, lookup, phase, bind, Option.bind, pure] using shown
      subst eq
      obtain ⟨prev, was, kept | ⟨selected, _⟩⟩ := frame.task task lookup
      · rw [phase] at kept
        rcases kept with same | ⟨entry, v, carries, rfl⟩
        · exact (unparked prev saved was same).elim
        · exact measured (.inr (.inr ⟨prev, entry, v, was, carries, rfl⟩))
      · exact (idle selected).elim
    | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
      simp [Control.scrubContext, lookup, phase, bind, Option.bind] at shown

/-- Reduction of the visible parent frame for an arbitrary saved word. A peer instruction
needs isolation only for read-only mappings. On reply and resume the BSS frame already
preserves the word's bytes inside the measured BSS. -/
theorem childStepParentFrame_of_pageFacts {h w} {e : Edge} {ctx} (f : CallFrame)
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (pk : PrefixData e.before.external) (noKvm : NoKvmDevice e.before.external)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (shown : Control.scrubContext e.before = some ctx) (idle : parentInstruction e = none)
    (readonly : ∀ i, e.decision = .run i → ∀ j < 8, let addr := (f.slot + BitVec.ofNat 64 j).toNat
      ∀ b, Control.gateByte e.before addr = some b → ∀ sp m pb, e.before.external.space? ⟨0⟩ = some sp → sp.mappingAt? addr = some m →
        m.backing = some pb → m.permissions.write = false → IsolatedPage e.before.external pb)
    (handler : ((∃ a, e.decision = .reply a) ∨ (∃ t a, e.decision = .resume t a)) →
      ∀ j < 8, let addr := (f.slot + BitVec.ofNat 64 j).toNat
        ¬ Pid1BssAddress addr → ∀ b, Control.gateByte e.before addr = some b → Control.gateByte e.after addr = some b) :
    Control.scrubContext e.after = Control.scrubContext e.before ∧ (SlotSaved e.before f → SlotSaved e.after f) := by
  refine ⟨KernelFrame.peer_scrubContext inv mi step shown idle, KernelFrame.peer_slot_of_active_bytes mi step ?_⟩
  rintro (⟨i, run⟩ | other) j bound <;> dsimp only <;> intro b read
  · have ran := run ▸ step
    exact KernelFrame.peer_run_readable_byte inv mi (fun active => by
      simp [parentInstruction,run,active.1,active.2] at idle) ran read (readonly i run j bound b read)
  · by_cases inside : Pid1BssAddress (f.slot + BitVec.ofNat 64 j).toNat
    · exact (KernelFrame.peer_bss_byte inv mi pk noKvm step shown idle inside).trans read
    · exact handler other j bound inside b read

/-- With read-only isolation on peer runs and retries, only the reply handler's
source-readable bytes outside the measured BSS remain. -/
theorem childStepParentFrame_of_reply {h w} {e : Edge} {ctx} (f : CallFrame)
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (pk : PrefixData e.before.external) (noKvm : NoKvmDevice e.before.external)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (shown : Control.scrubContext e.before = some ctx) (idle : parentInstruction e = none)
    (readonly : ((∃ i, e.decision = .run i) ∨ (∃ t a, e.decision = .resume t a)) →
      ∀ j < 8, let addr := (f.slot + BitVec.ofNat 64 j).toNat
        ∀ b, Control.gateByte e.before addr = some b → ∀ sp m pb, e.before.external.space? ⟨0⟩ = some sp →
          sp.mappingAt? addr = some m → m.backing = some pb → m.permissions.write = false → IsolatedPage e.before.external pb)
    (reply : ∀ a, e.decision = .reply a → ∀ j < 8, let addr := (f.slot + BitVec.ofNat 64 j).toNat
      ¬ Pid1BssAddress addr → ∀ b, Control.gateByte e.before addr = some b → Control.gateByte e.after addr = some b) :
    Control.scrubContext e.after = Control.scrubContext e.before ∧ (SlotSaved e.before f → SlotSaved e.after f) := by
  apply childStepParentFrame_of_pageFacts f inv mi pk noKvm step shown idle
  · exact fun i run => readonly (.inl ⟨i,run⟩)
  · rintro (⟨a, op⟩ | ⟨t, a, op⟩) j hj
    · exact reply a op j hj
    · dsimp only
      intro _ b read
      exact KernelFrame.peer_resume_readable_byte inv mi pk (op ▸ step) shown read
        (readonly (.inr ⟨t,a,op⟩) j hj b read)

/-- The visible-parent frame follows from read-only backing isolation and the remaining
child syscall bodies. All exit stages, syscall completion, retries and scheduling are handled. -/
theorem childStepParentFrame_of_handlers {h w} {e : Edge} {ctx} (f : CallFrame)
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (pk : PrefixData e.before.external) (noKvm : NoKvmDevice e.before.external)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (shown : Control.scrubContext e.before = some ctx) (idle : parentInstruction e = none)
    (readonly : ((∃ i, e.decision = .run i) ∨ (∃ t ans, e.decision = .resume t ans) ∨
      ((∃ ans, e.decision = .reply ans) ∧ KernelFrame.CleanupSelected e.before.external)) → ∀ j < 8, let a := (f.slot + BitVec.ofNat 64 j).toNat
        ∀ b, Control.gateByte e.before a = some b → KernelFrame.ReadOnlyIsolatedAt e.before.external a)
    (handlers : ∀ ans, e.decision = .reply ans → ∀ j < 8, let a := (f.slot + BitVec.ofNat 64 j).toNat
      ¬ Pid1BssAddress a → ∀ b, Control.gateByte e.before a = some b → KernelFrame.HandlerRead e.before ans a b) :
    Control.scrubContext e.after = Control.scrubContext e.before ∧ (SlotSaved e.before f → SlotSaved e.after f) := by
  apply childStepParentFrame_of_reply f inv mi pk noKvm step shown idle
  · rintro (run | retry)
    · exact readonly (.inl run)
    · exact readonly (.inr (.inl retry))
  · intro ans decision j bound
    dsimp only
    intro outside b read
    exact KernelFrame.peer_reply_readable inv mi pk (decision ▸ step) shown read
      (fun cleanup => readonly (.inr (.inr ⟨⟨ans, decision⟩, cleanup⟩)) j bound b read) (handlers ans decision j bound outside b read)

/-- The archived parent/file/peer disjointness supplies the read-only case for the
arbitrary saved word. Remaining native handlers need only preserve its readable,
non-BSS bytes. -/
theorem childStepParentFrame_of_isolation {h w} {e : Edge} {ctx} (f : CallFrame)
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (pk : PrefixData e.before.external) (noKvm : NoKvmDevice e.before.external)
    (isolated : KernelFrame.ParentIsolation e.before.external)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (shown : Control.scrubContext e.before = some ctx) (idle : parentInstruction e = none)
    (handlers : ∀ ans, e.decision = .reply ans → ∀ j < 8, let a := (f.slot + BitVec.ofNat 64 j).toNat
      ¬ Pid1BssAddress a → ∀ b, Control.gateByte e.before a = some b →
        KernelFrame.HandlerReadOn [0,1,2,9,19,20,59,231,302] e.before ans a b) :
    Control.scrubContext e.after = Control.scrubContext e.before ∧ (SlotSaved e.before f → SlotSaved e.after f) :=
  childStepParentFrame_of_handlers f inv mi pk noKvm step shown idle
    (fun _ _ _ _ _ => isolated.readonly _)
    (fun a eq j bound outside b read => KernelFrame.HandlerRead.of_remaining inv mi read (handlers a eq j bound outside b read))

end ProvableZdr.Gate.Proof
