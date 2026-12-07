import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReplySync
import ProvableZdr.Gate.Proof.Composition
import LinuxUserProofs.Process.StdioReplay
import LinuxUserProofs.Process.VsockDecisions

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/-- The joint and isolated child see the same ordinary descriptors, including
the shared description at 1/2. The parent reader never supplies a child fd. -/
def PairedDescriptors (c : Child) (k : KernelData) := ∀ parent reader input output fd entry f,
  c.descriptors.descriptors.get? fd = some entry → k.openFiles.openFiles.get? entry.openFileId = some f →
  ∀ machine ∈ [k, c.kernel k parent reader input output],
    machine.currentFileTable? = some c.descriptors ∧ machine.currentSpace? = some c.space ∧
    machine.openFiles.openFiles.get? entry.openFileId = some f

theorem pairedDescriptors (c : Child) (k : KernelData) (owns : c.At k) : PairedDescriptors c k := by
  intro parent reader input output fd entry f table opened
  exact c.stdioLookups owns parent reader input output table opened

def EngineAt (s : KernelState) (tid : Tid) : Prop := tid ≠ pid1 ∧
  ((s.external.task? tid).bind (fun t => s.external.space? t.space)).bind (·.executable) = some 4

/-- Instruction entry is handled by the upstream two-process frame. The remaining
instruction/syscall/exit cases supply their projected event and driver-log frame. -/
inductive ChildFrame (e : Edge) : Prop
  | enter {tid} (caller : KernelData.UserExecution e.before.external tid) :
      tid ≠ pid1 → Engine.enterSyscall e.before caller = .next e.after e.events → ChildFrame e
  | other : e.events.filterMap installed.vsock.output = [] →
      e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests → ChildFrame e

theorem ChildFrame.isolated {e : Edge} (frame : ChildFrame e) :
    e.events.filterMap installed.vsock.output = [] ∧
      e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
  cases frame with
  | other out log => exact ⟨out,log⟩
  | enter caller different step =>
    obtain ⟨t, next, _, eq⟩ := LinuxUserProofs.TwoProcessFrame.enterSyscall_frame different caller
    obtain ⟨et, ev⟩ := Step.Result.next.inj (step.symm.trans next)
    exact ⟨by rw [ev]; rfl, by have frameLog := congrArg (fun u : KernelState => u.external.drivers.nsmRequests) eq; exact et ▸ frameLog⟩

theorem nsm_silent {e : Edge} (same : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    installed.nsm.observe e = ([],[]) := by
  simp [installed, nsmAPI, same, guard, bind, Option.bind, failure, Alternative.failure]

/-- Trace algebra needs only the three gate input projections. Engine stdout and
exit events can continue to accumulate on the very same edges. -/
theorem quiet_sources {m : Model} {h : List Edge} {e : Edge} (child : ∀ c, e.call = some c → c.tid ≠ pid1)
    (nsm : (m.nsm.observe e).2 = []) :
    let a := rxAt m h
    let b := rxAt m (h ++ [e])
    b.frames = a.frames ∧ b.draws = a.draws ∧ b.nsm = a.nsm := by
  cases call : e.call with
  | none => simp [rxAt, received, call, nsm, List.filterMap_append]
  | some c => simp [rxAt, received, call, child c call, nsm, guard, bind, Option.bind, failure, Alternative.failure]

def SameSources (a b : Received) : Prop := b.frames = a.frames ∧ b.draws = a.draws ∧ b.nsm = a.nsm

theorem SameSources.extend {a b} (same : SameSources a b) : SourcesExtend a b := by
  cases a; cases b
  obtain ⟨rfl,rfl,rfl⟩ := same
  exact ⟨fun _ h => h, fun _ h => h⟩

theorem same_nsm {a b : Received} {h e} (same : SameSources a b)
    (empty : (installed.nsm.observe e).1 = [])
    (old : NSMRequestsOk installed (history h) a) : NSMRequestsOk installed (history (h ++ [e])) b := by
  cases a; cases b
  obtain ⟨rfl,rfl,rfl⟩ := same
  simpa [NSMRequestsOk, nsmRequests, empty, sk, challenge] using old

/-- These are the remaining facts about the reached engine, including its allowed
syscalls and agreement with the request monitor at a joint edge. The child supplies
no frame authorization, crypto witness, or invariant for a decision suffix. -/
structure ChildFacts (h : List Edge) (w : Cursor) (e : Edge) : Prop where
  frame : ChildFrame e
  caller : ∀ c, e.call = some c → c.tid ≠ pid1
  edge : EdgeFacts installed e
  monitor : (monAt installed (h ++ [e])).valid = true
  cuts : MachineCuts installed (h ++ [e]) e.after w
  cleanup : OverflowCleanup installed (h ++ [e]) e.after
  refined : Refinement installed (h ++ [e]) e.after w
  pid1Quiet : Cleanup.Pid1SignalsQuiet e.after.external
  pid1Process : Pid1ProcessFacts e.after.external
  noKvm : LinuxUserProofs.VM.NoKvm e.after.external

theorem child_effect {h s w d u es} (inv : Invariant installed h s w)
    (facts : ChildFacts h w ⟨s,d,u,es⟩) : Effect installed h w ⟨s,d,u,es⟩ w := by
  let e : Edge := ⟨s,d,u,es⟩
  change ChildFacts h w e at facts
  change Effect installed h w e w
  obtain ⟨silent, log⟩ := facts.frame.isolated
  have ns := nsm_silent log
  have inputs : SameSources (rxAt installed h) (rxAt installed (h ++ [e])) :=
    quiet_sources facts.caller (congrArg Prod.snd ns)
  have ops : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut, silent]
  have plannedEq : planned installed (h ++ [e]) w = planned installed h w := by
    unfold planned framesAt sessionFrames
    rw [ops]
  have noSocket (c : Call) (call : e.call = some c) : c.nr ≠ 41 := by
    intro hn
    exact facts.caller c call (((facts.edge.permitted c call).2.1 hn).1)
  have count := inv.endpoint.channels.count
  have hist : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
    cases hc : e.call with
    | none => simp [socketHistory, List.foldl_append, hc, silent, Id.run] <;> rfl
    | some c => simp [socketHistory, List.foldl_append, hc, noSocket c hc, facts.caller c hc, silent, Id.run] <;> rfl
  have channel : ChannelFacts installed (h ++ [e]) := by
    refine ⟨?_, hist ▸ inv.endpoint.channels.sockets, ?_, ?_, ?_, ?_⟩
    · cases hc : e.call with
      | none => simpa [List.filter_append, hc] using count
      | some c => simpa [List.filter_append, hc, noSocket c hc] using count
    all_goals rw [ops]
    · exact inv.endpoint.channels.channel
    · exact inv.endpoint.channels.connects
    · exact inv.endpoint.channels.heartbeat
    · exact inv.endpoint.channels.echo
  have raw : rawAt installed (h ++ [e]) = rawAt installed h := congrArg (fun o => (channels o).session) ops
  have fs := congrArg records raw
  refine ⟨facts.edge, ⟨facts.cuts,tailSource_quiet inv.endpoint.tail fs raw,channel,facts.monitor,?_,same_nsm inputs (congrArg Prod.fst ns)
    inv.endpoint.nsm, facts.edge.after, facts.cleanup, facts.refined, facts.pid1Quiet, facts.pid1Process, facts.noKvm⟩, inputs.extend, ?_, ?_,
    inv.index_of_keep plannedEq (.noSent plannedEq (.of_tid facts.caller))⟩
  · unfold rawAt
    rw [ops, plannedEq]
    exact inv.endpoint.bytes
  · intro _
    refine ⟨?_, fun c hc parent => (facts.caller c hc parent).elim, by simp [silent]⟩
    intro c hc fork
    have permitted := (facts.edge.permitted c hc).1
    simp only [ite_eq_right (facts.caller c hc)] at permitted
    rw [fork] at permitted
    split at permitted
    · exact (by decide : 57 ∉ Llama2c.allowedNumbers) permitted
    · exact (by decide : 57 ∉ ([1,33,34,59,117,119,231,302] : List Nat)) permitted
  · rw [plannedEq]
    exact .keep rfl rfl

end ProvableZdr.Gate.Proof
