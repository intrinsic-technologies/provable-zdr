import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Engine
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/- The machine-specific obligations at a session-only reply.  The generic
   assembler below supplies the endpoint fields that follow from the stable
   wire projections and monitor validity. -/
structure SessionStepFacts (h : List Edge) (w : Cursor) (e : Edge) : Prop where
  edge : EdgeFacts installed e
  count : ((h ++ [e]).filter (fun x =>
    x.call.any (fun c => c.nr == 41 && c.result.any (· ≥ 0)))).length ≤ 2
  overflow : OverflowCleanup installed (h ++ [e]) e.after
  /- The deadline-ordering edge field is independent of target cleanup facts. -/
  afterOverflow : OverflowSeen h → AfterOverflow installed e
  refined : Refinement installed (h ++ [e]) e.after w

/-- An accepted file-result edge that changes only the session projection of
    the monitor.  The edge may change `valid` or `fileBytes`; every other
    monitor field named here is stable.  Machine cuts and process facts that
    depend on the concrete reply remain in `SessionStepFacts`. -/
theorem SessionStepEffect {h s w d u es}
    (inv : Invariant installed h s w)
    (mi : MachineInv s)
    (machineInv_step : Invariant installed h s w → MachineInv s →
      Engine.step P s d = .next u es → MachineInv u)
    (step : Engine.step P s d = .next u es)
    (output : es.filterMap installed.vsock.output = [])
    (nsm : installed.nsm.observe (Edge.mk s d u es) = ([],[]))
    (sources : rxAt installed (h ++ [Edge.mk s d u es]) = rxAt installed h)
    (sockets : socketHistory installed (history (h ++ [Edge.mk s d u es])) =
      socketHistory installed (history h))
    (attempts : (monAt installed (h ++ [Edge.mk s d u es])).attempts =
      (monAt installed h).attempts)
    (active : (monAt installed (h ++ [Edge.mk s d u es])).active =
      (monAt installed h).active)
    (truncateAttempted : (monAt installed (h ++ [Edge.mk s d u es])).truncateAttempted =
      (monAt installed h).truncateAttempted)
    (valid : (monAt installed (h ++ [Edge.mk s d u es])).valid = true)
    (sendPending : SendPendingCut installed (h ++ [Edge.mk s d u es]))
    (cut_arrival : CutArrival h s d u es w)
    (facts : SessionStepFacts h w (Edge.mk s d u es))
    (sync : planned installed (h ++ [⟨s,d,u,es⟩]) w = planned installed h w →
      Pid1Entries.Reply.SendSync installed h w ⟨s,d,u,es⟩ w) :
    Effect installed h w (Edge.mk s d u es) w := by
  let e := Edge.mk s d u es
  have target : MachineInv u := machineInv_step inv mi step
  have cuts : MachineCuts installed (h ++ [e]) u w :=
    cut_arrival inv.endpoint.memory
  have pid1 := target.pid1
  have vsock : vsockOut installed.vsock (history (h ++ [e])) =
      vsockOut installed.vsock (history h) := by
    simp [vsockOut, e, output]
  have fs : framesAt installed (h ++ [e]) = framesAt installed h := by
    exact congrArg (fun out => records (channels out).session) vsock
  have raw : rawAt installed (h ++ [e]) = rawAt installed h := by
    exact congrArg (fun ops => (channels ops).session) vsock
  have channel : ChannelFacts installed (h ++ [e]) := by
    refine ⟨facts.count, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sockets]
      exact inv.endpoint.channels.sockets
    · rw [vsock]
      exact inv.endpoint.channels.channel
    · rw [vsock]
      exact inv.endpoint.channels.connects
    · rw [vsock]
      exact inv.endpoint.channels.heartbeat
    · intro connected
      rw [vsock] at connected ⊢
      exact inv.endpoint.channels.echo connected
  have same : SameSources (rxAt installed h) (rxAt installed (h ++ [e])) := by
    change (rxAt installed (h ++ [e])).frames = (rxAt installed h).frames ∧
      (rxAt installed (h ++ [e])).draws = (rxAt installed h).draws ∧
      (rxAt installed (h ++ [e])).nsm = (rxAt installed h).nsm
    rw [sources]
    exact ⟨rfl, rfl, rfl⟩
  have sourceExtend : SourcesExtend (rxAt installed h) (rxAt installed (h ++ [e])) :=
    same.extend
  have tail : TailSource installed (h ++ [e]) w.tail :=
    tailSource_quiet inv.endpoint.tail fs raw
  have monitor : (monAt installed (h ++ [e])).valid = true := valid
  have nsmOk : NSMRequestsOk installed (history (h ++ [e]))
      (rxAt installed (h ++ [e])) :=
    same_nsm same (congrArg Prod.fst nsm) inv.endpoint.nsm
  have bytes : (rawAt installed (h ++ [e])).toList <+:
      (planned installed (h ++ [e]) w).flatMap (fun f => f.encode.toList) := by
    unfold planned
    rw [raw, fs]
    exact inv.endpoint.bytes
  have plan : planned installed (h ++ [e]) w = planned installed h w := by
    simp only [planned, fs]
  have wire : WireDelta (rxAt installed (h ++ [e]))
      (planned installed h w) w (planned installed (h ++ [e]) w) w := by
    unfold planned
    rw [fs]
    exact .keep rfl rfl
  exact ⟨facts.edge,
    ⟨cuts, tail, channel, monitor, bytes, nsmOk, facts.edge.after,
      facts.overflow, facts.refined, pid1.pid1Quiet, pid1.pid1Process, pid1.noKvm⟩,
    sourceExtend, facts.afterOverflow, wire,
    inv.index_of_sync wire (sync plan)⟩

end ProvableZdr.Gate.Proof
