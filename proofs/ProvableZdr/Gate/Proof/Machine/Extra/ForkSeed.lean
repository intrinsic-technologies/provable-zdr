import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Machine.Extra.ForkMonitor
import ProvableZdr.Gate.Proof.Machine.Extra.ForkStack
import ProvableZdr.Gate.Contracts.Launch.ForkCallOrigin

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

abbrev MonitorAtFork (h : List Edge) (p : AttemptChannels) : Prop :=
  ∃ q keys j k r,
  (monAt installed h).active = some p.attempt ∧ (monAt installed h).attempts[p.attempt]? = some q ∧
  (monAt installed h).session.phase = .forking keys j k r ∧ q.t.isSome = true ∧ q.child = none ∧
  q.pipes[0]? = some p.input ∧ q.pipes[1]? = some p.output ∧ q.pipes[2]? = some p.status ∧
  ChildFds.ForkRequest h p.attempt p.request p.weights

abbrev DescriptorsAtFork (s : KernelState) (p : AttemptChannels) : Prop :=
  descriptorFile? s pid1 2 = some (Llama2c.pipeFile p.input 0) ∧
  descriptorFile? s pid1 5 = some (Llama2c.pipeFile p.output 1) ∧
  descriptorFile? s pid1 p.statusFd = some (Llama2c.pipeFile p.status 1) ∧
  taskBytes s pid1 0x451094 (leBytes 4 p.statusFd) ∧
  p.input ≠ p.output ∧ p.status ≠ p.input ∧ p.status ≠ p.output

abbrev FilledAtFork (s : KernelState) (p : AttemptChannels) : Prop :=
  s.external.pipeHasWriter p.input = false ∧
  s.external.pipeHasReader p.output = true ∧ Llama2c.pipeBytes s p.input = (lines p.request).toList ∧
  Llama2c.pipeBytes s p.output = [] ∧ Llama2c.pipeBytes s p.status = [] ∧
  ∃ row, s.external.pipe? p.input = some row ∧ row.buffers.length ≤ 1

/-- Assemble the fork edge for the PID-1 preparation's single channel witness.
All four preparation projections are taken at the source pending syscall. -/
theorem born_of_reply {h s w u es answers} {tid : Tid} {p : AttemptChannels} {args} (inv : Invariant installed h s w)
    (mi : MachineInv s) (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (pending : PendingForkAt s) {call : KernelData.PendingSyscall s.external pid1}
    (ref : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (monitorChannels_at_fork : MonitorAtFork h p)
    (descriptorChannels_at_fork : DescriptorsAtFork s p)
    (filledChannels_at_fork : FilledAtFork s p)
    (rootCwd_at_fork : RootCwd s pid1)
    (fork_child_bytes : ∀ a n, (a,n) ∈ ([(0x4479c8,8),(0x451080,4),(0x45108c,4),(0x451094,4)] : List (Nat × Nat)) →
      ∀ j < n, taskByte u tid (a+j) = taskByte s pid1 (a+j)) :
    Birth h ⟨s,.reply answers,u,es⟩ tid p ∧ Holds rules tid p (.setup 0) u := by
  obtain ⟨q,keys,j,k,r,active,record,phase,clock,free,input,output,status,request⟩ := monitorChannels_at_fork
  have clear : outstandingChild h = none := by
    rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
    simp [Launch.activeChild,active,record,free]
  have copy := forkCopies_of_reply inv mi ref nr step observed
  have registered := at_fork inv mi ref nr step active record phase clock free input output status
    (Nat.zero_lt_of_lt copy.bounds.1) observed
  obtain ⟨fi,fo,fs,word,distinct⟩ := descriptorChannels_at_fork
  obtain ⟨closed,reader,linesReady,outputEmpty,statusEmpty,chunk⟩ := filledChannels_at_fork
  exact birth_of_fork clear ⟨args,observed⟩ ref nr copy pending (pending_fork_stack inv mi past machines call nr)
    fork_child_bytes registered request rootCwd_at_fork
    ⟨fi,fo,fs,word,distinct,closed,reader,linesReady,outputEmpty,statusEmpty,chunk⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
