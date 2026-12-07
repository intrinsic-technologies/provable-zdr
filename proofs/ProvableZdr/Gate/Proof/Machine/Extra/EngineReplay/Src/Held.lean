import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketClose
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketCreate
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketExec
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketExit
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketOpen
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketPipe
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketProcess
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageStep
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.SocketCloseBeforeFork

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open KernelStop KernelStop.Pid1SocketFiles

/-- Every socket description has a PID 1 descriptor at the current source. -/
private def Pid1HoldsSocketsSrc : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → SocketsInPid1Table s

-- The reply cases of Pid1SocketFiles.step, below the global induction.
private theorem native {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (prior : Holds s.external) (files : usableFiles s.external)
    (sole : ∀ c : KernelData.PendingSyscall s.external pid1, Engine.syscallNumber c.entry.context = 3 → SoleAtClose s c)
    (c : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external (Engine.syscallNumber c.entry.context) (Engine.syscallArguments c.entry.context)
      answers (Engine.cpuInfo P) = .ok r) : Holds r.kernel := by
  let n := (Engine.syscallNumber c.entry.context).toNat
  have casesN : ∀ j ∈ childReplyNumbers,
      (j ∈ KernelFrame.descriptorMemoryCalls ∨ j ∈ [0,1,19,20] ∨ j ∈ [8,9,42,61,62,230]) ∨
      j = 2 ∨ j = 3 ∨ j = 33 ∨ j = 41 ∨ j = 57 ∨ j = 59 ∨ j = 158 ∨ j = 231 ∨ j = 293 := by decide
  rcases casesN n (KernelFrame.pending_census mi c) with ordinaryN | op | cl | du | sk | fk | ex | ar | gr | pp
  · exact ordinary inv mi prior c ordinaryN ran
  · exact open_call prior mi ((show Engine.syscallNumber c.entry.context = 2 from BitVec.eq_of_toNat_eq op) ▸ ran)
  · have nr : Engine.syscallNumber c.entry.context = 3 := BitVec.eq_of_toNat_eq cl
    exact close prior mi files c (by rintro rfl; exact sole c nr) (nr ▸ ran)
  · exact dup prior mi c (BitVec.eq_of_toNat_eq du) ran
  · have nr : Engine.syscallNumber c.entry.context = 41 := BitVec.eq_of_toNat_eq sk
    exact socket mi prior c nr (nr ▸ ran)
  · exact fork prior mi c (BitVec.eq_of_toNat_eq fk) ran
  · exact exec prior mi c (BitVec.eq_of_toNat_eq ex) ran
  · exact arch prior mi c (BitVec.eq_of_toNat_eq ar) ran
  · exact group prior mi c (BitVec.eq_of_toNat_eq gr) ran
  · exact pipe prior mi.pid1.noKvm ((show Engine.syscallNumber c.entry.context = 293 from BitVec.eq_of_toNat_eq pp) ▸ ran)

private theorem socketStep {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (prior : Holds s.external)
    (sole : ∀ c : KernelData.PendingSyscall s.external pid1, Engine.syscallNumber c.entry.context = 3 → SoleAtClose s c)
    (edge : Engine.step P s d = .next u es) : Holds u.external := by
  apply step_of_reply prior src.machine target edge
  rintro answers rfl
  cases KernelFrame.reply src.machine edge with
  | exit r cur row ph raw done_ frame _ _ _ _ noRestore =>
    exact completed (exit prior src.machine cur row ph raw)
      (frame.ready (Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions)) noRestore.1 done_
  | start _ row ph => exact (src.extra.prefixRest.noStarting _ _ _ _ row ph).elim
  | syscall c r _ raw done_ _ _ ready noRestore =>
    exact completed (native inv src.machine prior src.extra.stop.files sole c raw) ready noRestore done_

private theorem soleAtClose
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stored : AttemptPriorForksFail h → BootStorage s.external)
    (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 3) : SoleAtClose s call := by
  intro id f sid fd old tag unique
  have nf := Sub.ChildReadEnds.lastSocketCloseBeforeFork_of_source inv src call nr id f sid fd old tag unique
  have single := stored nf
  obtain ⟨_,actor,_⟩ := pendingSyscall_lookup call
  have tableAt := fd
  simp only [slot,actor,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at tableAt
  obtain ⟨table,hit,_⟩ := tableAt
  have taskId := single _ _ hit
  have domain := inv.endpoint.refined.lifetime.domain
  rw [noChild_before_fork nf] at domain
  exact scan call domain (fun key table was => (single _ table was).trans taskId.symm)
    id f sid fd old tag unique

/-- Before the first successful fork, retain the boot storage facts alongside socket ownership.
At a last-descriptor close, use the source archive at that very edge. -/
theorem pid1HoldsSocketsSrc : Pid1HoldsSocketsSrc := by
  intro h s w inv src
  let R := fun (pre : List Edge) (state : KernelState) => Holds state.external ∧
    (AttemptPriorForksFail pre → BootStorage state.external)
  suffices all : ∀ {pre state}, Reached installed pre state →
      ∀ {v}, Invariant installed pre state v → SourceFacts pre state → R pre state from
    (all inv.reached inv src).1
  intro hist state reached
  induction reached with
  | boot _ loaded => exact fun _ _ => ⟨Pid1SocketFiles.boot loaded, fun _ => BootStorage.boot loaded⟩
  | @snoc pre s d u es _ accepted ih =>
    intro v next dst
    let edge : Edge := ⟨s,d,u,es⟩
    obtain ⟨p, before⟩ := next.prefix pre.length edge (by simp [edge])
    have prior : Invariant installed pre s p := by simpa [edge] using before
    have source := Sub.Kept.src_prefix (pre := pre) (e := edge) (tail := []) dst rfl
    obtain ⟨sockets, storage⟩ := ih prior source
    exact ⟨socketStep prior source dst.machine sockets (soleAtClose prior source storage) accepted,
      BootStorage.step prior source.machine source.extra.prefixRest.noStarting next storage accepted⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
