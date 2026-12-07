import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedParent
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResume

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Handlers.Walk Sub.CatalogFrames Sub.KfFields SinkResume
open SinkRead (from_run)

set_option maxHeartbeats 4000000 in
private theorem interruptWriteKeeps {file written} {ctx last : Context} {out : Outcome}
    (ran : (Pipe.interruptWrite file written).run ctx = .ok (out,last)) : PipesEq ctx.kernel last.kernel := by
  unfold Pipe.interruptWrite at ran
  obtain ⟨_,_,_,_,rest⟩ := SinkResumeRead.getPipe_bind ran
  dsimp only at rest
  obtain ⟨_,mid,got,body⟩ := run_bind_ok rest
  obtain ⟨same,_⟩ := SinkRead.pipeOf_run got
  rw [same] at body
  exact from_run (R := PipesEq) (by repeat' hwalk) body

set_option maxHeartbeats 8000000 in
theorem parentResume {h : List Edge} {s u : KernelState} {v answers es sink}
    (src : SourceFacts h s) (after : Invariant installed (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u v)
    (other : NoSinkWrite ⟨s,.resume pid1 answers,u,es⟩ sink)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) (old : EmptyAt s.external sink) :
    EmptyAt u.external sink := by
  have mi := src.machine
  have stop := src.extra.stop
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨r, ran, kernel⟩ := Contracts.Sink.resume_run_result step
  obtain ⟨g, m, task, entry, wait, pre, post, postPipes, found, phase, trace, same, gpipes⟩ :=
    trace_pipes ready mi.sockets (fun t e w => facts.waits pid1 t e w) ran
  have gate := facts.waits pid1 task entry wait found phase
  have pargs := stop.pid1WaitArgs found phase
  have callEq : (Edge.mk s (.resume pid1 answers) u es).call = some ⟨pid1,
      (Engine.syscallNumber entry.context).toNat, Engine.syscallArguments entry.context,
      (Contracts.Attempt.callValue u pid1).map BitVec.toInt⟩ := by
    unfold Edge.call
    simp only [found, phase, Option.bind_eq_bind, Option.bind_some]
    first
      | rfl
      | simp [Contracts.Attempt.callValue]
  have nrIn := parentNumber after callEq rfl
  have fileOf : ∀ c, (Edge.mk s (.resume pid1 answers) u es).callFile c =
      wait.references.head?.bind (fun h => s.external.openFiles.openFiles.get? h) := by
    intro c
    simp only [Edge.callFile, found, Task.heldWait, phase, Option.bind_eq_bind, Option.bind_some]
  have readyG : Files.DeliveryReady g := (Handled.of_quiet pre).ready ready
  have foundG : g.task? pid1 = some task := by
    simp only [KernelData.task?, pre.tasks]; exact found
  obtain @⟨body, cx, mid, out, committed, es', chosen, start, bran, recorded, released⟩ := trace
  have readyCx : Files.DeliveryReady cx.kernel := by
    rw [start]; exact started_ready foundG readyG
  have cxPipes : cx.kernel.pipes = s.external.pipes := by rw [start]; exact gpipes
  have cxFiles : cx.kernel.openFiles = s.external.openFiles := by rw [start]; exact same.openFiles
  have lift (held : EmptyAt cx.kernel sink → EmptyAt mid.kernel sink) : EmptyAt u.external sink := by
    have recPipes : committed.pipes = mid.kernel.pipes := by cases recorded <;> rfl
    have bodyKept := held (KeepsUnused.ofEq cxPipes sink old)
    rw [kernel]
    have sub := SinkRelease.releaseOpenFilesChecked released
    intro p found
    have atM : m.pipe? sink = some p := (rowOfTables postPipes sink).symm.trans found
    have prior : committed.pipe? sink = some p := sub sink p atM
    exact bodyKept p ((rowOfTables recPipes sink).symm.trans prior)
  cases wait with
  | pause =>
    exact KeepsUnused.ofEq (Quiet.Retry.keptDescriptions step mi.pid1.noKvm
      (.inl (by simp only [Quiet.edgeFootprint, found, Option.bind_some, Task.heldWait, phase]; rfl))).1 sink old
  | sleep _ =>
    exact KeepsUnused.ofEq (Quiet.Retry.keptDescriptions step mi.pid1.noKvm
      (.inl (by simp only [Quiet.edgeFootprint, found, Option.bind_some, Task.heldWait, phase]; rfl))).1 sink old
  | child _ _ _ =>
    exact KeepsUnused.ofEq (Quiet.Retry.keptDescriptions step mi.pid1.noKvm
      (.inl (by simp only [Quiet.edgeFootprint, found, Option.bind_some, Task.heldWait, phase]; rfl))).1 sink old
  | pipeWritev f bs n d =>
    exfalso
    have nr : Engine.syscallNumber entry.context = 20 := pargs
    rw [nr] at nrIn
    have bad : BitVec.toNat (20 : BitVec 64) ∈ ([0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] : List Nat) :=
      nrIn
    revert bad
    decide
  | pipeWrite f b n d =>
    have nr : Engine.syscallNumber entry.context = 1 := pargs
    cases chosen with
    | interrupt eq =>
      cases eq
      exact lift (KeepsUnused.ofEq (interruptWriteKeeps bran) sink)
    | signal eq => cases eq
    | retry eq =>
      cases eq
      unfold Pipe.resumeWrite at bran
      obtain ⟨opened,id,look,target,pass⟩ := SinkResumeRead.getPipe_bind bran
      have ne : sink ≠ id := by
        rintro rfl
        apply other _ opened callEq rfl (by change (Engine.syscallNumber entry.context).toNat = 1; rw [nr]; rfl) _ target
        rw [fileOf]
        simp only [Wait.references,List.head?_cons,Option.bind_some]
        rw [← cxFiles]
        exact look
      have kept := writePassOther readyCx pass sink ne
      change mid.kernel.pipe? sink = cx.kernel.pipe? sink at kept
      exact lift fun before p found => before p (kept.symm.trans found)
  | pipeRead f b n =>
    cases chosen with
    | interrupt eq =>
      cases eq
      exact lift (KeepsUnused.ofEq (SinkResumeRead.interruptRead_pipes bran) sink)
    | signal eq => cases eq
    | retry eq =>
      cases eq
      unfold Pipe.resumeRead at bran
      obtain ⟨_,_,_,_,pass⟩ := SinkResumeRead.getPipe_bind bran
      exact lift (readPass pass sink)
  | pipeReadv => exact pargs.elim
  | socket sw =>
    cases sw with
    | vsock vw =>
      cases vw with
      | connect file =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact lift ((KeepsUnused.ofEq (SinkResumeVsock.pe_resumeConnect _ _ bran)) sink)
      | send it =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact lift ((KeepsUnused.ofEq (SinkResumeVsock.resumeTransfer _ _ _ readyCx bran).2) sink)
      | receive it =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact lift ((KeepsUnused.ofEq (SinkResumeVsock.resumeTransfer _ _ _ readyCx bran).2) sink)
  | _ => exact gate.elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedRows
