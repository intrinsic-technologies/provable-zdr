import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecRead
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ReleasePipes
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecStdio
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteLayout

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs
open Extra.ChildTrack Sub.ExecIsolation

open scoped LinuxUserProofs.VM.FileTableOrder in
set_option maxHeartbeats 800000 in
/-- At the commit of the engine image, the surviving stdout description keeps the full
sink row across close-on-exec and release of the old descriptor table. -/
theorem sinkRowAcrossExec {s u : KernelState} {answers : List Answer} {es : List Event} {tid : Tid}
    {p : AttemptChannels} (mi : MachineInv s) (held : Holds rules tid p (.setup 3) s)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) (step : Engine.step P s (.reply answers) = .next u es)
    {f : OpenFile} (stdout : descriptorFile? u tid 1 = some f) (target : f.target = .pipe p.output) :
    u.external.pipe? p.output = s.external.pipe? p.output := by
  obtain ⟨ref, _, _, _, _⟩ := pending_at_exec mi hit
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup ref
  obtain ⟨call, r, ip, sp, pending, nr, run, out, done_⟩ :=
    KernelFrame.executed_handler mi step hit found
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨v, ⟨kPipes, kOpen, kTables⟩, same, holds⟩ := exec_read mi call nr run out
    (S := fun k => k.pipes = s.external.pipes ∧ k.openFiles = s.external.openFiles ∧
      k.fileTables = s.external.fileTables)
    ⟨rfl, rfl, rfl⟩ (fun held _ _ => by unfold StackGrowth.grow; split <;> exact held)
  have bPipes : v.built.pipes = s.external.pipes := holds.builtPipes.trans (holds.midPipes.trans kPipes)
  have mTables : v.mid.fileTables = s.external.fileTables := holds.midTables.trans kTables
  -- the completion keeps the descriptions and the pipes
  have result := KernelFrame.childExecveFilesFilters mi call nr run
  have after := KernelFrame.completion result.1.1.ready result.2 done_
  have opened : u.external.openFiles = r.kernel.openFiles := after.rows.opened
  have pipes := congrArg KernelData.pipes (after.stored result.1.1.rseq).fields
  change u.external.pipes = r.kernel.pipes at pipes
  -- The old descriptor table bounds the fresh table allocated by execve.
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs
    ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨setup, _, _, _, _⟩ := held.2 _ saved
  obtain ⟨task, tab, _, _, _, _, _, _, foundTask, table, _⟩ :=
    setup
  -- the new table, from which the release is seen
  obtain ⟨made, tables⟩ := holds.builtTables
  have freshRow : v.built.fileTable? v.fresh.fileTable = some made := by
    simp only [KernelData.fileTable?, tables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert_self]
  have other : v.fresh.fileTable ≠ (Rseq.scheduleRefresh v.task).fileTable := by
    rw [same]
    cases Option.some.inj (found.symm.trans foundTask)
    intro eq'
    have eq : v.fresh.fileTable = call.task.fileTable := eq'
    have below := Execs.table_below_fold v.mid call.task.fileTable tab
      (by simpa only [KernelData.fileTable?, mTables] using table)
    have fresh := holds.freshTable
    rw [← eq, fresh] at below
    omega
  have kept := release_pipes holds.free holds.sockets freshRow other holds.released
  unfold descriptorFile? at stdout
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at stdout
  obtain ⟨_,_,_,_,entry,_,file⟩ := stdout
  rw [opened] at file
  have row := kept.live file (pipe := p.output) target
  change u.external.pipes.get? p.output = s.external.pipes.get? p.output
  rw [pipes,row,bPipes]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
