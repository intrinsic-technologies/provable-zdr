import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedReserved

/-! # Two setup facts at the child's accepted exec

`Src.seedFilesOf` builds `SeedFiles` from the launch and these two joint facts. Neither the launch
nor the seed window carries them. `ChildTrack.Birth` records the input pipe's single chunk at the
fork, and the setup window and the exec keep that row. `SetupTable` and `ExecStdio` record the
installed descriptors and not the reserved slots. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- At the accepted exec the joint input pipe holds at most one chunk. True because PID 1 queues
the whole request with one scalar write into the fresh pipe (`Pid1Prov.forkInput_write_of_table`:
the row becomes `{}.push (lines req)`), the input close, the clock reply and call-free edges keep
every pipe up to the fork (`Pid1Prov.pipeObservations_along`), and the setup window and the exec
keep the row (`SeedInput.inputThroughSetup`, `SeedInput.pipeRowAcrossExec`). `FilledAtFork` and
`Birth` carry the single chunk across the fork. -/
def SeedInputChunk : Prop :=
  ∀ {h s w answers u es tid i q source}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s (.reply answers) = .next u es → executed ⟨s,.reply answers,u,es⟩ tid = true →
    (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
    q.child = some tid → q.pipes[0]? = some source →
    ∀ p, u.external.pipe? source = some p → p.buffers.length ≤ 1

/-- At the accepted exec the child's descriptor table reserves no slot below the descriptor
limit. True because the fork copies PID 1's table with `FileTable.copy`, which clears `reserved`;
the setup calls (`dup2`, `setresgid`, `setresuid`, `prlimit64`) install
or keep descriptors and never reserve one; and the exec keeps the child's unshared table up to
`closeOnExec`, which keeps `reserved`. `SetupTable` and `ExecStdio` describe the installed
descriptors only. -/
def SeedNoReserved : Prop :=
  ∀ {h s w answers u es tid}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s (.reply answers) = .next u es → executed ⟨s,.reply answers,u,es⟩ tid = true →
    ∀ {t table}, u.external.task? tid = some t → u.external.fileTable? t.fileTable = some table →
      ∀ n < Llama2c.nofileLimit, table.reserved.contains n = false

/-- `SeedInputChunk`: the child's `Birth` records at most one buffer in the input queue
(`Sub.ChildSetup.inputWrite_reply_row`: the one scalar write leaves `{}.push (lines req)`; the
input close and the fork keep the row). From the fork to the exec the setup window and the commit
keep the row, as in `SeedInput.inputAtExec` (`inputThroughSetup`, `pipeRowAcrossExec`). -/
theorem seedInputChunk : SeedInputChunk := by
  intro h s w answers u es tid i q source inv src step hit active record _ first row found
  obtain ⟨pre,f,tail,p,cut,birth,live,walk,stdin,_,_⟩ :=
    ChildTrack.channels_at_exec inv src.machine src.extra.childTrack hit step
  have endAt : (pre ++ [f]) ++ tail = h := by simp [cut]
  obtain ⟨q',⟨act,rec⟩,_,input,_⟩ :=
    SeedInput.trackedPipesWindow birth tail.length tail rfl (endAt ▸ inv) live
  rw [endAt] at act rec
  cases Option.some.inj (act.symm.trans active)
  cases Option.some.inj (rec.symm.trans record)
  cases Option.some.inj (input.symm.trans first)
  obtain ⟨call,_,nr,other,_⟩ := ChildTrack.pending_at_exec src.machine hit
  have kept := SeedInput.inputThroughSetup (id := p.input) inv src other cut live walk
    (Sub.ExecIsolation.OutsideFrame.pending_inside src.machine other call nr)
  have across := SeedInput.pipeRowAcrossExec src.machine walk.last hit step stdin rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,born,atFork,small⟩ := birth
  have atS : s.external.pipe? p.input = some row := across.symm.trans found
  cases Option.some.inj ((kept.1 row atS).symm.trans atFork)
  exact small

/-- `SeedNoReserved` (`SeedReserved.noReserved`): the fork gives the child `FileTable.copy` of
PID 1's table, which sets `reserved := {}`; along the setup window (`SeedInput.inputThroughSetup`'s
walk) the child's calls 33, 117, 119, 302 and a refused 59 never reserve a slot, PID 1's calls 3,
62, 230 and 61 erase a descriptor or keep the tables, and the child keeps its table; the exec
installs `FileTable.closeOnExec` of that table, which keeps `reserved`. -/
theorem seedNoReserved : SeedNoReserved := by
  intro _ _ _ _ _ _ _ inv src step hit _ _ row tab n _
  exact SeedReserved.noReserved inv src step hit row tab n

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
