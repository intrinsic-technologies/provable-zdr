import ProvableZdr.Gate.Proof.EngineProjection.Output
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorHandler
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule
import ProvableZdr.Gate.Proof.Machine.Extra.ChildNetwork
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The output pipe of a live engine across these two states. -/
def WriterAt (s u : KernelState) : Prop :=
  ∀ {tid n p t v}, EngineAt s tid → EngineAt u tid →
    s.external.task? tid = some t → t.exitWork = none →
    u.external.task? tid = some v → v.exitWork = none →
    n ∈ [1,2] → WriterRow s tid n p → WriterRow u tid n p

theorem writer_tables {s u : KernelState} {tid n p t v}
    (before : s.external.task? tid = some t) (after_ : u.external.task? tid = some v)
    (table : v.fileTable = t.fileTable) (tables : u.external.fileTables = s.external.fileTables)
    (opened : u.external.openFiles = s.external.openFiles) (old : WriterRow s tid n p) :
    WriterRow u tid n p := by
  simpa only [WriterRow, descriptorFile?, before, after_, Option.bind_eq_bind, Option.bind_some, table,
    KernelData.fileTable?, tables, opened] using old

private theorem fileTable_of_kept {k u : KernelData} {tid t v} (kept : ChildKept k u)
    (before : k.task? tid = some t) (after_ : u.task? tid = some v) :
    v.fileTable = t.fileTable := by
  obtain ⟨old, was, row⟩ := kept.tasks tid v after_
  cases Option.some.inj (was.symm.trans before)
  exact row.2.1

theorem writer_run {s u : KernelState} {inputs es} (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) : WriterAt s u := by
  intro tid n p t v _ _ before _ after_ _ _ old
  have frames := Pid1Cases.run_frame mi step
  refine writer_tables before after_ ?_ frames.tables frames.opened old
  rcases (KernelFrame.run mi step).tasks with kept | ⟨actor,mid,caller,entry,_,kept,found,eq⟩
  · exact fileTable_of_kept kept before after_
  · rw [eq, task?_setTask] at after_
    split at after_ <;> rename_i h
    · subst actor
      cases after_
      exact fileTable_of_kept (v := caller) kept before found
    · exact fileTable_of_kept kept before after_

theorem writer_schedule {s u : KernelState} {who es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule who) = .next u es) : WriterAt s u := by
  intro tid n p t v _ _ before _ after_ _ _ old
  have frame := KernelFrame.schedule mi step
  exact writer_tables before after_ (fileTable_of_kept frame.tasks before after_)
    frame.rows.tables frame.rows.opened old

theorem writer_network {s u : KernelState} {socket event es}
    (step : Engine.step P s (.network socket event) = .next u es) : WriterAt s u := by
  intro tid n p t v _ _ _ _ _ _ _ old
  obtain ⟨f, found, pipe⟩ := old
  have peer := Extra.ChildTrack.PeerView.network step tid
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨task,ht,table,tab,entry,slot,opened⟩ := found
  exact ⟨f, by
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
    exact ⟨task,peer.task.trans ht,table,(peer.table _).trans tab,entry,slot,
      peer.pipe _ _ _ opened pipe⟩, pipe⟩

/-- If an open description survives, its pipe identity is unchanged. -/
def PipeTargets (k u : KernelData) : Prop :=
  ∀ {id f g p}, k.openFiles.openFiles.get? id = some f → f.target = .pipe p →
    u.openFiles.openFiles.get? id = some g → g.target = .pipe p

theorem pipeTargets_of_filesKept {k u : KernelData} (files : FilesKept k u) : PipeTargets k u := by
  intro id f g p was pipe now
  obtain ⟨old, before, _, target⟩ := files.opened id g now
  cases Option.some.inj (before.symm.trans was)
  rw [pipe] at target
  exact target.eq ⟨nofun, nofun, nofun⟩

theorem writer_of_entries {s u : KernelState} {tid n p}
    (entries : ∀ e, KernelFrame.ResolvedEntry s.external tid n e →
      KernelFrame.ResolvedEntry u.external tid n e)
    (targets : PipeTargets s.external u.external) (old : WriterRow s tid n p) : WriterRow u tid n p := by
  obtain ⟨f, fd, pipe⟩ := old
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at fd
  obtain ⟨t, before, tab, table, e, slot, opened⟩ := fd
  obtain ⟨v, tab', g, after_, table', slot', now⟩ := entries e ⟨t, tab, f, before, table, slot, opened⟩
  refine ⟨g, ?_, targets opened pipe now⟩
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
  exact ⟨v, after_, tab', table', e, slot', now⟩

theorem writer_resume {s u : KernelState} {who answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume who answers) = .next u es) : WriterAt s u := by
  have files := (KernelFrame.resume mi step).files
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  intro tid n p t v _ image _ _ found alive small old
  have live : ∀ work, v.phase ≠ .exiting work := by
    intro work eq
    simp [Task.exitWork, eq] at alive
  rcases KernelFrame.engine_descriptor_retry mi ran tid v image.1 found live image.2 with
    ⟨_, entries⟩ | ⟨bad, _⟩
  · exact writer_of_entries (entries n (List.mem_cons_of_mem 0 small)) (pipeTargets_of_filesKept files) old
  · exact bad.elim

theorem writerStep_of_reply_resume
    (reply : ∀ {h s w u es answers}, Invariant installed h s w → SourceFacts h s →
      Engine.step P s (.reply answers) = .next u es → WriterAt s u)
    (resume : ∀ {h s w u es who answers}, Invariant installed h s w → SourceFacts h s →
      Engine.step P s (.resume who answers) = .next u es → WriterAt s u) :
    WriterStep := by
  intro h s w d u es tid n p t v inv src step
  cases d with
  | run inputs => exact writer_run src.machine step
  | reply answers => exact reply inv src step
  | resume who answers => exact resume inv src step
  | schedule who => exact writer_schedule src.machine step
  | network socket event => exact writer_network step
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers src.machine.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := src.machine.procs
    rw [reapExternal_rejected facts.parents src.machine.pid1.pid1Process] at step
    contradiction

end ProvableZdr.Gate.Proof.EngineProjectionCases
