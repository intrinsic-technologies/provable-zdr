import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SwitchBack
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkReader
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Exit

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM ProvableZdr.Gate.FrameProofs

/-- Of the engine's descriptors, only stdin could alias a status-zero pipe reader. -/
theorem releaseFilesOfStdin {s tid t work table reader file sink}
    (mi : MachineInv s) (image : EngineAt s tid)
    (found : s.external.task? tid = some t) (phase : t.phase = .exiting work)
    (wait : work.wait = none) (tab : s.external.fileTable? t.fileTable = some table)
    (opened : s.external.openFiles.openFiles.get? reader = some file)
    (pipe : file.target = .pipe sink) (status : file.status = 0)
    (stdin : descriptorFile? s tid 0 ≠ some file) :
    ChildReleaseFiles (VM.finishExitStage s.external tid work .notify) t table reader file sink := by
  apply releaseFiles mi image found tab opened pipe
  · simp [Task.heldWait,phase,wait]
  · rintro ⟨fd,entry⟩ member same
    have slot := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    change entry.openFileId = reader at same
    have desc : descriptorFile? s tid fd = some file := by
      simpa only [descriptorFile?,Option.bind_eq_bind,found,Option.bind_some,tab,
        show table.descriptors.get? fd = some entry from slot,same] using opened
    rcases mi.childFds.engine tid fd file image.1 image.2 desc with stdio | ⟨_,regular,_⟩
    · rcases stdio with ⟨rfl,_,_⟩ | ⟨_,write,_⟩
      · exact stdin desc
      · rw [status] at write; contradiction
    · rcases regular with reg | reg <;> rw [pipe] at reg <;> contradiction

theorem sinkReaderAtCurrent {h j w i q run joint t}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (found : j.external.task? run.tid = some t) :
    ∃ file, descriptorFile? j pid1 4 = some file ∧ file.target = .pipe run.sink ∧ file.status = 0 := by
  obtain ⟨k,f,_,⟨p,birth,output⟩,first,_,_,_,_,_,_,live⟩ :=
    Sub.ChildAssembly.aliveWindowPrefixWithBirth (suffix := []) (by decide) src
      (by simpa using inv) cur.1 rec.attempt cur.2.1 ⟨_,found⟩
  simp only [List.append_nil] at birth first live
  have sources {n : Nat} {e : Edge} (at_ : h[n]? = some e) : SourceFacts (h.take n) e.before := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
    have split := (List.take_append_drop n h).symm
    rw [List.drop_eq_getElem_cons lt,eq] at split
    exact Sub.Pid1FdSources.src_at src split
  obtain ⟨r,slot,target,status⟩ := SinkCarry.readerAtEnd inv (fun pos => sources pos) first birth
    (fun lo pos => ⟨(live lo pos).1,(live lo pos).2.1⟩)
  obtain ⟨file,at4,st,kind⟩ := (Sub.Pid1Table.ledgerAgrees_of_history inv src.prefixMachine).held 4 r slot
  have sink := Option.some.inj (output.symm.trans rec.channels.2.2)
  exact ⟨file,at4,(kind.eq ⟨by rw [target]; nofun,by rw [target]; nofun,by rw [target]; nofun⟩).trans
    (target.trans (congrArg OpenTarget.pipe sink)),st.trans status⟩

/-- The exiting task still owns its engine image and its descriptor 0 still names
the input pipe that was installed at exec. Only the pipe target is needed. -/
def ExitStdinSource : Prop :=
  ∀ {h j w i q run joint t work}, Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid → j.external.task? run.tid = some t →
    t.phase = .exiting work → work.stage ≠ .notify →
    EngineAt j run.tid ∧ ∃ f, descriptorFile? j run.tid 0 = some f ∧ f.target ≠ .pipe run.sink

def ExitWaitSource : Prop :=
  ∀ {h j w i q run joint t work}, Invariant installed h j w → SourceFacts h j →
    Recorded h i q run joint → Current h i q run.tid → j.external.task? run.tid = some t →
    t.phase = .exiting work → work.stage ≠ .notify → work.wait = none

theorem engineReleaseFilesOfSources (stdin : ExitStdinSource) (noWait : ExitWaitSource) :
    EngineReleaseFiles := by
  intro h j w i q run joint t work inv src rec cur found phase stage
  obtain ⟨image,f,zero,apart⟩ := stdin inv src rec cur found phase stage
  obtain ⟨r,slot,pipe,status⟩ := sinkReaderAtCurrent inv src rec cur found
  have zero' := zero
  simp only [descriptorFile?,Option.bind_eq_bind,found,Option.bind_some,Option.bind_eq_some_iff] at zero'
  obtain ⟨table,tab,_⟩ := zero'
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at slot
  obtain ⟨_,_,_,_,entry,_,opened⟩ := slot
  exact ⟨table,entry.openFileId,r,releaseFilesOfStdin src.machine image found phase
    (noWait inv src rec cur found phase stage) tab opened pipe status (fun eq =>
      apart ((congrArg OpenFile.target (Option.some.inj (zero.symm.trans eq))).trans pipe))⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
