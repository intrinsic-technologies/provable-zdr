import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkCarry
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.AliveCleanup
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkHeldSrc

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine LinuxUserProofs Sub.KfFields

private theorem edgeSource {h s d u es} (src : SourceFacts h s) {n e}
    (pos : (h ++ [Edge.mk s d u es])[n]? = some e) :
    SourceFacts ((h ++ [Edge.mk s d u es]).take n) e.before := by
  by_cases lt : n < h.length
  · rw [List.getElem?_append_left lt] at pos
    obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp pos
    have split := (List.take_append_drop n h).symm
    rw [List.drop_eq_getElem_cons lt,eq] at split
    rw [List.take_append_of_le_length (by omega)]
    exact Sub.Pid1FdSources.src_at src split
  · have bound := (List.getElem?_eq_some_iff.mp pos).1
    simp at bound
    obtain rfl : n = h.length := by omega
    simp at pos
    subst e
    simpa using src

/-- The source already has the output pipe before the final turn. -/
theorem sinkPresentBeforeTurn {h s w d u es v i q tid sink}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (next : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v)
    (active : (monAt installed h).active = some i) (record : (monAt installed h).attempts[i]? = some q)
    (pipe : q.pipes[1]? = some sink) (outstanding : outstandingChild h = some tid)
    (alive : ∃ t, u.external.task? tid = some t) : (s.external.pipe? sink).isSome = true := by
  obtain ⟨k,f,_,⟨p,birth,output⟩,first,_,_,_,_,_,_,window⟩ :=
    Sub.ChildAssembly.aliveWindowWithBirth src next active record outstanding alive
  let H := h ++ [Edge.mk s d u es]
  have bound := (List.getElem?_eq_some_iff.mp first).1
  simp at bound
  have lt : k < h.length := by
    apply Classical.byContradiction
    intro bad
    have eq : k = h.length := by omega
    have free := birth.1
    simp [eq,outstanding] at free
  have take {n : Nat} (le : n ≤ h.length) : H.take n = h.take n :=
    List.take_append_of_le_length le
  have pos {n : Nat} {e : Edge} (at_ : h[n]? = some e) : H[n]? = some e := by
    change (h ++ _)[n]? = _
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]
  change Extra.ChildTrack.Birth (H.take k) f tid p at birth
  rw [take (by omega)] at birth
  rw [List.getElem?_append_left lt] at first
  have sources {n : Nat} {e : Edge} (at_ : h[n]? = some e) : SourceFacts (h.take n) e.before := by
    rw [← take (Nat.le_of_lt (List.getElem?_eq_some_iff.mp at_).1)]
    exact edgeSource src (pos at_)
  have row := SinkCarry.readerAtEnd inv (fun at_ => sources at_) first birth (by
    intro n e lo at_
    have live := window lo (pos at_)
    exact ⟨(take (Nat.le_of_lt (List.getElem?_eq_some_iff.mp at_).1)) ▸ live.1,live.2.1⟩)
  obtain ⟨r,slot,kind,status⟩ := row
  obtain ⟨file,found,st,kept⟩ := (Sub.Pid1Table.ledgerAgrees_of_history inv src.prefixMachine).held 4 r slot
  cases Option.some.inj (pipe.symm.trans output)
  apply SinkHeld.present_of_reads src.extra.stop.files
  refine ⟨4,file,found,(kept.eq ⟨by rw [kind]; nofun,by rw [kind]; nofun,by rw [kind]; nofun⟩).trans kind,?_⟩
  unfold OpenFile.Readable OpenFile.hasFlag
  rw [st,status]
  decide

theorem sinkDescriptorAfterTurn {h s d u es v i q tid sink}
    (src : SourceFacts h s) (next : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v)
    (active : (monAt installed h).active = some i) (record : (monAt installed h).attempts[i]? = some q)
    (pipe : q.pipes[1]? = some sink) (outstanding : outstandingChild h = some tid)
    (alive : ∃ t, u.external.task? tid = some t) :
    ∃ file, descriptorFile? u pid1 4 = some file ∧ file.target = .pipe sink ∧ file.status = 0 := by
  obtain ⟨_,_,_,⟨p,birth,output⟩,first,_,_,_,_,_,_,window⟩ :=
    Sub.ChildAssembly.aliveWindowWithBirth src next active record outstanding alive
  have row := SinkCarry.readerAtEnd next (fun pos => edgeSource src pos) first birth
    (fun lo pos => ⟨(window lo pos).1,(window lo pos).2.1⟩)
  obtain ⟨r,slot,target,status⟩ := row
  have pmi : ∀ e ∈ h ++ [Edge.mk s d u es], MachineInv e.before := by
    intro e mem
    rcases List.mem_append.mp mem with earlier | last
    · exact src.prefixMachine e earlier
    · cases List.mem_singleton.mp last; exact src.machine
  obtain ⟨f,at4,st,kind⟩ := (Sub.Pid1Table.ledgerAgrees_of_history next pmi).held 4 r slot
  cases Option.some.inj (pipe.symm.trans output)
  exact ⟨f,at4,(kind.eq ⟨by rw [target]; nofun,by rw [target]; nofun,by rw [target]; nofun⟩).trans target,st.trans status⟩

theorem pid1ReadsAfterTurn : SinkHeld.Pid1ReadsAfterTurn := by
  intro h s w d u es v i q tid sink inv src step next actor active record child pipe out alive
  obtain ⟨f,slot,target,status⟩ := sinkDescriptorAfterTurn src next active record pipe out alive
  refine ⟨4,f,slot,target,?_⟩
  unfold OpenFile.Readable OpenFile.hasFlag
  rw [status]
  decide

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
