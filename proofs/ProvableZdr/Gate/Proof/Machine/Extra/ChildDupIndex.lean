import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkPending

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- Every setup walk ending here is still before the first successful dup2. -/
private def StageZero (tid : Tid) (h : List Edge) (s : KernelState) : Prop :=
  ∀ ⦃pre f tail p j⦄, h = pre ++ f :: tail → Walk rules tid p f.after tail (.setup j) s → j.val = 0

private theorem StageZero.next {tid h s d u es} (old : StageZero tid h s)
    (noDup : ∀ k, ¬ DupSuccess tid k ⟨s,d,u,es⟩) : StageZero tid (h ++ [⟨s,d,u,es⟩]) u := by
  intro pre f tail p j cut walk
  cases walk with
  | born => rfl
  | @step xs ph _ edge prev run change _ =>
    obtain ⟨b,dec,a,ev⟩ := edge
    have split : h ++ [⟨s,d,a,es⟩] = (pre ++ f :: xs) ++ [⟨b,dec,a,ev⟩] := by simpa [List.append_assoc] using cut
    obtain ⟨past,id⟩ := List.append_singleton_inj.mp split
    cases id
    have was : ∃ k, ph = .setup k := by cases ph <;> first | exact ⟨_,rfl⟩ | cases change
    obtain ⟨k,rfl⟩ := was
    rcases change with same | ⟨_,success⟩
    · exact same ▸ old past prev
    · exact (noDup k success).elim

private theorem noDup_of_none {e : Edge} {tid} (empty : e.call = none) (k : Fin 4) : ¬ DupSuccess tid k e := by
  rintro ⟨args,call,_⟩
  rw [empty] at call
  contradiction

private theorem forkHead_stageZero {h s tid w} (span : ForkHead tid h s)
    (inv : Invariant installed h s w) (prior : ForkSources h) : StageZero tid h s := by
  induction span generalizing w with
  | start first =>
    obtain ⟨pc,_,_,_,_,_,resume⟩ := first.resumed inv prior
    intro pre f tail p j cut walk
    have row := arm_source_of_resume (k := 0) (regs := {rax0 := true,base := true,ret := some 0x4037aa})
      walk.last resume pc (by decide +kernel) (by decide +kernel)
    exact row.2.2.2.2.2.2.2.2.2
  | @current h s u id es before picked ih =>
    let e : Edge := ⟨s,.schedule id,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have before : Invariant installed h s v := by simpa [e] using old
    exact StageZero.next (ih before (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))) (noDup_of_none (e := e) rfl)
  | @network h s u id ev es before ih =>
    let e : Edge := ⟨s,.network id ev,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have before : Invariant installed h s v := by simpa [e] using old
    exact StageZero.next (ih before (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))) (noDup_of_none (e := e) rfl)
  | @run h s u i es before ref gate pos ih =>
    let e : Edge := ⟨s,.run i,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have before : Invariant installed h s v := by simpa [e] using old
    exact StageZero.next (ih before (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))) (noDup_of_none (e := e) rfl)

/-- No earlier dup2 reply is hidden in the interval from the child's fork
return to the pending call. Each change of the stage requires a matching reply. -/
theorem FirstDupIssue.stage {h s tid w} (span : FirstDupIssue tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) : StageZero tid h s := by
  induction span generalizing w with
  | @issue h s u i es mid head actor gate issued =>
    let e : Edge := ⟨s,.run i,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have before : Invariant installed h s v := by simpa [e] using old
    exact StageZero.next (forkHead_stageZero head before (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut])))
      (noDup_of_none (e := e) rfl)
  | @next h s u d es span notReply ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have before : Invariant installed h s v := by simpa [e] using old
    have archived : ForkSources h := fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut])
    apply StageZero.next (ih before archived)
    obtain ⟨call,_,_⟩ := (span.pending other before archived).2.2
    obtain ⟨on,found,phase⟩ := pendingSyscall_lookup call
    have step := (last_segment inv.reached).1
    cases d with
    | reply a => exact (notReply a rfl).elim
    | resume id a => rw [VM.engine_resume_pending id a on found phase] at step; contradiction
    | run | network | schedule | trigger | externalPipeEnd | reapExternal => exact noDup_of_none rfl

end ProvableZdr.Gate.Proof.Extra.ChildTrack
