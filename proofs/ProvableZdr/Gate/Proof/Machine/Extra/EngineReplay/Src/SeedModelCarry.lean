import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedSetup
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedModelWrites
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Fork

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
open Spec Spec.Gate LinuxUser LinuxUserProofs Files ChildTrack
open Sub.ChildExecPath Sub.ExecIsolation Sub.SealSite.ChildGate

/-- While the child still has a task, a new parent call cannot open or write the
model. A resumed write retains a pipe or socket description. -/
private theorem setupQuiet {h e w tid child} (inv : Invariant installed h e.before w)
    (facts : SourceFacts h e.before) (other : tid ≠ pid1) (found : e.before.external.task? tid = some child)
    (only : OnlyModelFile e) (ran : Engine.step P e.before e.decision = .next e.after e.events) :
    UnchangedModel e := by
  rcases only.1 with quiet | ⟨c,call,parent,shape⟩
  · exact quiet
  · exfalso
    rcases Contracts.Attempt.call_cases call with ⟨a,reply,_⟩ | ⟨a,resume⟩
    · obtain ⟨ref,_,number,_⟩ := Contracts.Attempt.call_reply reply call
      have parentCalls {who} (eq : who = pid1) (p : KernelData.PendingSyscall e.before.external who) :
          (Engine.syscallNumber p.entry.context).toNat ∈ [3,62,230,61] := by
        subst who; exact parentPendingCalls inv facts other found p
      have nums := parentCalls parent ref
      rw [← number] at nums
      rcases shape with ⟨nr,_⟩ | ⟨nr,_⟩ <;> simp [nr] at nums
    · obtain ⟨s,d,u,es⟩ := e
      change d = .resume c.tid a at resume
      rw [parent] at resume
      subst d
      rcases shape with ⟨nr,_⟩ | ⟨_,f,file,target⟩
      · obtain ⟨_,task,entry,wait,row,phase,number,_⟩ := Contracts.Attempt.call_resume rfl call
        exact (facts.extra.stop.pid1_open_not_blocked row phase) (number ▸ nr)
      · rcases ModelWrite.resume_target facts.machine ran call file with ⟨_,bad⟩ | ⟨_,bad⟩ <;>
          rw [target] at bad <;> cases bad

theorem throughSetup {h s w u es answers tid pre fork tail i req weights}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (accepted : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true)
    (atFork : ForkAt h tid pre fork tail i req weights) (data : FileData fork.after 7 weights.toList) :
    FileData s 7 weights.toList := by
  obtain ⟨pre',f,tail',p,cut,birth,live,walk,_,_,_⟩ :=
    channels_at_exec inv src.machine src.extra.childTrack hit accepted
  obtain ⟨rfl,rfl,rfl,_⟩ := forkAtBirth atFork cut birth live
  obtain ⟨call,_,nr,other,_⟩ := pending_at_exec src.machine hit
  apply Or.resolve_left _ (OutsideFrame.pending_inside src.machine other call nr)
  apply (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.LiveArchive ProvableZdr.Gate.Proof.Sub.ChildExecPath.along)
    (base := pre ++ [fork]) walk ?_ (fun _ z => Outside z tid ∨ FileData z 7 weights.toList) (.inr data)
  · intro hist w' v' k n e before facts after_ index held _ ran _ old
    by_cases outside : Outside e.after tid
    · exact .inl outside
    have inside : ¬ Outside e.before tid := fun gone => outside (outsideKept before facts other index ran gone)
    obtain ⟨child,row⟩ : ∃ child, e.before.external.task? tid = some child := by
      cases pick : e.before.external.task? tid with
      | some t => exact ⟨t,rfl⟩
      | none => exact (inside (fun _ found => by rw [pick] at found; cases found)).elim
    exact .inr (checkpoint_data_after (setupQuiet before facts other row (after_.edges e (by simp)).files ran)
      (old.resolve_left inside))
  · intro xs x rest split
    have split' : h = ((pre ++ [fork]) ++ xs) ++ x :: rest := by simp [atFork.split,split]
    obtain ⟨⟨v,inv'⟩,src'⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src split'
    have current := atFork.current xs.length (by simp [split])
    exact ⟨v,inv',src',by simpa [split] using current,Contracts.Reply.after_edge inv split'⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
