import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedRows
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedSource
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.Path
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.Sites
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecFailPipes
import ProvableZdr.Gate.Proof.Machine.Quiet.WaitFootprint

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.ChildTrack
open Sub.ChildExecPath Sub.ExecIsolation Sub.SealSite.ChildGate

private theorem setupStep {h s w d u es tid p j id}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (index : outstandingChild h = some tid) (held : Holds rules tid p (.setup j) s)
    (inside : ¬ Outside s tid) (next : ¬ Outside u tid)
    (step : Engine.step P s d = .next u es) (old : UnusedSink s id) : UnusedSink u id := by
  have actor {who t} (found : s.external.task? who = some t) : who = pid1 ∨ who = tid := by
    have dom := inv.endpoint.refined.lifetime.domain.task who
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    simpa only [index, Option.some.injEq] using dom
  obtain ⟨child, live⟩ : ∃ child, s.external.task? tid = some child := by
    cases row : s.external.task? tid with
    | some t => exact ⟨t,rfl⟩
    | none => exact (inside (fun _ found => by rw [row] at found; cases found)).elim
  have gate : childExecutable s tid ≠ some 4 := fun engine => inside (fun _ _ => .inl engine)
  apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedSource
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.unusedStep) inv src step old
  intro callDecision
  cases d with
  | resume who answers =>
    obtain ⟨_,_,task,entry,wait,_,_,found,blocked,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases actor found with rfl | rfl
    · rcases Sub.ChildReadEnds.ForkSlot.pid1ChildWaits inv src other live found blocked with
          ⟨sl,rfl⟩ | ⟨tg,a,v,rfl⟩ <;>
        exact unusedOfTables old (Quiet.Retry.keptDescriptions step src.machine.pid1.noKvm
          (.inl (by simp [Quiet.edgeFootprint,found,Task.heldWait,blocked,Quiet.Footprint.kept]))).1
    · exact (setup_no_resume src.machine held gate step).elim
  | reply answers =>
    cases KernelFrame.reply src.machine step with
    | @syscall who call r pending ran done_ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
      have same := congrArg KernelData.pipes stored.fields
      have row (covered : SeedRows.Covered (Engine.syscallNumber call.entry.context).toNat) :
          UnusedSink u id :=
        ((SeedRows.handler src.machine covered ran).trans (SeedRows.KeepsUnused.ofEq same)) id old
      obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
      rcases actor found with rfl | rfl
      · exact row ((by unfold SeedRows.Covered; decide +kernel : ∀ n ∈ ([3,62,230,61] : List Nat), SeedRows.Covered n)
          _ (parentPendingCalls inv src other live call))
      · have nums := setup_call_numbers src.machine other held gate call
        rcases ((by unfold SeedRows.Covered; decide +kernel : ∀ n ∈ ([33,117,119,302,59] : List Nat),
          SeedRows.Covered n ∨ n = 59) _ nums) with cover | num
        · exact row cover
        have nr : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq num
        have stays : ∀ ip sp, r.outcome ≠ .executes ip sp := by
          intro ip sp outcome
          have hit : executed ⟨s,.reply answers,u,es⟩ who = true := by
            rw [nr] at ran
            have fixed : Syscalls.execute s.external (59#64) (Engine.syscallArguments call.entry.context)
                answers (Engine.cpuInfo P) = .ok r := ran
            simp [executed,Id.run,cur,found,phase,pending,nr]
            rw [fixed]
            simp [outcome]; rfl
          exact next (fun t found => .inl (exec_outside_core inv src.machine step hit
            (fun ref pending number => execPathSrc ref inv src src.machine other pending number) t found))
        exact unusedOfTables old (same.trans (ExecFail.exec_fail_pipes call src.machine nr ran stays))
    | @exit who task work r cur found phase =>
      rcases actor found with rfl | rfl
      · obtain ⟨t,lookup,_,alive,_⟩ := src.machine.pid1.pid1Process.task
        cases Option.some.inj (found.symm.trans lookup)
        simp [Task.exitWork,phase] at alive
      · exact (inside (fun _ eq => by cases Option.some.inj (found.symm.trans eq); exact .inr ⟨work,phase⟩)).elim
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim
  | run _ | trigger _ _ | network _ _ | schedule _ | externalPipeEnd _ | reapExternal _ => cases callDecision

/-- From fork through the last setup instruction, the parent and child preserve every unused pipe.
An earlier successful exec would put the child outside setup for the rest of its lifetime. -/
theorem unusedThroughSetup {h s w tid j pre f tail p id} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (cut : h = pre ++ f :: tail)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) (start : UnusedSink f.after id)
    (atEnd : ¬ Outside s tid) : UnusedSink s id := by
  apply Or.resolve_left _ atEnd
  apply (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.LiveArchive ProvableZdr.Gate.Proof.Sub.ChildExecPath.along)
    (base := pre ++ [f]) walk ?_ (fun _ z => Outside z tid ∨ UnusedSink z id) (.inr start)
  · intro hist w' v' k n e before facts after_ index held _ ran _ old
    by_cases outside : Outside e.after tid
    · exact .inl outside
    have inside : ¬ Outside e.before tid := fun gone => outside (outsideKept before facts other index ran gone)
    exact .inr (setupStep before facts other index held inside outside ran (old.resolve_left inside))
  · intro xs x rest split
    have split' : h = ((pre ++ [f]) ++ xs) ++ x :: rest := by simp [cut,split]
    obtain ⟨⟨v,inv'⟩,src'⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src split'
    have index := live xs.length (by simp [split])
    exact ⟨v,inv',src',by simpa [split] using index,Contracts.Reply.after_edge inv split'⟩

/-- The pending fork has one recorded output allocation. This premise asks only for that
pipe's state at the fork, before either task resumes user execution. -/
def UnusedAtFork : Prop :=
  ∀ {pre f tid p w v}, Invariant installed pre f.before w → SourceFacts pre f.before →
    Invariant installed (pre ++ [f]) f.after v →
    Birth pre f tid p → Engine.step P f.before f.decision = .next f.after f.events →
    UnusedSink f.after p.output

theorem seedOutputOfFork (atFork : UnusedAtFork) : SeedOutputSrc := by
  intro h s w answers u es tid i q sink inv src step hit active record child slot
  obtain ⟨pre,f,tail,p,cut,birth,live,walk,_,stdout,_⟩ :=
    channels_at_exec inv src.machine src.extra.childTrack hit step
  have endAt : (pre ++ [f]) ++ tail = h := by simp [cut]
  obtain ⟨q',⟨act,rec⟩,_,out⟩ := trackedOutputWindow birth tail (endAt ▸ inv) live
  rw [endAt] at act rec
  cases Option.some.inj (act.symm.trans active)
  cases Option.some.inj (rec.symm.trans record)
  cases Option.some.inj (slot.symm.trans out)
  obtain ⟨call,_,nr,other,_⟩ := pending_at_exec src.machine hit
  obtain ⟨⟨_,before⟩,source⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  obtain ⟨_,after⟩ := Contracts.Reply.after_edge inv cut
  have fork := reached_edge_step inv.reached (show f ∈ h by simp [cut])
  exact seededAtExec src walk.last hit step stdout (unusedThroughSetup inv src other cut live walk
    (atFork before source after birth fork) (OutsideFrame.pending_inside src.machine other call nr))

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
