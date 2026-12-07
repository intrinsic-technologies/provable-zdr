import ProvableZdr.Gate.Proof.Sub.SealSite.ChildGateOperands
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildForkSpill
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildForkEngine
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildOutside
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterWalk
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.CompleteNoGrowth
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildReporterParent
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildReporterReply

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open Sub.ExecIsolation.ExecReplyPathProof ReporterStep KernelFrame CallSetup

/-- The remaining reporter edge borrows the blocked child's own entry to retry its one-byte status write. -/
def MarkerRetry : Prop := ∀ {h s w u tid p j t e file ans es},
  Invariant installed h s w → SourceFacts h s → tid ≠ pid1 → outstandingChild h = some tid →
  ¬ Outside s tid → Holds rules tid p (.reporter j) s → ReporterState s tid p →
  s.external.task? tid = some t →
  t.phase = .blocked e (.pipeWrite file (Engine.syscallArguments e.context).arg2 1 0) →
  Engine.step P s (.resume tid ans) = .next u es → Outside u tid ∨ ReporterState u tid p

private theorem advance {h s w u d es v tid p j n} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (after_ : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (held : Holds rules tid p (.reporter j) s) (next : Holds rules tid p (.reporter n) u)
    (old : ReporterState s tid p) (step : Engine.step P s d = .next u es) (small : p.statusFd < 8)
    (retry : MarkerRetry) : Outside u tid ∨ ReporterState u tid p := by
  have actor {id task} (hit : s.external.task? id = some task) : id = pid1 ∨ id = tid := by
    have who := inv.endpoint.refined.lifetime.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some hit))
    simpa only [index,Option.some.injEq] using who
  cases d with
  | run i =>
    cases cur : s.external.current with
    | none => simp [Engine.step,cur] at step
    | some id =>
      cases active : s.external.userExecution? id with
      | none => simp [Engine.step,cur,active] at step
      | some ref =>
        rcases actor (TaskAt.lookup ref.toTaskAt) with parent | child
        · exact reporterParentRun old inv src after_ other (cur.trans (congrArg some parent)) step
        · subst id; exact .inr (reporterSelfRun old src.machine held ref step small)
  | schedule pick => exact reporterSchedule old src.machine held step
  | network id ev => exact .inr (reporterNetwork old src.machine other step)
  | resume id ans =>
    obtain ⟨_,_,t,e,wait,_,_,was,blocked,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases actor was with parent | child
    · subst id; exact reporterParentResume old src other held step
    · subst id
      have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
      rcases held.1.2 gate t e wait was blocked with ⟨_,_,rfl⟩ | ⟨_,_,file,_,rfl⟩
      · exact .inr (reporterPause old src.machine held was blocked step)
      · exact retry inv src other index inside held old was blocked step
  | reply ans =>
    cases KernelFrame.reply src.machine step with
    | @syscall id call r pending ran done_ =>
      rcases actor (TaskAt.lookup call.toTaskAt) with parent | child
      · exact reporterParentReply old inv src other index held (call.selected.trans (congrArg some parent)) step
      · subst id
        exact reporterReply inv src other call (fun eq => inside (fun _ _ => .inl eq)) held next old step
    | @exit id task work r current found phase =>
      rcases actor found with parent | child
      · exact reporterParentReply old inv src other index held (current.trans (congrArg some parent)) step
      · subst id
        exfalso; apply inside
        intro t hit
        cases Option.some.inj (found.symm.trans hit)
        exact .inr ⟨work,phase⟩
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

private theorem archived {base tid p start tail j s} (walk : Walk rules tid p start tail (.reporter j) s)
    (archive : ∀ {xs e rest}, tail = xs ++ e :: rest → ∃ w, Invariant installed (base ++ xs) e.before w ∧
      SourceFacts (base ++ xs) e.before ∧ outstandingChild (base ++ xs) = some tid ∧
      ∃ v, Invariant installed ((base ++ xs) ++ [e]) e.after v)
    (setup : ∀ {xs e rest k}, tail = xs ++ e :: rest → Walk rules tid p start xs (.setup k) e.before →
      Outside e.before tid ∨ SetupFrame e.before tid p ∧
        ∀ t en code, e.before.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (other : tid ≠ pid1) (small : p.statusFd < 8) (noGrowth : ExecNoGrowth) (kept : PathState.OutsideKept)
    (retry : MarkerRetry) : Outside s tid ∨ ReporterState s tid p := by
  generalize tag : Phase.reporter j = ph at walk
  induction walk generalizing j with
  | born => cases tag
  | @step xs a b e prev ran change next ih =>
    subst b
    obtain ⟨w,inv,src,index,v,after_⟩ := archive (xs := xs) (e := e) (rest := []) rfl
    by_cases out_ : Outside e.before tid
    · exact .inl (kept inv src other index ran out_)
    cases a with
    | setup k =>
      rcases setup (xs := xs) (e := e) (rest := []) rfl prev with out | ⟨old,plain⟩
      · exact (out_ out).elim
      · exact reporterEnter old inv src after_ other index out_ prev.last plain ran small noGrowth
    | reporter k =>
      have prefix_ : Outside e.before tid ∨ ReporterState e.before tid p := by
        apply ih _ _ rfl
        · intro ys x rest cut
          exact archive (xs := ys) (e := x) (rest := rest ++ [e]) (by simp [cut])
        · intro ys x rest j cut was
          exact setup (xs := ys) (e := x) (rest := rest ++ [e]) (by simp [cut]) was
      rcases prefix_ with out | old
      · exact (out_ out).elim
      · exact advance inv src after_ other index out_ prev.last next old ran small retry
    | engine | engineExit | loaderDeath | killed | reporterExit | retired => cases change

/-- Recover the reporter frame from its actual fork, with the two PID-1 words, execve length
bound, lifetime frame, and the remaining kernel cases explicit at the source of each edge. -/
theorem reporterWalk {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (spill : ForkWordSrc 0x447a98 0x44e008) (config : ForkWordSrc 0x44e018 pathAddress)
    (noGrowth : ExecNoGrowth) (kept : PathState.OutsideKept) (retry : MarkerRetry) : ReporterWalkFrame h s := by
  intro tid pre f tail p j other owner gate cut birth live walk _
  obtain ⟨⟨_,prior⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have small := (birth.statusFd_bounds prior origin.machine (last_segment (cut ▸ inv.reached)).1).2
  have sourceAt {xs e rest} (split : tail = xs ++ e :: rest) :
      ∃ w, Invariant installed ((pre ++ [f]) ++ xs) e.before w ∧ SourceFacts ((pre ++ [f]) ++ xs) e.before ∧
        outstandingChild ((pre ++ [f]) ++ xs) = some tid ∧ ∃ v, Invariant installed (((pre ++ [f]) ++ xs) ++ [e]) e.after v := by
    have at_ : h = ((pre ++ [f]) ++ xs) ++ e :: rest := by simp [cut,split]
    obtain ⟨⟨w,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src at_
    exact ⟨w,before,facts,by simpa [split] using live xs.length (by simp [split]),Contracts.Reply.after_edge inv at_⟩
  have result := archived (base := pre ++ [f]) walk (fun split => sourceAt split) (by
    intro xs e rest k split prev
    obtain ⟨_,before,facts,_,_⟩ := sourceAt split
    apply SetupFrame.along_uninterrupted_of_exec before facts other spill config noGrowth kept (by simp) birth _ prev
    intro n le
    have held := live n (by simp [split]; omega)
    simpa only [split,List.take_append_of_le_length le] using held) other small noGrowth kept retry
  rcases result with out | ⟨space,⟨frame,saved⟩,normal⟩
  · rcases out owner.task (TaskAt.lookup owner.toTaskAt) with eq | ⟨_,ph⟩
    · exact (gate eq).elim
    · exact (nomatch (Procs.user_of_isUser owner.user).symm.trans ph)
  · exact ⟨frame.memory,frame.cpu,frame.stack _ (resume_live owner),saved,fun _ => frame.session _ (resume_live owner)⟩

/-- All phases at the issuing source, with only the blocked marker write retry explicit. -/
theorem issueOfMarkerRetry (retry : MarkerRetry) {h s w tid i mid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (owner : KernelData.UserExecution s.external tid) (other : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (issued : Attempt.run P s owner i = .syscall mid) :
    ∃ site ∈ ChildCases.preExecSites, AtSite s i site := by
  have noGrow : ExecNoGrowth := Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth
  have run : PreExecRunOperands h s := preExecRunOperands_of_reporter inv src forkSpill forkEngine noGrow outsideKept
    (reporterWalk inv src forkSpill forkEngine noGrow outsideKept retry)
  apply sourceIssue inv _ run owner other gate issued
  intro e member
  obtain ⟨pre,tail,cut⟩ := List.append_of_mem member
  exact (src.past cut).1.1

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
