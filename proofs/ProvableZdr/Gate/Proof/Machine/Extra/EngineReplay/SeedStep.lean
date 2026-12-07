import ProvableZdr.Gate.Proof.Sub.KfChild.Cr2Source
import ProvableZdr.Gate.Proof.Sub.KfFields.LaunchSettings
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExecFiles
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SeedWindow
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Seed
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SeedEntry
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecStdio
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkDomain
import ProvableZdr.Gate.Proof.Machine.Fields.Procs
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.CallActor
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.IO
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.LaunchUnique
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.FirstExec
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/-- The exec reply of the child keeps both process tables inside the source bound. -/
theorem domainAtExec {h s w u es answers tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (accepted : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) :
    ProcessDomain u.external (outstandingChild h) := by
  obtain ⟨_,facts⟩ := mi.procs
  let old : Procs.Facts s.external (outstandingChild h) :=
    {facts with domain := inv.endpoint.refined.lifetime.domain}
  obtain ⟨call,pending,number,_,_⟩ := ChildTrack.pending_at_exec mi hit
  have selected : s.external.current ≠ none := by
    rw [call.selected]
    exact Option.some_ne_none _
  apply Fields.Procs.reply_facts_with_fork inv mi old selected accepted
  · exact fun kept => kept.domain
  · intro id r other waiting nr _ _
    obtain rfl : id = tid := Option.some.inj (other.selected.symm.trans call.selected)
    cases Option.some.inj (waiting.symm.trans pending)
    rw [number] at nr
    exact absurd nr (by decide)

/-- Quiet completion of the pre-engine exec at this source. -/
def ExecQuietAt (s : KernelState) : Prop :=
  ∀ {tid answers r} (call : KernelData.PendingSyscall s.external tid),
    tid ≠ pid1 → childExecutable s tid ≠ some 4 →
    s.external.current = some tid → s.external.pendingSyscall? tid = some call →
    Engine.syscallNumber call.entry.context = 59 →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    QuietResult s r

def SourceExecQuiet : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → ExecQuietAt s

/-- The exec edge itself is silent: completion forwards the handler's events and keeps the NSM log. -/
theorem quietAtExecFromCall {h s w u es answers tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (handlers : ExecQuietAt s) (accepted : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) :
    es.filterMap installed.vsock.output = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  obtain ⟨call,pending,number,child,fresh⟩ := ChildTrack.pending_at_exec mi hit
  obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
  have edge : KernelFrame.Reply s u answers es := KernelFrame.accepted mi accepted
  cases edge with
  | syscall other r waiting raw done_ _ _ ready noRestore _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    cases Option.some.inj (other.selected.symm.trans selected)
    cases Option.some.inj (waiting.symm.trans pending)
    have quiet := handlers call child fresh selected pending number raw
    have events := completionEvents ready noRestore done_
    have log := congrArg (fun k : KernelData => k.drivers.nsmRequests) stored.fields
    exact ⟨events ▸ quiet.1,log.trans quiet.2⟩
  | exit r cur row exiting _ _ _ _ _ _ _ _ _ =>
    cases Option.some.inj (cur.symm.trans selected)
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at exiting
    cases exiting
  | start cur row starting _ _ _ _ _ _ _ _ _ _ =>
    cases Option.some.inj (cur.symm.trans selected)
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at starting
    cases starting

/-- The child is not killed in its attempt up to and including its accepted exec: its group has
no exit after the exec, and PID 1's deadline kill has not cut the attempt's edges. A PID-1 kill
lands before the child's `execve` entry, since `Engine.schedule` neither leaves nor enters a
task in `.syscall`, and the child takes the SIGKILL at its next return to user, so it never
issues the `execve` (child liveness at exec). -/
def ExecLive : Prop :=
  ∀ {h s w answers u es tid i q}, Invariant installed h s w → SourceFacts h s → MachineInv s →
    Engine.step P s (.reply answers) = .next u es → executed ⟨s,.reply answers,u,es⟩ tid = true →
    (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
    q.child = some tid →
    Unkilled u tid ∧ deadlinePrefix tid (attemptEdges (history h) q ++ [⟨s,.reply answers,u,es⟩]) = none

/-- The original pipe endpoints, queued bytes and file layout at this child's committed exec. -/
def ExecSeedWindow (h : List Edge) (e : Edge) (tid : Tid) : Prop :=
  ∀ {i q}, (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
    q.child = some tid →
    ∃ source sink, q.pipes[0]? = some source ∧ q.pipes[1]? = some sink ∧
      descriptorFile? e.after tid 0 = some (Llama2c.pipeFile source 0) ∧
      descriptorFile? e.after tid 1 = some (Llama2c.pipeFile sink 1) ∧
      e.after.external.pipeHasWriter source = false ∧
      LinuxLemmas.Pipe.modeledPipeReader e.after.external sink = true ∧
      Llama2c.pipeBytes e.after sink = [] ∧
      ∀ {b pre fork tail j req weights}, Origin h e.before b → ForkAt h tid pre fork tail j req weights →
        ExecFileLayout e.after tid (weights.toList.drop Llama2c.hdrLen) ∧
          Llama2c.pipeBytes e.after source =
            Llama2c.stdin (promptField req 0).toList (promptField req 512).toList

/-- The seed ties the active attempt's I/O to the committed image for its fork request. -/
structure ExecSeed (h : List Edge) (e : Edge) (tid : Tid) : Prop where
  window : ExecSeedWindow h e tid
  launch : ∀ {b pre fork tail j req weights}, Origin h e.before b → ForkAt h tid pre fork tail j req weights →
    ∃ r ch prior task proc,
      CommittedImage r tid (Llama2c.deployment b.limits
        (withWeights (bootRoot gateElf b.minor) (weights.toList.drop Llama2c.hdrLen))
        (promptField req 0).toList (promptField req 512).toList) ch prior task proc ∧
      Engine.completeSyscall P e.before tid r = .next e.after e.events ∧
      (∀ {size ps}, e.after.external.fileSystem.contents.get? 7 = some (.known size ps) →
        ∀ {i p : Nat}, ps[i]? = some p → p < prior.nextPage) ∧
      ((Loader.layout Llama2c.Deploy.program Llama2c.input
        (Llama2c.deployment b.limits (withWeights (bootRoot gateElf b.minor) (weights.toList.drop Llama2c.hdrLen))
          (promptField req 0).toList (promptField req 512).toList) ch).image
        Llama2c.Deploy.program Llama2c.input ch prior (some 4) none).backing.nextPage ≤
          e.after.external.backing.nextPage

/-- At the accepted exec the active attempt's stdout pipe is as `pipe2` allocated it: no chunk
has been queued and no page has been released into its cache. -/
def SeedOutput : Prop :=
  ∀ {h s w answers u es tid i q sink}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s (.reply answers) = .next u es → executed ⟨s,.reply answers,u,es⟩ tid = true →
    (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
    q.child = some tid → q.pipes[1]? = some sink →
    ∃ p, u.external.pipe? sink = some p ∧ p.buffers = [] ∧ p.cachedPages = 0

/-- At the accepted exec the engine's descriptors, its descriptor table and its input pipe are
those of each compatible standalone launch: descriptors 0, 1 and 2 are the three inherited pipe
ends and nothing else is installed or reserved below the descriptor limit, and the request was
queued in the chunks the standalone loader builds. -/
def SeedFiles : Prop :=
  ∀ {h s w answers u es tid i q source sink b req weights loaded}, Invariant installed h s w →
    SourceFacts h s → Engine.step P s (.reply answers) = .next u es →
    executed ⟨s,.reply answers,u,es⟩ tid = true →
    (monAt installed h).active = some i → (monAt installed h).attempts[i]? = some q →
    q.child = some tid → q.pipes[0]? = some source → q.pipes[1]? = some sink →
    Origin h s b → runqLaunch gateElf b req weights ⟨tid,source,sink,some u,[]⟩ loaded →
    FilePair ⟨tid,source,sink,some u,[]⟩ u loaded

/-- The accepted exec of the outstanding child seeds its replay. The active attempt row
gets a run that starts at the successor and has no selected decision yet. Every other
row is closed and keeps its archived walk. `controls` is the carried fact
`Extra.EngineReplay.hostControls_source` at the source. -/
theorem seedStepFromSource {h s w u es answers tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (mi : MachineInv s)
    (held : EngineReplay h s) (accepted : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true)
    (machines : ∀ e ∈ h, MachineInv e.before) (track : Extra.ChildTrack ChildTrack.rules h s)
    (handlers : SourceExecQuiet)
    (frame : SourceImageFrame) (live : ExecLive) (seed : ExecSeed h ⟨s,.reply answers,u,es⟩ tid)
    (fresh : SeedOutput) (rows : SeedFiles)
    (controls : ∀ template : Machine.ThreadContext, HostControls template s (Machine.initialState P {})) :
    EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let e : Edge := ⟨s,.reply answers,u,es⟩
  obtain ⟨call,pending,number,child,_⟩ := ChildTrack.pending_at_exec mi hit
  obtain ⟨_,found,_⟩ := pendingSyscall_lookup call
  have member : tid ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  have bound := (inv.endpoint.refined.lifetime.domain.task tid member).resolve_left child
  have out : outstandingChild h = some tid := bound.symm
  have chosen := bound
  rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor] at chosen
  have active := chosen.symm
  simp only [Launch.activeChild,Option.bind_eq_some_iff] at active
  obtain ⟨q,⟨i,a,row⟩,qchild⟩ := active
  split at qchild <;> try contradiction
  obtain ⟨source,sink,input,output,stdin,stdout,closed,reader,empty,layout⟩ :=
    seed.window a row qchild
  obtain ⟨alive,open_⟩ := live inv src mi accepted hit a row qchild
  have first := firstExecFromArchive inv mi (sourceAtTake src) track frame accepted hit a row qchild
  have windows := Launch.strictWindowInv_monAt installed h
    (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  have running := (windows.win.open_iff _ _ row).mpr a
  have span : attemptEdges (history (h ++ [e])) q = attemptEdges (history h) q ++ [e] :=
    window_snoc running running rfl (windows.lt i q row).1
  have uncut : deadlinePrefix tid (attemptEdges (history (h ++ [e])) q) = none := by
    rw [span]
    exact open_
  have childCall : ∀ c, e.call = some c → c.tid ≠ pid1 := by
    intro c seen
    have who : s.external.current = some c.tid := call_actor seen
    rw [Option.some.inj (who.symm.trans call.selected)]
    exact child
  have quiet := quietAtExecFromCall inv mi (handlers inv src) accepted hit
  obtain ⟨attempts,sameActive⟩ := childEdgeKeepsRows (h := h) childCall quiet.1 quiet.2
  have outNext : outstandingChild (h ++ [e]) = some tid := by
    rw [outstandingChild_snoc]
    by_cases same : childAfter (outstandingChild h) e = outstandingChild h
    · rw [same,out]
    · rcases ChildTrack.changes_child same with ⟨args,n,seen,_⟩ | ⟨t,args,_,seen,_⟩
      · exact (childCall _ seen rfl).elim
      · exact (childCall _ seen rfl).elim
  let run : ChildRun := ⟨tid,source,sink,some u,[]⟩
  have projected : childProjection (history (h ++ [e])) q = some run :=
    projectionAtFirstExec qchild input output span first hit uncut
  have recorded : Recorded (h ++ [e]) i q run u := ⟨attempts.symm ▸ row,projected,rfl⟩
  obtain ⟨b,req,weights,loaded,origin,launch,pre,fork,tail,j,atFork⟩ := seedReference (run := run) (exec := e) inv out accepted hit rfl
    (ChildTrack.exec_stdio_of_source src accepted) (execFilesOfSource inv src accepted hit) (execModelFeatures inv src accepted hit)
    stdin stdout closed reader empty (fun at_ fork => by
      obtain ⟨r,ch,prior,t,proc,image,done_,_,_⟩ := seed.launch at_ fork
      exact ⟨r,ch,prior,t,proc,image,done_,layout at_ fork⟩)
  have domain := domainAtExec inv mi accepted hit
  refine stepFromCurrent held inv.reached accepted (fun _ => ⟨?_,?_⟩)
  · intro id t other present _ _
    have inside : id ∈ u.external.tasks :=
      Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some present)
    obtain rfl : id = tid := Option.some.inj (((domain.task id inside).resolve_left other).trans out)
    exact ⟨⟨i,q,run,u,b,req,weights,loaded,rfl,recorded,sameActive.trans a,outNext,
      ⟨fun _ => uncut,fun _ => alive⟩,origin_snoc.mpr origin,launch⟩,
      fun dead => (dead alive).elim⟩
  · intro i' q' run' joint rec moving b' req' weights' loaded' origin' launch'
    have prior : (monAt installed h).attempts[i']? = some q' := attempts ▸ rec.attempt
    cases ended : q'.finishAt with
    | some n => exact (moving (.closed prior ended ((windows.lt i' q' prior).2 n ended))).elim
    | none =>
      cases Option.some.inj (((windows.win.open_iff _ _ prior).mp ended).symm.trans a)
      cases Option.some.inj (prior.symm.trans row)
      cases Option.some.inj (rec.projection.symm.trans projected)
      cases Option.some.inj rec.started
      have same := launchUnique origin (origin_snoc.mp origin') rfl launch launch'
      obtain ⟨r,ch,store,task,proc,image,returned,pages,cursor⟩ :=
        seed.launch origin atFork
      have installedImage := (installedEngine_of_return (e := e) image returned).2
      have fault := Sub.KfChild.reply_clear mi accepted (Sub.KfChild.cr2_zero_of_source inv src) tid task installedImage.task
      obtain ⟨minimum,gap⟩ := Sub.KfFields.HostSettings.atCommit (e := e) inv mi machines accepted launch'
      rw [same] at image cursor
      obtain ⟨p,atSink,chunks,cache⟩ := fresh inv src accepted hit a row qchild output
      obtain ⟨walk,source⟩ := seedWalkAtCommit (e := e) launch' rfl (origin_snoc.mp origin').1.2.2.1
        image returned (controls (Machine.ThreadContext.capture s)) fault pages cursor minimum gap
        (sinkPairAtExec launch' atSink chunks cache (LinuxLemmas.Pipe.pipeHasReader_of_modeled reader))
        (rows inv src accepted hit a row qchild input output (origin_snoc.mp origin') launch')
      exact ⟨[],loaded',walk,fun _ => source⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
