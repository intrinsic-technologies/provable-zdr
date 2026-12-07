import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SinkPipe
import ProvableZdr.Gate.Contracts.Launch.ExecFiles
import ProvableZdr.Gate.Contracts.Launch.PipeEnds
import ProvableZdr.Gate.Contracts.Launch.ExecReturn
import ProvableZdr.Gate.Contracts.Launch.View
import ProvableZdr.Gate.Proof.Machine.EngineReadRequest

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/-- Use the committed choice of image with the reference certificate from the child's fork.
All pipe observations and inode metadata refer to this exec successor. -/
theorem launchAtExec {h w b} {req weights : ByteArray} {run : ChildRun} {exec : Edge} {reference r ch prior t proc}
    (inv : Invariant installed h exec.before w)
    (origin : Origin h exec.before b) (header : weights.toList = Llama2c.ckptBytes (weights.toList.drop Llama2c.hdrLen))
    (referenceLaunch : Llama2c.LaunchFor engineElf reference run.tid (Llama2c.deployment b.limits
      (withWeights (bootRoot gateElf b.minor) (weights.toList.drop Llama2c.hdrLen))
      (promptField req 0).toList (promptField req 512).toList)
      b.limits (weights.toList.drop Llama2c.hdrLen) (promptField req 0).toList (promptField req 512).toList soloPorts)
    (installedImage : CommittedImage r run.tid (Llama2c.deployment b.limits
      (withWeights (bootRoot gateElf b.minor) (weights.toList.drop Llama2c.hdrLen))
      (promptField req 0).toList (promptField req 512).toList) ch prior t proc)
    (accepted : Engine.step P exec.before exec.decision = .next exec.after exec.events)
    (returned : Engine.completeSyscall P exec.before run.tid r = .next exec.after exec.events)
    (hit : executed exec run.tid = true) (start : run.jointStart = some exec.after)
    (stdio : ExecStdio exec) (layout : ExecFileLayout exec.after run.tid (weights.toList.drop Llama2c.hdrLen))
    (file : OnlyModelFile exec) (features : Files.modelFeatures exec.after.external)
    (stdin : descriptorFile? exec.after run.tid 0 = some (Llama2c.pipeFile run.source 0))
    (stdout : descriptorFile? exec.after run.tid 1 = some (Llama2c.pipeFile run.sink 1))
    (closed : exec.after.external.pipeHasWriter run.source = false)
    (reader : LinuxLemmas.Pipe.modeledPipeReader exec.after.external run.sink = true)
    (input : Llama2c.pipeBytes exec.after run.source = Llama2c.stdin (promptField req 0).toList (promptField req 512).toList)
    (output : Llama2c.pipeBytes exec.after run.sink = []) :
    ∃ loaded, runqLaunch gateElf b req weights run loaded := by
  obtain ⟨current,image⟩ := installedEngine_of_return (e := exec) installedImage returned
  obtain ⟨loaded,cert,view⟩ := image.launch referenceLaunch
  obtain ⟨projected,atStart⟩ := project_at_exec (source := run.source) current view layout stdio hit reader
  obtain ⟨writer,hasReader⟩ := project_exec_pipe_ends atStart
  have files := exec_projected_files_of_model (exec := exec) (pre := h) (by cases exec; exact inv.reached.snoc accepted)
    (fun e member => by
      rcases List.mem_append.mp member with old | last
      · exact (inv.edges e old).files
      · exact List.mem_singleton.mp last ▸ file) layout features atStart
  obtain ⟨task,table,rd,wr,found,tab,«slots»,_⟩ := stdio run.tid hit
  obtain ⟨jt,st,ft,atJoint,atSolo,tabJoint,tabSolo⟩ := project_exec_table atStart
  cases Option.some.inj (atJoint.symm.trans found)
  cases Option.some.inj (tabJoint.symm.trans tab)
  refine ⟨loaded,header,?_,?_⟩
  · simpa only [origin.1.2.2.1] using cert
  · rw [start]
    exact ⟨projected,atStart,project_exec_view atStart view,files,
      ⟨st,_,rd,wr,atSolo,tabSolo,«slots»,exec_fd_capacity _⟩,
      (project_exec_fd atStart 0).trans stdin,(project_exec_fd atStart 1).trans stdout,
      closed,writer.trans closed,hasReader,(projectStart_pipeBytes atStart (.inl rfl)).trans input,
      (projectStart_pipeBytes atStart (.inr rfl)).trans output⟩

/-- The fork picked by the reference certificate belongs to this uninterrupted child
incarnation. Its request and model bytes come from the monitor at that fork. -/
structure ForkAt (h : List Edge) (tid : Tid) (pre : List Edge) (fork : Edge)
    (tail : List Edge) (i : Nat) (req weights : ByteArray) : Prop where
  split : h = pre ++ fork :: tail
  returned : ∃ args n, fork.call = some ⟨pid1,57,args,some n⟩ ∧ 0 < n ∧ tid = ⟨n.toNat⟩
  row : ∃ q, (monAt installed (pre ++ [fork])).active = some i ∧
    (monAt installed (pre ++ [fork])).attempts[i]? = some q ∧ q.child = some tid
  prior : outstandingChild pre ≠ some tid
  current : ∀ j ≤ tail.length, outstandingChild ((pre ++ [fork]) ++ tail.take j) = some tid
  request : ChildFds.ForkRequest (pre ++ [fork]) i req weights

/-- The loader choice and inode layout at commit must match the request at this child's
actual fork. Apply the reference launch only after recovering that precise archive cut. -/
theorem seedReference {h w} {run : ChildRun} {exec : Edge}
    (inv : Invariant installed h exec.before w) (outstanding : outstandingChild h = some run.tid)
    (accepted : Engine.step P exec.before exec.decision = .next exec.after exec.events)
    (hit : executed exec run.tid = true) (start : run.jointStart = some exec.after)
    (stdio : ExecStdio exec) (file : OnlyModelFile exec) (features : Files.modelFeatures exec.after.external)
    (stdin : descriptorFile? exec.after run.tid 0 = some (Llama2c.pipeFile run.source 0))
    (stdout : descriptorFile? exec.after run.tid 1 = some (Llama2c.pipeFile run.sink 1))
    (closed : exec.after.external.pipeHasWriter run.source = false)
    (reader : LinuxLemmas.Pipe.modeledPipeReader exec.after.external run.sink = true)
    (output : Llama2c.pipeBytes exec.after run.sink = [])
    (commit : ∀ {b pre fork tail i req weights}, Origin h exec.before b →
      ForkAt h run.tid pre fork tail i req weights →
      ∃ r ch prior t proc, CommittedImage r run.tid (Llama2c.deployment b.limits
        (withWeights (bootRoot gateElf b.minor) (weights.toList.drop Llama2c.hdrLen))
        (promptField req 0).toList (promptField req 512).toList) ch prior t proc ∧
        Engine.completeSyscall P exec.before run.tid r = .next exec.after exec.events ∧
        ExecFileLayout exec.after run.tid (weights.toList.drop Llama2c.hdrLen) ∧
        Llama2c.pipeBytes exec.after run.source =
          Llama2c.stdin (promptField req 0).toList (promptField req 512).toList) :
    ∃ b req weights loaded, Origin h exec.before b ∧ runqLaunch gateElf b req weights run loaded ∧
      ∃ pre fork tail i, ForkAt h run.tid pre fork tail i req weights := by
  obtain ⟨b,req,weights,ref,ok,boot,archive,header,reference⟩ :=
    ChildFds.engine_read_reference inv outstanding
  obtain ⟨pre,fork,tail,i,q,args,n,split,returned,pos,tid,active,row,child,old,live,request⟩ := archive
  have origin : Origin h exec.before b := ⟨ok,boot⟩
  have atFork : ForkAt h run.tid pre fork tail i req weights :=
    ⟨split,⟨args,n,returned,pos,tid⟩,⟨q,active,row,child⟩,old,live,request⟩
  obtain ⟨_,_,_,_,_,image,completed,layout,input⟩ := commit origin atFork
  obtain ⟨loaded,launch⟩ := launchAtExec inv origin header reference image accepted completed
    hit start stdio layout file features stdin stdout closed reader input output
  exact ⟨b,req,weights,loaded,origin,launch,pre,fork,tail,i,atFork⟩

/-- The projected source pipe contains the same two prompts as the standalone loader. -/
theorem sourceAtExec {b req weights run loaded joint}
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some joint) :
    Llama2c.pipeBytes joint run.source = Llama2c.pipeBytes loaded soloPorts.source := by
  obtain ⟨_,stand,atExec⟩ := launch
  rw [started] at atExec
  obtain ⟨start,projected,_,_,_,_,_,_,_,_,input,_⟩ := atExec
  obtain ⟨_,_,_,_,bytes,_⟩ := stand.queues
  exact (projectStart_pipeBytes projected (Or.inl rfl)).symm.trans (input.trans bytes.symm)

/-- The standalone launch starts with an unused stdout pipe that has a reader. -/
theorem soloSinkAtLaunch {b req weights run loaded}
    (launch : runqLaunch gateElf b req weights run loaded) :
    loaded.external.pipe? soloPorts.sink = some {externalReaders := 1} ∧
      loaded.external.pipeHasReader soloPorts.sink = true := by
  obtain ⟨_,_,read,_,built⟩ := launch.2.1.loaded
  rw [LinuxUserProofs.VM.load_ok_eq_build built (LinuxLemmas.engineElf_static _ read)]
  exact ⟨rfl,rfl⟩

/-- An unused joint stdout pipe with a reader matches the standalone launch. -/
theorem sinkPairAtExec {b req weights run loaded joint p}
    (launch : runqLaunch gateElf b req weights run loaded)
    (pipe : joint.external.pipe? run.sink = some p) (chunks : p.buffers = []) (cache : p.cachedPages = 0)
    (reader : joint.external.pipeHasReader run.sink = true) : SinkPair run.sink joint loaded :=
  ⟨p,{externalReaders := 1},pipe,(soloSinkAtLaunch launch).1,chunks,cache,reader,(soloSinkAtLaunch launch).2⟩

/-- Supply every next-source field at a user-mode commit from its execution and file relation.
Pending replies, waiting, trapped and exiting work are impossible at this cut. -/
theorem seedSource {b req weights run loaded joint}
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some joint)
    (cpu : ProfileEntry run.tid run.sink soloPorts.sink userReads (LiveFiles run.tid 7) joint loaded)
    (output : SinkPair run.sink joint loaded) (files : FilePair run joint loaded) :
    NextSource run [] joint loaded := by
  have phase {t} (task : joint.external.task? run.tid = some t) : t.phase = .user := by
    have user := cpu.active
    simpa [task] using user
  constructor
  · simp
  · exact fun _ _ _ => childSem_user cpu (OpenAgree.at_launch launch started)
  · intro ref
    obtain ⟨found,atSys,_⟩ := Contracts.Attempt.ref_task ref
    rw [phase found] at atSys
    contradiction
  · intro t entry found wait
    rcases wait with ⟨_,ph⟩ | ⟨_,ph⟩ <;> rw [phase found] at ph <;> contradiction
  · intro t cause found trap
    rw [phase found] at trap
    contradiction
  · exact fun _ _ _ => sourceAtExec launch started
  · intro t work found exiting
    rw [phase found] at exiting
    contradiction
  · intro last status _ observed
    simp at observed
  · exact fun _ _ _ => output
  · exact fun _ _ _ => files

/-- The actual exec starts both the prefix and the relation used by the next selected turn. -/
theorem seedWalk {b req weights run loaded joint}
    (launch : runqLaunch gateElf b req weights run loaded) (started : run.jointStart = some joint)
    (cpu : ProfileEntry run.tid run.sink soloPorts.sink userReads (LiveFiles run.tid 7) joint loaded)
    (output : SinkPair run.sink joint loaded) (files : FilePair run joint loaded) :
    ProjectionPrefix run joint loaded [] [] loaded ∧ NextSource run [] joint loaded :=
  ⟨seed launch started,seedSource launch started cpu output files⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
