import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeReply
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeResume
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeSpan
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Contracts

/-- A parked read with an observed pipe file cannot be a VSOCK receive. The
saved wait operands identify the scalar iterator and bound its length. -/
private theorem saved_read_iterator {h s task entry wait f id}
    (src : SourceFacts h s) (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait)
    (zero : Engine.syscallNumber entry.context = 0)
    (lookup : (wait.references.head?).bind s.external.openFiles.openFiles.get? = some f)
    (target : f.target = .pipe id) :
    ∃ file n, wait = .pipeRead file (Engine.syscallArguments entry.context).arg2 n ∧
      n ≤ (Engine.syscallArguments entry.context).arg3.toNat := by
  have args := src.extra.stop.pid1WaitArgs found phase
  cases wait with
  | pipeRead file addr n =>
    obtain ⟨_,slices,rfl⟩ := args
    obtain ⟨offset,_,limit⟩ := slices _ List.mem_cons_self
    have := Nat.min_le_left (Engine.syscallArguments entry.context).arg3.toNat Syscalls.Files.maxRwCount
    dsimp only at limit
    exact ⟨file,n,rfl,by omega⟩
  | socket sw =>
    exfalso
    cases sw with
    | vsock v =>
      cases v with
      | receive it =>
        have valid := src.extra.stop.sockets.1
        unfold KernelData.socketWaitsValid at valid
        have mem : (pid1,task) ∈ s.external.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
        have ok := List.all_eq_true.mp valid _ mem
        simp only [Task.heldWait,phase] at ok
        simp only [Wait.references,SocketWait.references,List.head?_cons,Option.bind_some,
          Std.TreeMap.get?_eq_getElem?] at lookup
        simp [SocketTable.socketWaitValid,SocketTable.waitSocket?,lookup,target] at ok
      | _ => simp_all [Extra.KernelStop.ParentWaitArgs]
  | _ => simp_all [Extra.KernelStop.ParentWaitArgs]

/-- The two pipe-read facts for every reported PID-1 scalar pipe read. -/
theorem pipeReadReport_of_source (source : ReachedSource) {h s w d u es c f id}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (count : c.args.arg3 ≠ 0) (file : (Edge.mk s d u es).callFile c = some f) (target : f.target = .pipe id) :
    PipeReadEffect s.external u.external id c.args.arg2.toNat c.args.arg3.toNat c.result ∧
      ReadStallFrame s.external u.external c.result := by
  have src := source inv
  rcases Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    obtain ⟨ref,_,number,args,_⟩ := Attempt.call_reply rfl call
    obtain ⟨row,phase,_⟩ := Attempt.ref_task ref
    have span := savedPipeReadSpan Pid1Prov.outputSpill inv src (pid ▸ row) (.inl phase) (number.symm.trans nr)
    exact pipeReport_reply inv src step call pid nr count file target (args ▸ span)
  · have actual : d = .resume pid1 a := dec.trans (congrArg (fun t => Decision.resume t a) pid)
    subst d
    obtain ⟨_,task,entry,wait,found,blocked,number,args,seen⟩ := Attempt.call_resume rfl call
    have lookup : wait.references.head?.bind s.external.openFiles.openFiles.get? = some f := by
      simpa only [Edge.callFile,found,Task.heldWait,blocked,Option.bind_eq_bind,Option.bind_some] using file
    obtain ⟨key,n,rfl,cap⟩ := saved_read_iterator src found blocked (BitVec.eq_of_toNat_eq (number.symm.trans nr)) lookup target
    have atFile : s.external.openFiles.openFiles.get? key = some f := lookup
    have span := savedPipeReadSpan Pid1Prov.outputSpill inv src found (.inr ⟨_,blocked⟩) (number.symm.trans nr)
    rw [args,seen]
    exact pipeReport_resume source inv step found blocked atFile target cap span

theorem pipeReadEdge_of_source (source : ReachedSource) : PipeReadEdge :=
  fun inv step call pid nr count file target => (pipeReadReport_of_source source inv step call pid nr count file target).1

theorem pipeReadStall_of_source (source : ReachedSource) {h s w d u es c f id}
    (inv : Invariant installed h s w) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (count : c.args.arg3 ≠ 0) (file : (Edge.mk s d u es).callFile c = some f) (target : f.target = .pipe id) :
    ReadStallFrame s.external u.external c.result :=
  (pipeReadReport_of_source source inv step call pid nr count file target).2

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
