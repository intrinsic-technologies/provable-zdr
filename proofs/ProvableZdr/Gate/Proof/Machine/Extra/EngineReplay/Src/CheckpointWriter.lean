import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.Proof.Sub.MTruncate.LiveOpen
import ProvableZdr.Gate.Proof.Files.ModelOpenKernel
import ProvableZdr.Gate.Proof.Files.OpenTables
import ProvableZdr.Gate.Proof.Files.PrivateReturn
import ProvableZdr.Gate.Proof.Files.ForkHistory
import ProvableZdr.Gate.Contracts.Cleanup.History

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open Proof.Files

/-- An exclusive create cannot replace a populated inode. Its stack-growth retry and
the common return path preserve every backing page already held by inode 7. -/
private theorem exclusiveQuiet {h : List Edge} {e : Edge} {c : Call} (src : SourceFacts h e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (flags : c.args.arg2 = 0x800c1) (present : (e.before.external.fileSystem.contents.get? 7).isSome = true) :
    UnchangedModel e := by
  obtain ⟨s,d,u,es⟩ := e
  rcases Contracts.Attempt.call_cases call with ⟨answers,decision,_⟩ | ⟨answers,decision⟩
  · change d = .reply answers at decision
    subst d
    obtain ⟨r,dispatch,done_⟩ := pid1_dispatch src.machine.pid1.pid1Process step call pid
    rw [nr] at dispatch
    obtain ⟨tasks,_,v,returned⟩ := open_dispatch_tables dispatch
    have live (t : Task) (found : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseq = none := by
      have before : s.external.task? pid1 = some t := by simpa only [KernelData.task?,tasks] using found
      exact ⟨src.machine.pid1.pid1Quiet.not_pending before,src.machine.childCalls.rseq pid1 t before⟩
    have frame := quiet_return_unregistered (protectedPage := fun _ => True) returned live done_
    obtain ⟨row,bytes⟩ := ModelOpen.model_open_dispatch flags present dispatch
    refine ⟨?_,?_⟩
    · change s.external.fileSystem.contents.get? 7 = u.external.fileSystem.contents.get? 7
      rw [frame.tree,row]
    · intro content found p member off small
      have alloc : p < s.external.backing.nextPage := by
        cases content with
        | unknown _ => cases member
        | known n pages =>
          obtain ⟨⟨i,q⟩,cell,rfl⟩ := List.mem_map.mp member
          exact (src.machine.file7.vm n pages found).layout.allocated (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp cell)
      change s.external.backing.read p off = u.external.backing.read p off
      rw [frame.bytes p trivial off small,bytes p alloc off small]
  · change d = .resume c.tid answers at decision
    subst d
    obtain ⟨_,_,_,_,found,phase,number,_⟩ := Contracts.Attempt.call_resume rfl call
    rw [pid] at found
    exact absurd (number.symm.trans nr) (src.extra.stop.pid1_open_not_blocked found phase)

private theorem execHasTask {e : Edge} {tid : Tid} (hit : executed e tid = true) :
    ∃ t, e.before.external.task? tid = some t := by
  cases found : e.before.external.task? tid with
  | some t => exact ⟨t,rfl⟩
  | none =>
    rcases e with ⟨s,d,u,es⟩
    cases d <;> simp [executed,found,Id.run] at hit

private theorem keepThrough {s xs u} (path : CallSetup.DispatcherPath s xs u)
    (present : (s.external.fileSystem.contents.get? 7).isSome = true)
    (next : ∀ x ∈ xs, (x.before.external.fileSystem.contents.get? 7).isSome = true → UnchangedModel x) :
    ∀ x ∈ xs, UnchangedModel x := by
  induction path with
  | nil => simp
  | cons _ _ _ ih =>
    have kept := next _ List.mem_cons_self present
    exact List.forall_mem_cons.mpr ⟨kept,ih (kept.1 ▸ present) (fun x m => next x (List.mem_cons_of_mem _ m))⟩

/-- Frames the checkpoint along the post-exec suffix while the recorded child still
has a task at the source. Physical presence rules out a cleanup truncate after a failed wait. -/
theorem liveCheckpointWriterFrame {h j w tid pre exec tail}
    (inv : Invariant installed h j w) (src : SourceFacts h j)
    (outstanding : outstandingChild h = some tid) (alive : (j.external.task? tid).isSome = true)
    (cut : h = pre ++ exec :: tail) (hit : executed exec tid = true)
    (initial : (exec.after.external.fileSystem.contents.get? 7).isSome = true) :
    ∀ edge ∈ tail, UnchangedModel edge := by
  obtain ⟨lower,_,_⟩ := ChildFds.engine_fork_origin inv outstanding
  have different : tid ≠ pid1 := by intro eq; have one : tid.val = 1 := congrArg Tid.val eq; omega
  obtain ⟨t,has⟩ := execHasTask hit
  obtain ⟨v,atExec⟩ := inv.prefix pre.length exec (by rw [cut]; simp)
  have atExec : Invariant installed pre exec.before v := by simpa [cut] using atExec
  have gone := Sub.MTruncate.truncateGone_of_region inv src
  apply keepThrough (CallSetup.last_segment (cut ▸ inv.reached)).2 initial
  intro edge member present
  obtain ⟨front,back,tailAt⟩ := List.append_of_mem member
  let before := pre ++ (exec :: front)
  have whole : h = before ++ edge :: back := by simp [before,cut,tailAt,List.append_assoc]
  have index : h[before.length]? = some edge := by rw [whole]; simp
  have step := reached_edge_step inv.reached (List.mem_of_getElem? index)
  have earlier := src.earlier whole
  rcases (inv.edges edge (List.mem_of_getElem? index)).files.1 with unchanged | ⟨c,call,pid,how⟩
  · exact unchanged
  rcases how with ⟨nr,flags,_⟩ | ⟨nr,f,fd,target⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at flags
    rcases flags with create | truncate
    · exact exclusiveQuiet earlier step call pid nr (BitVec.eq_of_toNat_eq create) present
    · rcases Contracts.Attempt.call_cases call with ⟨a,reply,_⟩ | ⟨a,resume⟩
      · have flags : c.args.arg2 = 0x80201 := BitVec.eq_of_toNat_eq truncate
        have out := Sub.MTruncate.outstanding_at_truncate inv index call pid nr flags a reply outstanding
        have absent := gone _ _ a c tid index reply call pid nr flags out
        simp [absent] at alive
      · obtain ⟨_,_,_,_,found,phase,number,_⟩ := Contracts.Attempt.call_resume resume call
        rw [pid] at found
        exact absurd (number.symm.trans nr) (earlier.extra.stop.pid1_open_not_blocked found phase)
  · obtain ⟨_,after⟩ := Cleanup.archived_edge_successor (whole ▸ inv)
    exact (different (model_writer_prefix_only_task (tail := exec :: front) atExec after.endpoint.monitor
      call pid nr fd target has)).elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
