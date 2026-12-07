import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LoadWords
import ProvableZdr.Gate.Proof.Machine.ModelFiles

/-! # An allocated model inode follows session activation, even when open fails -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Sub.Kept Sub.MTruncate Census CallSetup

private theorem allocating_reply {h s w ans u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply ans) = .next u es) (cur : s.external.current = some pid1)
    (permitted : ∀ c, (Edge.mk s (.reply ans) u es).call = some c → permittedCall installed ⟨s,.reply ans,u,es⟩ c)
    (changed : u.external.fileSystem.nextFile ≠ s.external.fileSystem.nextFile) : Activated h := by
  rcases reply_cases src.machine.seccomp step with ⟨none,_⟩ | ⟨tid,current,which⟩
  · rw [cur] at none; contradiction
  obtain rfl := Option.some.inj (current.symm.trans cur)
  rcases which with ⟨call,r,pending,ran,done_⟩ | ⟨t,_,_,found,phase,_⟩ |
      ⟨t,_,found,phase,_⟩ | ⟨t,_,_,_,found,phase,_⟩
  all_goals try
    have good := (src.machine.pid1.settled t found).phase
    rw [phase] at good
    exact good.elim
  obtain ⟨⟨_,ready,noRestore⟩,_⟩ := ChildCases.handlerKept inv src.machine pending ran
  have copy : Files.CopyFrame r.kernel u.external := by
    cases out : r.outcome with
    | returns v => exact Files.default_complete_frame out ready done_
    | executes ip sp => exact Files.exec_complete_frame out ready done_
    | restores ctx fp => exact (noRestore ctx fp out).elim
    | blocked => exact Files.stopped_complete_frame (.inl out) done_
    | exits => exact Files.stopped_complete_frame (.inr out) done_
  rw [copy.filesystem] at changed
  by_cases nr : (Engine.syscallNumber call.entry.context).toNat = 2
  · have num : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq nr
    rw [num] at ran
    cases creates : (Open.Arguments.decode (Engine.syscallArguments call.entry.context)).toRequest.creates with
    | false =>
      exact (changed ((privconst% ProvableZdr.Gate.Proof.Machine.ModelFiles
        ProvableZdr.Gate.Proof.ModelFiles.dispatchNoCreate) creates ran)).elim
    | true =>
      obtain ⟨_,flags,_⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ModelFiles
        ProvableZdr.Gate.Proof.ModelFiles.pendingCreator) inv src call nr creates
      have ip := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.CreateSlotFree
        ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.create_pc) inv src call num flags
      exact activated_on_arm inv src (here_pending call) ⟨⟨0x4003b0,0x4003c8,[]⟩,by decide +kernel,
        by change 0x4003b0 ≤ (Pid1Prov.savedIssueContext call.entry).RIP.toNat; omega,
        by change (Pid1Prov.savedIssueContext call.entry).RIP.toNat ≤ 0x4003c8; omega,List.nil_prefix⟩
  · obtain ⟨c,observed,pid,num,raw⟩ : ∃ c, (Edge.mk s (.reply ans) u es).call = some c ∧
        c.tid = pid1 ∧ c.nr = (Engine.syscallNumber call.entry.context).toNat ∧
        c.args = Engine.syscallArguments call.entry.context := by simp [Edge.call,cur,pending]
    have allowed := permitted c observed
    have mem := num ▸ replyNumber_of_permitted allowed
    have sock (isSock : (Engine.syscallNumber call.entry.context).toNat = 41) := allowed.2.1 (num.trans isSock)
    have kept := Files.Ref.dispatch_nonOpen_gate_reply mem nr inv.endpoint.noKvm
      (raw := Engine.syscallArguments call.entry.context)
      (fun eq => raw ▸ (sock eq).2) (by simpa using ran)
    exact (changed (kept.1.step ⟨src.extra.modelCursor.refs,src.machine.sockets⟩).1).elim

/-- An absent activation keeps the allocator at its boot value. The allocating
edge must be the creating wrapper, even if it links the inode and returns errno. -/
theorem cursor_before_activation {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (before : ¬ Activated h) : s.external.fileSystem.nextFile = 7 := by
  refine SourceFacts.carriedEdges (X := fun h s => ¬ Activated h → s.external.fileSystem.nextFile = 7)
    ?_ ?_ inv src before
  · intro b t _ boot _
    rw [(Files.boot_files boot).1]
    exact (Files.boot_model_absent _).1
  · intro hist t v d u es prior old ih step facts never
    let e : Edge := ⟨t,d,u,es⟩
    have prev : ¬ Activated hist := fun ⟨x,mem,act⟩ => never ⟨x,List.mem_append_left _ mem,act⟩
    have seven := ih prev
    by_cases wrong : u.external.fileSystem.nextFile = 7
    · exact wrong
    exfalso
    have changed : u.external.fileSystem.nextFile ≠ t.external.fileSystem.nextFile := fun eq => wrong (eq.trans seven)
    rcases facts.files.2.2.1 with same | ⟨_,_,actor⟩
    · exact changed same
    cases d with
    | run i => exact changed (congrArg FileSystem.nextFile (Files.run_default_frame FrameProofs.generatedPlatformFrame
        old.machine.pid1.pid1Process old.machine.defaultActions step).filesystem)
    | schedule tid => exact changed (congrArg FileSystem.nextFile (Files.schedule_default_frame
        (.of_process old.machine.pid1.pid1Process old.machine.defaultActions) step).filesystem)
    | resume tid ans => exact changed (ModelFiles.fixed_files_resume prior old step).1
    | reply ans => exact prev (allocating_reply prior old step actor facts.permitted changed)
    | _ => cases actor

theorem activated_of_inode {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (present : (s.external.fileSystem.metadata.get? 7).isSome = true) : Activated h := by
  by_cases never : Activated h
  · exact never
  exfalso
  have small := src.extra.modelCursor.refs.tree.metaKeys 7 (Std.TreeMap.mem_keys.mpr
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr present))
  rw [cursor_before_activation inv src never] at small
  exact Nat.lt_irrefl _ small

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
