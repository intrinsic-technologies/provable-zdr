import ProvableZdr.Gate.Proof.Sub.KfFields.ParentRaw
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentActiveReply

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
open Spec Spec.Gate LinuxUser LinuxUserProofs ForkHistory KernelFrame

/-- The exit-stage handler can retry stack growth before changing the child's
exit phase. Both the retries and the final release retain the parent's waits. -/
private theorem exit_waits {s : KernelState} {tid t work answers r}
    (mi : MachineInv s) (child : tid ≠ pid1) (cur : s.external.current = some tid)
    (found : s.external.task? tid = some t) (ph : t.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r) :
    ParentRaw.WaitBack s.external r.kernel := by
  obtain ⟨owner,facts⟩ := mi.procs
  let A (k : KernelData) := Procs.ExitGroupCall.Active owner k ∧ k.current = some tid ∧
    k.task? tid = some t ∧ ParentRaw.WaitBack s.external k
  obtain ⟨last,body,eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  apply Walk.retry_exit (P := A) (Q := fun _ k => ParentRaw.WaitBack s.external k) _ _
    (show A s.external from ⟨.of_machine mi facts, cur, found, .refl _⟩) body
  · rintro k id base n perm kind ⟨active,sel,row,waits⟩
    refine ⟨active.grow _ _ _ _ _, ?_⟩
    unfold StackGrowth.grow
    split <;> exact ⟨sel,row,waits.trans (.phase rfl)⟩
  · rintro ctx post out ⟨active,sel,row,waits⟩ raw
    exact waits.trans (ParentRaw.stage active sel row ph child raw)

/-- Every surviving PID-1 wait from an accepted child reply has its saved
entry in the source, including when the child starts or completes an exit stage. -/
theorem passive_waits {h s w u answers es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (passive : s.external.current ≠ some pid1)
    (step : Engine.step P s (.reply answers) = .next u es) : ParentRaw.WaitBack s.external u.external := by
  rcases Coverage.reply_cases mi.seccomp step with ⟨_,_,notify,_⟩ | ⟨tid,cur,branch⟩
  · obtain ⟨_,facts⟩ := mi.procs
    simp [KernelData.notifyParent,facts.noNotification] at notify
  · have child : tid ≠ pid1 := fun eq => passive (eq ▸ cur)
    rcases branch with ⟨c,r,pending,ran,done_⟩ | ⟨t,work,r,found,phase,ran,done_⟩ |
      ⟨t,r,found,phase,ran,done_⟩ | ⟨t,ctx,addr,r,found,phase,ran,done_⟩
    · exact ParentRaw.completed mi pending child ran done_
    · have handled := (Pid1Phase.exit_kept inv mi cur found phase ran).1
      exact (exit_waits mi child cur found phase ran).trans
        (.kept (ScheduleRows.complete handled.2.1 handled.2.2 done_).waits)
    · exact (ChildCases.noExecPhase mi found phase).elim
    · exact .kept (StartFields.completed mi found phase ran done_).waits

/-- Every occupied PID-1 descriptor number keeps its open-file ID. -/
def SlotIdsKept (s u : KernelState) : Prop :=
  ∀ n fd, descriptorId s pid1 n = some fd → descriptorId u pid1 n = some fd

theorem SlotIdsKept.of_fds {s u : KernelState} (frame : Pid1FdsEq s.external u.external) : SlotIdsKept s u := by
  intro n fd slot
  simp only [descriptorId,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at slot ⊢
  obtain ⟨b,was,table,row,d,atNum,rfl⟩ := slot
  obtain ⟨t,found,same,_⟩ := frame.task b was
  obtain ⟨tab,after_,entries,_⟩ := frame.table b table was row
  exact ⟨t,found,tab,same ▸ after_,d,entries ▸ atNum,rfl⟩

theorem OwnSlot.of_ids {s u : KernelState} (ids : SlotIdsKept s u) {b t fd}
    (was : s.external.task? pid1 = some b) (found : u.external.task? pid1 = some t)
    (slot : OwnSlot s.external b fd) : OwnSlot u.external t fd := by
  obtain ⟨table,n,d,row,entry,rfl⟩ := slot
  have hit : descriptorId s pid1 n = some d.openFileId := by
    simp only [descriptorId,was,Option.bind_eq_bind,Option.bind_some,row,entry,Option.pure_def]
  have now := ids _ _ hit
  simp only [descriptorId,found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at now
  obtain ⟨tab,tableAt,desc,atNum,id⟩ := now
  exact ⟨tab,n,desc,tableAt,atNum,id⟩

theorem owns_of_waits {s u : KernelState} (old : OwnsWait s.external) («slots» : SlotIdsKept s u)
    (waits : ParentRaw.WaitBack s.external u.external) : OwnsWait u.external := by
  rintro t e it found (recv | send)
  · obtain ⟨b,was,ph⟩ := waits.exact_wait (w := .socket (.vsock (.receive it))) (fun _ _ => nofun) ⟨t,found,recv⟩
    exact OwnSlot.of_ids «slots» was found (old was (.inl ph))
  · obtain ⟨b,was,ph⟩ := waits.exact_wait (w := .socket (.vsock (.send it))) (fun _ _ => nofun) ⟨t,found,send⟩
    exact OwnSlot.of_ids «slots» was found (old was (.inr ph))

/-- A socket wait starts with a descriptor in PID 1's own table, and subsequent
child replies preserve that descriptor across the archived suffix. -/
theorem owns_at {h s w} (inv : Invariant installed h s w) (sources : ∀ e ∈ h, MachineInv e.before)
    (childTables : ∀ e ∈ h, ∀ a, e.decision = .reply a → e.before.external.current ≠ some pid1 →
      SlotIdsKept e.before e.after) : OwnsWait s.external := by
  apply of_replies inv.reached sources
  intro e mem a act old
  obtain ⟨n,pos⟩ := List.getElem?_of_mem mem
  obtain ⟨_,prior⟩ := inv.prefix n e pos
  have edge := reached_edge_step inv.reached mem
  rw [act] at edge
  have mi := sources e mem
  intro t e' it atTask wait
  by_cases parent : e.before.external.current = some pid1
  · rcases Coverage.reply_cases mi.seccomp edge with ⟨_,_,notify,_⟩ | ⟨tid,cur,branch⟩
    · obtain ⟨_,facts⟩ := mi.procs
      simp [KernelData.notifyParent,facts.noNotification] at notify
    · cases Option.some.inj (parent.symm.trans cur)
      rcases branch with ⟨call,r,pending,ran,done_⟩ | ⟨t,work,r,found,phase,ran,done_⟩ |
        ⟨t,r,found,phase,ran,done_⟩ | ⟨t,ctx,addr,r,found,phase,ran,done_⟩
      · exact (active_reply prior mi pending ran done_ edge).2 atTask wait
      all_goals
        have settled := (mi.pid1.settled _ found).phase
        rw [phase] at settled
        exact settled.elim
  · exact owns_of_waits old (childTables e mem a act parent) (passive_waits prior mi parent edge) atTask wait

end ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
