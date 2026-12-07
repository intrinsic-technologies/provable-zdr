import ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
import ProvableZdr.Gate.Proof.Sub.KfFields.WriteHistory

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
open Spec Spec.Gate LinuxUser LinuxUserProofs ForkHistory KernelFrame Contracts.Reply

/-- A write's open description still has an allowed target in the successor. -/
def WriteTargetsKept (s u : KernelState) : Prop :=
  ∀ {t n fd target}, s.external.task? pid1 = some t → descriptorId s pid1 n = some fd →
    (∃ f, s.external.openFiles.openFiles.get? fd = some f ∧ f.target = target) → Pid1WriteTargetAt n target →
    ∃ g, u.external.openFiles.openFiles.get? fd = some g ∧ Pid1WriteTargetAt n g.target

theorem WriteTargetsKept.of_fds {s u : KernelState} (frame : Pid1FdsEq s.external u.external) :
    WriteTargetsKept s u := by
  intro b n fd target row slot open_ good
  simp only [descriptorId,row,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at slot
  obtain ⟨tab,table,d,entry,rfl⟩ := slot
  obtain ⟨f,hit,rfl⟩ := open_
  obtain ⟨g,now,_,kind⟩ := frame.openForth _ _ _ _ _ row table entry hit
  exact ⟨g,now,(privconst% ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
    ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors.writeClass) kind good⟩

private theorem blocked_slot {s : KernelState} {t e w} (mi : MachineInv s) (writes : WriteSlots s)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked e w)
    (nr : Engine.syscallNumber e.context = 1) :
    let n := ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat
    ∃ fd target, WriteFdView s e n fd target ∧ Pid1WriteTargetAt n target ∧ descriptorId s pid1 n = some fd := by
  obtain ⟨fd,head,slot⟩ := writes found phase nr
  obtain ⟨id,target,view,good⟩ := mi.fds.writeBlocked ⟨t,w,fd,found,phase,nr,head⟩
  cases Option.some.inj (head.symm.trans (view.blocked t w found phase))
  exact ⟨_,_,view,good,slot⟩

theorem passive_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (socket : OwnsWait s.external) (writes : WriteSlots s) (passive : s.external.current ≠ some pid1)
    (ids : SlotIdsKept s u) (targets : WriteTargetsKept s u)
    (step : Engine.step P s (.reply answers) = .next u es) : Pid1CallFds u := by
  have waits := passive_waits inv mi passive step
  refine ⟨⟨?_,?_⟩,fun n => ⟨Pid1NsmIoctlCore.reply inv mi step,?_⟩,ForkPipeStatuses.reply inv mi step⟩
  · rintro e n ⟨t,found,ph,nr,arg⟩
    obtain ⟨b,row,kept | ⟨_,parked⟩⟩ := (Pid1Phase.reply inv mi step).task t found
    case inr => cases ph.symm.trans parked
    rw [ph] at kept
    have before : ∃ fd target, WriteFdView s e n fd target ∧ Pid1WriteTargetAt n target ∧
        descriptorId s pid1 n = some fd := by
      rcases kept with pending | ⟨reason,blocked⟩
      · obtain ⟨fd,target,view,good⟩ := mi.fds.writePending ⟨b,row,pending,nr,arg⟩
        exact ⟨fd,target,view,good,view.pending _ row pending⟩
      · subst n
        exact blocked_slot mi writes row blocked nr
    obtain ⟨fd,target,view,good,slot⟩ := before
    obtain ⟨g,now,kind⟩ := targets row slot view.opened good
    refine ⟨fd,g.target,⟨⟨g,now,rfl⟩,fun _ _ _ => ?_,?_⟩,kind⟩
    · exact ids _ _ slot
    · intro b reason atB blocked
      cases Option.some.inj (found.symm.trans atB)
      cases ph.symm.trans blocked
  · rintro e ⟨t,w,fd,found,ph,nr,head⟩
    obtain ⟨reason,⟨b,was,prior⟩,change⟩ := waits.waits ⟨t,found,ph⟩
    obtain ⟨id,target,view,good,slot⟩ := blocked_slot mi writes was prior nr
    have beforeHead : reason.references.head? = w.references.head? := by cases change <;> rfl
    cases Option.some.inj (head.symm.trans (beforeHead ▸ view.blocked _ _ was prior))
    obtain ⟨g,now,kind⟩ := targets was slot view.opened good
    exact ⟨fd,g.target,.of_blocked found ph head ⟨g,now,rfl⟩ _,kind⟩
  · intro t e it found inWait
    obtain ⟨table,fd,d,row,slot,id⟩ := owns_of_waits socket ids waits found inWait
    exact ⟨t.fileTable,table,fd,d,row,slot,id⟩

/-- Earlier child replies supply only descriptor IDs. The current reply also
supplies the target of each retained write description. -/
theorem calls_step_reply_of_slots {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (archive : ∀ e ∈ h, MachineInv e.before)
    (back : ∀ e ∈ h, ∀ a, e.decision = .reply a → e.before.external.current ≠ some pid1 →
      SlotIdsKept e.before e.after)
    (current : s.external.current ≠ some pid1 → SlotIdsKept s u ∧ WriteTargetsKept s u)
    (step : Engine.step P s (.reply answers) = .next u es) : Pid1CallFds u := by
  by_cases parent : s.external.current = some pid1
  · rcases Coverage.reply_cases mi.seccomp step with ⟨_,_,notify,_⟩ | ⟨tid,cur,branch⟩
    · obtain ⟨_,facts⟩ := mi.procs
      simp [KernelData.notifyParent,facts.noNotification] at notify
    · cases Option.some.inj (parent.symm.trans cur)
      rcases branch with ⟨call,r,pending,ran,done_⟩ | ⟨t,work,r,found,phase,ran,done_⟩ |
        ⟨t,r,found,phase,ran,done_⟩ | ⟨t,ctx,addr,r,found,phase,ran,done_⟩
      · exact (active_reply inv mi pending ran done_ step).1
      all_goals
        have settled := (mi.pid1.settled _ found).phase
        rw [phase] at settled
        exact settled.elim
  · exact passive_reply inv mi (owns_at inv archive back) (WriteSlots.at_state inv archive back) parent
      (current parent).1 (current parent).2 step

theorem calls_step_reply_of_archived_tables {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (archive : ∀ e ∈ h, MachineInv e.before)
    (childTables : ∀ {h' k w' m a es'}, Invariant installed h' k w' → MachineInv k →
      (∀ e ∈ h', MachineInv e.before) →
      k.external.current ≠ some pid1 → Engine.step P k (.reply a) = .next m es' → Pid1FdsEq k.external m.external)
    (step : Engine.step P s (.reply answers) = .next u es) : Pid1CallFds u := by
  apply calls_step_reply_of_slots inv mi archive _ _ step
  · intro e mem a act off
    obtain ⟨n,pos⟩ := List.getElem?_of_mem mem
    obtain ⟨_,prior⟩ := inv.prefix n e pos
    exact .of_fds (childTables prior (archive e mem) (fun x hx => archive x (List.mem_of_mem_take hx)) off (act ▸ reached_edge_step inv.reached mem))
  · intro off
    have frame := childTables inv mi archive off step
    exact ⟨SlotIdsKept.of_fds frame,fun row slot open_ good => WriteTargetsKept.of_fds frame row slot open_ good⟩

end ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
