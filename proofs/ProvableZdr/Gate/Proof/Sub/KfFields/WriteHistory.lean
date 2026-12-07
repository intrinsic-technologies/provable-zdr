import ProvableZdr.Gate.Proof.Sub.KfFields.WriteSlots
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
open Spec Spec.Gate LinuxUser LinuxUserProofs ForkHistory KernelFrame Contracts.Reply

theorem WriteSlots.active {h s w u es answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) (done_ : Engine.completeSyscall P s pid1 r = .next u es)
    (step : Engine.step P s (.reply answers) = .next u es) : WriteSlots u := by
  intro t e wait found ph nr
  have saved := wait_entry inv mi call found ph step
  have num : Engine.syscallNumber call.entry.context = 1 := saved ▸ nr
  obtain ⟨handled,noExec⟩ := Pid1Phase.handler_kept inv mi pending ran
  have carries : Coverage.Carries t.phase e := .inr (.inl ⟨wait,ph⟩)
  cases out : r.outcome with
  | returns v => exact (clear_return handled.2.1 out done_ _ _ found carries).elim
  | exits => exact (clear_exit out done_ _ _ found carries).elim
  | executes entry sp => exact (noExec rfl entry sp out).elim
  | restores ctx fp => exact (handled.2.2 ctx fp out).elim
  | blocked => exact blocked inv mi call num ran out done_ step found ph nr

theorem WriteSlots.step {h s w u es d} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : WriteSlots s) (childTables : ∀ a, d = .reply a → s.external.current ≠ some pid1 →
      SlotIdsKept s u) (step : Engine.step P s d = .next u es) : WriteSlots u := by
  intro t e wait found ph nr
  cases d with
  | run inputs =>
    exact old.forth (.of_fds (Pid1FdsEq.TablesOpenEq.run mi step).toPid1FdsEq) (.kept (Coverage.WaitsKept.run mi step)) found ph nr
  | schedule tid =>
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    exact old.forth (.of_fds (Pid1FdsEq.TablesOpenEq.schedule ready step).toPid1FdsEq)
      (.kept (ScheduleRows.schedule ready step).waits) found ph nr
  | resume tid answers => exact WriteSlots.resume mi old step found ph nr
  | network id ev => exact old.forth (.of_fds (Pid1FdsEq.pid1FdsEq_network step)) (.kept (Coverage.WaitsKept.network step)) found ph nr
  | trigger id ans => rw [VM.engine_trigger_unarmed id ans mi.timers.unarmed] at step; contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_,facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction
  | reply a =>
    by_cases parent : s.external.current = some pid1
    · rcases Coverage.reply_cases mi.seccomp step with ⟨_,_,notify,_⟩ | ⟨tid,cur,branch⟩
      · obtain ⟨_,facts⟩ := mi.procs
        simp [KernelData.notifyParent,facts.noNotification] at notify
      · cases Option.some.inj (parent.symm.trans cur)
        rcases branch with ⟨call,r,pending,ran,done_⟩ | ⟨b,work,r,row,phase,ran,done_⟩ |
          ⟨b,r,row,phase,ran,done_⟩ | ⟨b,ctx,addr,r,row,phase,ran,done_⟩
        · exact WriteSlots.active inv mi pending ran done_ step found ph nr
        all_goals
          have settled := (mi.pid1.settled _ row).phase
          rw [phase] at settled
          exact settled.elim
    · exact old.forth (childTables a rfl parent) (passive_waits inv mi parent step) found ph nr

theorem WriteSlots.at_state {h s w} (inv : Invariant installed h s w) (sources : ∀ e ∈ h, MachineInv e.before)
    (childTables : ∀ e ∈ h, ∀ a, e.decision = .reply a → e.before.external.current ≠ some pid1 →
      SlotIdsKept e.before e.after) : WriteSlots s := by
  have every (e : Edge) (mem : e ∈ h) (old : WriteSlots e.before) : WriteSlots e.after := by
    obtain ⟨n,pos⟩ := List.getElem?_of_mem mem
    obtain ⟨_,prior⟩ := inv.prefix n e pos
    exact WriteSlots.step prior (sources e mem) old (childTables e mem) (reached_edge_step inv.reached mem)
  suffices go : ∀ {hs state}, Reached installed hs state →
      (∀ e ∈ hs, WriteSlots e.before → WriteSlots e.after) → WriteSlots state from by
        intro t e wait row phase nr
        exact go inv.reached every row phase nr
  intro hs state reach
  induction reach with
  | boot b loaded =>
    obtain ⟨_,parent,row,user⟩ := boot_pid1_process loaded
    intro _ t e w found ph _
    cases Option.some.inj (row.symm.trans found)
    rw [user] at ph
    contradiction
  | @snoc pre k d u es reach run ih =>
    intro local_
    exact local_ ⟨k,d,u,es⟩ (by simp) (ih (fun e mem => local_ e (List.mem_append_left _ mem)))

end ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession
