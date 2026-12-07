import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryCaller
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryPeerRetry
import ProvableZdr.Gate.Contracts.Wire.ReadWaitChildFrame

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs

def NoStaleWait (k : KernelData) : Prop :=
  ∀ (t : Task) (e : SyscallEntry) (a u : BitVec 64), k.task? pid1 = some t →
    t.phase ≠ .blocked e (.child .stalePid a u)

theorem NoStaleWait.boot {b s} (loaded : sBoot installed gateElf b = some s) : NoStaleWait s.external := by
  obtain ⟨task,row,phase⟩ := (boot_pid1_process loaded).2
  intro t e a u found bad
  cases Option.some.inj (row.symm.trans found)
  rw [phase] at bad; contradiction

theorem NoStaleWait.of_phases {k u : KernelData} (old : NoStaleWait k)
    (kept : (u.task? pid1).map Task.phase = (k.task? pid1).map Task.phase) : NoStaleWait u := by
  intro t e a b row bad
  rw [row,Option.map_some,bad] at kept
  obtain ⟨o,was,phase⟩ := Option.map_eq_some_iff.mp kept.symm
  exact old o e a b was phase

private theorem NoStaleWait.of_waits {k u : KernelData} (old : NoStaleWait k)
    (kept : Coverage.WaitsKept k u) : NoStaleWait u := by
  intro t e a b row bad
  obtain ⟨o,was,phase⟩ := kept pid1 e _ ⟨t,row,bad⟩
  exact old o e a b was phase

/-- Only a peer reply still needs a frame for a newly stale selector. A parent's own
reply creates a fresh selector, and its retry preserves the selector originally supplied. -/
theorem noStale_step_of_peer_reply {h s cursor u d es next} (inv : Invariant installed h s cursor)
    (mi : MachineInv s) (src : KernelStop h s) (dst : KernelStop next u)
    (old : NoStaleWait s.external) (step : Engine.step P s d = .next u es)
    (peerReply : ∀ a, d = .reply a → s.external.current ≠ some pid1 → NoStaleWait u.external) :
    NoStaleWait u.external := by
  cases d with
  | run i => exact old.of_waits (Coverage.WaitsKept.run mi step)
  | schedule tid => exact old.of_waits (KernelFrame.schedule mi step).rows.waits
  | network id event =>
    obtain ⟨tasks,_,_,_⟩ := network_child_tables step
    exact old.of_phases (by simp only [KernelData.task?,tasks])
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (KernelFrame.accepted mi step).elim
  | reply a =>
    by_cases cur : s.external.current = some pid1
    · intro t e addr usage row bad
      have nr := (dst.pid1WaitArgs row bad).1
      obtain ⟨o,was,pending | ⟨w,blocked⟩ | ⟨c,interrupt⟩⟩ :=
        Contracts.Wire.carried_before_block (Pid1Phase.reply inv mi step) row bad
      · obtain ⟨call,pend,who,entry⟩ := pendingSyscall?_of cur was pending
        obtain ⟨r,ran,done_⟩ := Contracts.Attempt.reply_exec pend (who ▸ mi.seccomp _ _ was) step
        rcases wait4_reply_phase mi call (entry ▸ nr) ran done_ row with user | ⟨_,target,_,_,formed,fresh⟩
        · rw [user] at bad; contradiction
        · cases formed.symm.trans bad; exact fresh rfl
      · obtain ⟨_,facts⟩ := mi.procs
        exact Procs.blocked_off_current facts.tasks was blocked cur
      · have good := (mi.pid1.settled _ was).phase
        simp [interrupt,GoodPhase] at good
    · exact peerReply a rfl cur
  | resume tid a =>
    by_cases parent : tid = pid1
    · subst tid
      intro t e addr usage row bad
      have nr := (dst.pid1WaitArgs row bad).1
      obtain ⟨_,_,prev,en,w,_,_,was,ph,_,_,_⟩ := (KernelFrame.resume mi step).trace
      obtain ⟨o,hit,carried⟩ := Contracts.Wire.carried_before_block (Pid1Phase.resume inv mi step) row bad
      cases Option.some.inj (hit.symm.trans was)
      have eq : en = e := by
        rw [ph] at carried
        rcases carried with p | ⟨r,p⟩ | ⟨c,p⟩ <;> cases p; rfl
      subst e
      obtain ⟨target,b,v,rfl⟩ := src.child_of_blocked_wait4 was ph nr
      rcases wait4_resume_phase mi was ph step row with ⟨ctx,parked⟩ | ⟨en,code,intr⟩ | ⟨en,blocked⟩
      · rw [parked] at bad; contradiction
      · rw [intr] at bad; contradiction
      · cases blocked.symm.trans bad
        exact old _ _ _ _ was ph
    · exact old.of_phases (PeerWait.resume_phase mi parent step)

end ProvableZdr.Gate.Proof.Extra.KernelStop
