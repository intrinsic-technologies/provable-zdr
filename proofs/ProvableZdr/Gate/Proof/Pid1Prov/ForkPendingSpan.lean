import ProvableZdr.Gate.Census.Prov.ForkWrapperSpan
import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census.Prov Contracts.Reply

private structure PendingClockSpan (entry : SyscallEntry) (h : List Edge) (s : KernelState) : Prop where
  current : s.external.current = some pid1
  task : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .syscall entry
  zombies : VM.NoExternalZombie s.external
  caller : QuietSpan 0x4037a5 h

private theorem savedForkSpan {entry : SyscallEntry}
    (nr : Engine.syscallNumber entry.context = 57) (ret : entry.returnPoint.rip = 0x400216)
    {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (saved : SavedEntry s entry) : PendingClockSpan entry h s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    obtain ⟨t,found,user⟩ := (boot_pid1_process loaded).2
    obtain ⟨u,hit,phase⟩ := saved
    cases Option.some.inj (hit.symm.trans found)
    rw [user] at phase
    rcases phase with eq | ⟨_,eq⟩ <;> contradiction
  | @snoc hist src d dst es _ step ih =>
    let e : Edge := ⟨src,d,dst,es⟩
    obtain ⟨v,archived⟩ := inv.prefix hist.length e (by simp [e])
    have before : Invariant installed hist src v := by simpa using archived
    have gate : PriorTransfers hist := fun {pre a tail} split =>
      past (pre := pre) (post := tail ++ [e]) (by simp [split,e])
    have localMachine : ∀ a ∈ hist, MachineInv a.before := fun a member =>
      machines a (List.mem_append_left _ member)
    by_cases prior : SavedEntry src entry
    · obtain ⟨cur,⟨t,found,phase⟩,zombies,quiet⟩ := ih before gate localMachine prior
      have passive : ∀ answers, d ≠ .reply answers := by
        intro answers decision
        obtain ⟨call,pending,_,same⟩ := pendingSyscall?_of cur found phase
        obtain ⟨_,_,_,user,_⟩ := fork_reply_returns_user before pending (same ▸ nr) (decision ▸ step)
        obtain ⟨u,hit,tag⟩ := saved
        rw [hit,Option.map_some] at user
        rw [Option.some.inj user] at tag
        rcases tag with eq | ⟨_,eq⟩ <;> contradiction
      obtain ⟨view,noCall,noNsm⟩ :=
        (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward ProvableZdr.Gate.Proof.Launch.pending_nonreply_silent)
          cur found phase zombies passive step
      exact ⟨view.current.trans cur,⟨t,by simpa only [KernelData.task?,view.tasks] using found,phase⟩,
        zombies.of_processes view.processes,quiet.snoc e ⟨noCall,noNsm⟩⟩
    · have interval : EntryInterval (hist ++ [e]) entry hist e [] := ⟨rfl,step,prior,saved,by simp⟩
      obtain ⟨ip,record,back⟩ := interval.issuedSaved before (machines e (by simp [e]))
      obtain ⟨i,decision,on,loc⟩ := parentInstruction_source record
      have pc : src.RIP = 0x400214 := by
        have ipEq := congrArg (fun x : BitVec 64 => x - 2) (back.symm.trans ret)
        rw [BitVec.add_sub_cancel] at ipEq
        exact loc.trans ipEq
      have cut : parentAt src 0x400214 := ⟨_,Control.activeContext on.1 on.2,pc⟩
      obtain ⟨solo,quiet⟩ := forkCallerSpan_at_issue before gate localMachine cut
      change d = .run i at decision
      subst d
      obtain ⟨t,_,actual⟩ := launch_syscall_entry before on (Or.inl pc) i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans actual)
      let next := Syscall.pending src pid1 t i.bits
      let ent := Syscall.entryOf (attemptState src i.bits)
      have found : next.external.task? pid1 = some {t with phase := .syscall ent} := by
        simp [next,Syscall.pending,ent,Syscall.entryOf,task?_setTask]
      obtain ⟨u,hit,tag⟩ := saved
      cases Option.some.inj (hit.symm.trans found)
      have phase : ent = entry := by
        rcases tag with eq | ⟨_,eq⟩
        · exact Task.Phase.syscall.inj eq
        · contradiction
      exact ⟨solo.current,⟨_,found,congrArg Task.Phase.syscall phase⟩,
        solo.zombies.of_processes rfl,quiet.snoc _ ⟨rfl,rfl⟩⟩

/-- The actual caller of the pending parent fork, with only observer-silent edges
through the wrapper and the saved syscall entry. -/
theorem forkCaller_at_pendingFork {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) {call : KernelData.PendingSyscall s.external pid1}
    (_pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57) :
    QuietSpan 0x4037a5 h := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have ret := (src.extra.pendingFork _ _ found phase nr).2.1
  exact (savedForkSpan nr (BitVec.toNat_inj.mp ret) inv src.extra.transfers src.prefixMachine
    ⟨_,found,Or.inl phase⟩).caller

end ProvableZdr.Gate.Proof.Pid1Prov
