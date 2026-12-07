import ProvableZdr.Gate.Proof.Sub.ChildExec.CloseNumber
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Sub.Pid1OpenSites Extra.ChildTrack ForkHistory

/-- A held reader of a pipe distinct from the input occupies none of the three
slots PID 1 can close while the child is live. -/
theorem protectedReader (frame : Pid1FdsFrame) {h s w pre fork tail tid p pipe}
    (inv : Invariant installed h s w) (split : h = pre ++ fork :: tail)
    (birth : Birth pre fork tid p) (distinct : p.input ≠ pipe)
    (held : Sub.ExecIsolation.LedgerReads (pre ++ [fork]) pipe) :
    ∃ n, n ∉ [2,5,7] ∧ ∃ g, pid1FdLedger (pre ++ [fork]) n = some g ∧
      g.target = .pipe pipe ∧ g.Readable := by
  obtain ⟨n,g,slot,target,reads⟩ := held
  refine ⟨n,?_,g,slot,target,reads⟩
  rw [pid1FdLedger_snoc_other (Sub.ExecIsolation.fork_not_fd birth)] at slot
  obtain ⟨v, cut⟩ := inv.prefix pre.length fork (by rw [split]; simp)
  rw [split,List.take_left] at cut
  have src := cut.sourceFacts
  obtain ⟨args,seen⟩ := birth.2.2.1
  obtain ⟨call,pending,num,_⟩ := birth.2.2.2.1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have copy : ForkCopies fork.before fork.after tid call := by
    have step := (CallSetup.last_segment (split ▸ inv.reached)).1
    rcases fork_observation_origin seen rfl rfl with ⟨a,decision,_⟩ | ⟨_,t,en,wait,_,hit,blocked,_⟩
    · rcases fork with ⟨s,d,u,es⟩
      change d = .reply a at decision
      subst d
      exact forkCopies_of_reply cut src.machine pending num step seen
    · cases Option.some.inj (row.symm.trans hit)
      rw [phase] at blocked
      contradiction
  have here : Sub.Kept.Here fork.before (Pid1Prov.savedIssueContext call.entry) :=
    .inr ⟨call.task,call.entry,row,.inl phase,rfl⟩
  have ip : (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x400214 := by
    obtain ⟨pc,ret,regs,_⟩ := src.machine.pid1Ctx.pending row phase
    change (call.entry.returnPoint.rip - 2).toNat = _
    rw [ret]; change (pc + 2 - 2).toNat = _; rw [BitVec.add_sub_cancel]
    exact (by decide : ∀ r ∈ Coverage.syscallRows, r.2 = 57 → r.1 = 0x400214) _ regs.row (by rw [num]; rfl)
  have bss : Sub.Pid1FdSources.BssFdStepSrc := fun before origin =>
    Sub.Kept.SlotLoose.bssFdSlotsStep_of_spill Pid1Prov.outputSpill before origin.machine
  have «ends» := Sub.Pid1FdSources.parentEnds_in_fork_wrapper frame bss cut src here (by rw [ip]; decide) (by rw [ip]; decide)
  have agrees := ledgerAt cut src.prefixMachine frame
  obtain ⟨f,atParent,status,kept⟩ := agrees.held n g slot
  rw [target] at kept
  have atChild := (copy.descriptors n).1.trans atParent
  obtain ⟨_,_,_,_,_,_,_,_,_,_,input,output,_⟩ := birth
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl | rfl | rfl)
  · cases Option.some.inj (atChild.symm.trans input)
    exact distinct (OpenTarget.pipe.inj (Sub.ExecIsolation.pipe_kept kept))
  · cases Option.some.inj (atChild.symm.trans output)
    have bad := Sub.ExecIsolation.readable_congr status reads
    exact (by decide : ¬ ((1 : BitVec 32).toNat % 4 = 0 ∨ (1 : BitVec 32).toNat % 4 = 2)) bad.2
  · obtain ⟨writer,id,atSeven,_,mode⟩ := ends.writer.slot
    cases Option.some.inj (slot.symm.trans atSeven)
    unfold OpenFile.Readable OpenFile.hasFlag at reads
    rw [mode] at reads
    exact (by decide : ¬ ((1 : BitVec 32).toNat % 4 = 0 ∨ (1 : BitVec 32).toNat % 4 = 2)) reads.2

/-- A held reader of the output is separate from the input reader and from both writer
slots at the fork. These are exactly the slots PID 1 closes while the child is live. -/
theorem forkReader (frame : Pid1FdsFrame) (base : Sub.ExecIsolation.Pid1ReadsAtFork)
    {h s w pre fork tail tid p} (inv : Invariant installed h s w)
    (split : h = pre ++ fork :: tail) (birth : Birth pre fork tid p) :
    ∃ n, n ∉ [2,5,7] ∧ ∃ g, pid1FdLedger (pre ++ [fork]) n = some g ∧
      g.target = .pipe p.output ∧ g.Readable :=
  protectedReader frame inv split birth birth.2.2.2.2.2.2.1 (Sub.ExecIsolation.fork_anchor frame base inv split birth)

end ProvableZdr.Gate.Proof.Sub.ChildExec
