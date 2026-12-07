import ProvableZdr.Gate.Proof.Sub.Pid1Table.CloseSites

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census Census.Prov CallSetup
open Sub.Pid1FdSources Sub.Kept Sub.Pid1OpenSites

/-- Recover an instruction with a unique measured predecessor. The idle suffix
keeps the actual processor context and contains no successful close. -/
theorem prev_instruction {p q : BitVec 64} {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP = p)
    (incoming : incomingOnly p.toNat [q.toNat] = true)
    (returns : Coverage.syscallRows.all (fun r => r.1 + 2 != p.toNat) = true)
    (ordinary : q ∉ syscallPCs) (away : p ≠ 0x400232) :
    ∃ pre e tail v i, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧ SourceFacts pre e.before ∧
      e.decision = .run i ∧ Control.selected e.before ∧ e.before.RIP = q ∧
      Engine.step P e.before (.run i) = .next e.after e.events ∧
      ThreadContext.capture s = ThreadContext.capture e.after ∧ pid1FdLedger h = pid1FdLedger pre ∧
      ∀ x ∈ tail, ∀ n, ¬ ClosedSlot n x := by
  obtain ⟨pre,e,tail,i,cut,dec,on,hit,set,idle⟩ :=
    setter_own inv src sel (pc ▸ incoming) (pc ▸ returns)
  obtain ⟨v,prior⟩ := inv_at inv cut
  have ip : e.before.RIP = q := BitVec.eq_of_toNat_eq (List.mem_singleton.mp hit)
  have ran := step_at inv cut
  rw [dec] at ran
  have active : Control.selected e.after := by
    rcases pid1_run_row_or_syscall prior on ran with row | ⟨_,_,_,_,call⟩
    · exact ⟨row.current.trans on.1,row.task ▸ on.2⟩
    · exact (ordinary (ip ▸ call.site)).elim
  refine ⟨pre,e,tail,v,i,cut,prior,src_at src cut,dec,on,ip,ran,
    Option.some.inj (set.symm.trans (Control.activeContext active.1 active.2)),?_,?_⟩
  · rw [idle_ledger inv src cut idle (Control.activeContext sel.1 sel.2)]
    exact pid1FdLedger_snoc_other (by simp [fdReply,dec])
  intro x member n close
  obtain ⟨g,rest,split⟩ := List.append_of_mem member
  have full : h = (pre ++ e :: g) ++ x :: rest := by simp [cut,split]
  obtain ⟨_,before⟩ := inv_at inv full
  obtain ⟨_,_,call,_,_,rip,_,_⟩ := close_site_of_event before (src_at src full) close
  have same := Here.unique (here_pending call) (.inl (idle x member).1)
  exact away (pc ▸ (congrArg ThreadContext.RIP same).symm.trans rip)

end ProvableZdr.Gate.Proof.Sub.Pid1Table
