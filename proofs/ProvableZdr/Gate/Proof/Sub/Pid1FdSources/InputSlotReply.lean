import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCreateSlots
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeSequence

/-! # How descriptor 2 first comes to name a pipe

After the first pair returns, every slot through its writer is occupied.
Consequently the output and marker allocations cannot be the first to put a
pipe into slot 2, even if the request began with holes elsewhere in the table.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Sub.Pid1OpenSites Sub.Kept PipeSlots ForkHistory

private theorem prior_pair_holds_two_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) (late : Bool)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (pc : (Pid1Prov.savedIssueContext call.entry).RIP.toNat = 0x400115)
    (caller : [if late then 0x402c3f else 0x402c2e] <+: callSites h) : pid1FdLedger h 2 ≠ none := by
  obtain ⟨_,_,⟨ret⟩,ok,same,_⟩ := previousPipeReturn bss late inv src (here_pending call) pc caller
  obtain ⟨rd,wr,pair⟩ := ret.chosen ok
  obtain ⟨_,_,_,afterTbl,choice⟩ := pair.tables
  obtain ⟨_,task,table⟩ := Option.bind_eq_some_iff.mp afterTbl
  have lower := pair.range.1
  have order := choice.choice.ordered
  rw [same]
  exact ledgerSome_of_occupied (ret.postAgrees_of_agreement agree) task table (choice.occupiedThrough 2 (by omega))

/-- If slot 2 was pipe-free, a pipe2 reply either keeps it pipe-free or
publishes the newly allocated reader of the input pipe in its first dword. -/
theorem pipe2_input_two_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc) {h s w a u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) («slots» : Pid1FdsSlots u)
    (step : Engine.step P s (.reply a) = .next u es) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 293)
    (old : ModelOpen.NoPipeAt (pid1FdLedger h) 2) :
    ModelOpen.NoPipeAt (pid1FdLedger (h ++ [⟨s,.reply a,u,es⟩])) 2 ∨
      ((Engine.syscallArguments call.entry.context).arg1 = 0x451080 ∧ [0x402c16] <+: callSites h ∧
        pid1FdLedger h 2 = none ∧ u.regValue .rax = 0 ∧ WordAt u 0x451080 2) := by
  have agrees := agree inv src
  obtain ⟨r,v,ran,out,failed | good⟩ := ledger_pipe2 inv src.machine step pending nr agrees
  · exact .inl (fun f p hit => (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCreateSlots
      ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.slot_nonpipe) old (failed.2 2) hit)
  · obtain ⟨rfl,rd,wr,id,fr,fw,low,diff,freeW,_,sr,_,_,sw,_,_,keep⟩ := good
    obtain ⟨pc,which,chain,body,_⟩ := pending_allocation inv src call nr
    obtain ⟨c,found,_,buf,flag,_⟩ := body.call
    have same : c = call := Option.some.inj (found.symm.trans pending)
    subst c
    have args := buf ▸ which.fildes_cases
    have flags : (Engine.syscallArguments call.entry.context).arg2.setWidth 32 = OpenFlags.O_CLOEXEC := by
      rw [flag]; rfl
    have seen : ∃ result, (Edge.mk s (.reply a) u es).call = some ⟨pid1,293,Engine.syscallArguments call.entry.context,result⟩ := by
      simp [Edge.call,call.selected,pending,nr]
    obtain ⟨_,obs⟩ := seen
    obtain ⟨r',ran',done⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step obs rfl
    have same : r' = r := Except.ok.inj (ran'.symm.trans ran)
    subst r'
    have allowed : (Engine.syscallArguments call.entry.context).arg1.toNat ∈ [0x451080,0x451088,0x451090] := by
      rcases args with eq | eq | eq <;> rw [eq] <;> decide
    obtain ⟨_,tasks,_⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeReply
      ProvableZdr.Gate.Proof.Pid1Prov.prepPipeHandler) inv call allowed flags ran
    have beforeTask : s.external.task? pid1 = some call.task := Option.get_mem call.present
    have task : r.kernel.task? pid1 = some call.task := by
      simpa only [KernelData.task?,tasks] using beforeTask
    obtain ⟨ref,returned⟩ := Contracts.Attempt.complete_returns out (fun t hit => by
      cases Option.some.inj (hit.symm.trans task)
      exact ⟨(Cleanup.pid1_signals_quiet inv).not_pending (Option.get_mem call.present),
        Launch.noNotify_of_machineInv src.machine (Option.get_mem call.present)⟩) done
    have zero : u.regValue .rax = 0 := returned ▸ Contracts.Attempt.complete_rax ref.entry 0
    obtain ⟨x,y,pair⟩ := Pid1Prov.forkPair_at_reply inv src.machine «slots» pending nr args flags step zero
    obtain ⟨_,_,before,_,choice⟩ := pair.tables
    obtain ⟨t,task,table⟩ := Option.bind_eq_some_iff.mp before
    obtain ⟨_,_,first,_⟩ := choice.choice
    have vacant := ledgerNone_of_unoccupied agrees task table (lowestFree_spec first).1
    have order := choice.choice.ordered
    have lower := pair.range.1
    have actual := pair.files 2
    have notWriter : 2 ≠ y := by omega
    simp only [ite_eq_right notWriter] at actual
    by_cases isRead : 2 = x
    · subst x
      have firstCall : which = .first := by
        cases which with
        | first => rfl
        | second => exact (prior_pair_holds_two_of_agreement agree bss false inv src call pc chain vacant).elim
        | third => exact (prior_pair_holds_two_of_agreement agree bss true inv src call pc chain vacant).elim
      obtain rfl := firstCall
      have word : WordAt u (Engine.syscallArguments call.entry.context).arg1.toNat 2 := by
        intro j hj
        have byte := pair.words j (by rw [List.length_append]; omega)
        simpa only [List.getElem_append_left hj] using byte
      rw [buf] at word
      exact .inr ⟨buf,chain,vacant,zero,word⟩
    · rw [ite_eq_right isRead] at actual
      obtain ⟨_,fd⟩ := fdReply_of_pipe2 (answers := a) (u := u) (es := es) pending nr
      rw [pid1FdLedger_snoc_call fd]
      exact .inl (fun f p hit => (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelCreateSlots
        ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen.noPipe_state) agrees old f p
        ((kernelDescriptorFile?_eq ..).trans (actual.symm.trans hit)))

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
