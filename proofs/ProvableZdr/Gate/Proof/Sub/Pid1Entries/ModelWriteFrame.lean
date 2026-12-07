import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteHeartbeat
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PreparePending

/-! The outstanding scalar write retains the actual wrapper CALL as its top
frame. A child-input return address forces the preparation carrier into its
pending pipe write, whose description resolves to the input pipe. -/
namespace ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Census Census.Prov Contracts.Reply Sub.Pid1FdSources

private theorem pending_frame {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 1) :
    ∃ fr, (callStack h).head? = some fr ∧ fr.length = 5 ∧ fr.edge.before.RIP.toNat ∈ gateDirectSources 0x400160 ∧
      (Engine.syscallArguments call.entry.context).arg1 = fr.edge.before.regValue .rdi ∧
      (Engine.syscallArguments call.entry.context).arg2 = fr.edge.before.regValue .rsi ∧
      (Engine.syscallArguments call.entry.context).arg3 = fr.edge.before.regValue .rdx := by
  obtain ⟨_, found, ph⟩ := pendingSyscall_lookup call
  have saved : SavedEntry s call.entry := ⟨_, found, .inl ph⟩
  have ret := measured_write_return src.machine.pid1Ctx saved (by rw [nr]; rfl)
  obtain ⟨pre,e,tail,interval⟩ := entry_interval inv.reached saved
  obtain ⟨_,prior⟩ := inv_at inv interval.split
  have archive := src.earlier interval.split
  obtain ⟨pc,seen,off⟩ := interval.issuedSaved prior archive.machine
  obtain ⟨i,decision,sel,addr⟩ := parentInstruction_source seen
  have ip : e.before.RIP = 0x40016e := by
    rw [← addr] at off
    exact (BitVec.add_sub_cancel e.before.RIP 2).symm.trans (congrArg (fun x : BitVec 64 => x-2) (off.symm.trans ret))
  have stack : callStack h = callStack pre := by
    rw [interval.split, show pre ++ e :: tail = (pre ++ [e]) ++ tail by simp]
    rw [callStack_quiet,callStack_snoc,stackChange_of_keepPC (by rw [ip]; decide +kernel)]
    · rfl
    · rintro y member ⟨_,_,on⟩
      obtain ⟨t,got,phase⟩ := (interval.continuous y member).1
      rcases phase with a | ⟨wait,a⟩
      · exact Sub.Pid1Stack.noCarries_of_selected on got (.inl a)
      · exact Sub.Pid1Stack.noCarries_of_selected on got (.inr (.inl ⟨wait,a⟩))
  let block := (0x40016e,Wrappers.pre40016e)
  obtain ⟨_,⟨fr,head,len,listed,_,regs⟩,kept⟩ := callerAtIssue (b := block)
    (by decide +kernel) (by decide) prior archive.extra.transfers archive.prefixMachine sel (by rw [ip]; rfl)
  rcases Census.pid1_run_row_or_syscall prior sel (decision ▸ interval.step) with ord | ⟨t,en,got,phase,issued⟩
  · obtain ⟨t,found,a⟩ := interval.after
    exact (interval.before ⟨t,ord.task ▸ found,a⟩).elim
  · obtain ⟨t',got',pending | ⟨wait,blocked⟩⟩ := interval.after
    all_goals cases Option.some.inj (got'.symm.trans got)
    · cases Task.Phase.syscall.inj (pending.symm.trans phase)
      refine ⟨fr,stack ▸ head,len,listed,?_,?_,?_⟩
      all_goals rw [issued.arguments]
      · exact (kept .rdi).trans (regs .rdi (by decide))
      · exact (kept .rsi).trans (regs .rsi (by decide))
      · exact (kept .rdx).trans (regs .rdx (by decide))
    · rw [phase] at blocked; cases blocked

private theorem not_input {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 1)
    {file : OpenFile} (fd : descriptorFile? s pid1 ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some file)
    (target : file.target = .file 7) (fr : CallFrame) (mem : fr ∈ callStack h) (len : fr.length = 5) :
    fr.edge.before.RIP.toNat ≠ 0x403379 := by
  intro here
  have cont : fr.continuation = 0x40337e := by
    unfold CallFrame.continuation
    rw [len, show fr.edge.before.RIP = 0x403379 from BitVec.eq_of_toNat_eq here]; rfl
  have live : ¬ Launch.NoPrepFrames h := fun clean =>
    clean fr mem (by rw [cont]; decide +kernel)
  obtain ⟨_,found,ph⟩ := pendingSyscall_lookup call
  have noSolo : ¬ CryptoBridge.Solo pid1 s := by
    intro solo
    obtain ⟨t,got,user⟩ := solo.user
    cases Option.some.inj (got.symm.trans found)
    rw [user] at ph; cases ph
  have stage : Launch.PrepStage h s := by
    cases Pid1Prov.prepInv_of_source inv src with
    | inPrep st => exact st
    | _ => exact (live (by assumption)).elim
  have pend := Sub.HandlerWalks.pending_of_stage stage noSolo
  have same (c : KernelData.PendingSyscall s.external pid1) : c.entry = call.entry := by
    obtain ⟨_,got,tag⟩ := pendingSyscall_lookup c
    cases Option.some.inj (got.symm.trans found)
    exact Task.Phase.syscall.inj (tag.symm.trans ph)
  cases pend with
  | pipe2 which p _ =>
    obtain ⟨c,_,num,_⟩ := p.call
    rw [same c,nr] at num; cases num
  | close input f _ p =>
    obtain ⟨c,_,num,_⟩ := p.call
    rw [same c,nr] at num; cases num
  | write input f count _ p =>
    obtain ⟨c,_,_,arg,_⟩ := p.call
    rw [same c] at arg
    obtain ⟨g,lookup,kind,_⟩ := p.pipe0.wrExist
    have small : f < 2^32 := Nat.lt_trans p.pipe0.fd0Lt (by decide : 8 < 2^32)
    rw [arg] at fd
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at fd
    cases Option.some.inj (lookup.symm.trans fd)
    rw [kind] at target; cases target

/-- The only outstanding PID-1 write on inode 7 is the WEIGHTS wrapper CALL at 0x4031e9. -/
theorem weights_write_frame {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 1)
    {file : OpenFile} (fd : descriptorFile? s pid1 ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = some file)
    (target : file.target = .file 7) :
    ∃ fr, (callStack h).head? = some fr ∧ fr.length = 5 ∧ fr.edge.before.RIP.toNat = 0x4031e9 ∧
      (Engine.syscallArguments call.entry.context).arg1 = fr.edge.before.regValue .rdi ∧
      (Engine.syscallArguments call.entry.context).arg2 = fr.edge.before.regValue .rsi ∧
      (Engine.syscallArguments call.entry.context).arg3 = fr.edge.before.regValue .rdx := by
  obtain ⟨fr,head,len,sites,a,b,c⟩ := pending_frame inv src call nr
  have live := List.mem_of_head? head
  obtain ⟨listed,_,_,sel,_⟩ := callStack_origin live
  obtain ⟨pre,tail,split⟩ := List.append_of_mem listed
  obtain ⟨_,prior⟩ := inv_at inv split
  have source := src.earlier split
  have two := slot_of_model src.machine.fds.1 fd target
  rw [a] at two
  rw [wrapper_issue_callers.1] at sites
  have site : fr.edge.before.RIP.toNat ∈ ReleasePC.frameWrites ∨
        fr.edge.before.RIP.toNat ∈ [0x40057f, 0x4031e9, 0x403379, 0x405dcd] := by
    simpa only [ReleasePC.frameWrites, List.mem_cons, List.not_mem_nil, or_false, false_or, or_comm,
      or_left_comm, or_assoc] using sites
  refine ⟨fr,head,len,?_,a,b,c⟩
  rcases site with wire | other
  · exact ((privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteOrigin ProvableZdr.Gate.Proof.Pid1Entries.ModelFile.frame_fd)
      prior source sel wire two).elim
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with heart | weight | pipe | child
    · exact (heartbeat_fd prior source sel heart two).elim
    · exact weight
    · exact (not_input inv src call nr fd target fr live len pipe).elim
    · exact (not_child_status prior source sel child).elim

end ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
