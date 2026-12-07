import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.SlotCarry
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.FreshPipe
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PreparedPair
import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeReply
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts Pid1OpenSites

theorem PipeSlot.of_lookup {s fd key f id flags} (keyAt : descriptorId s pid1 fd = some key)
    (lookup : descriptorFile? s pid1 fd = some f) (target : f.target = .pipe id) (status : f.status = flags) :
    PipeSlot s fd key id flags := by
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at lookup
  obtain ⟨t,atT,tbl,row,ent,atEnt,atF⟩ := lookup
  have same : ent.openFileId = key := Option.some.inj (by
    simpa only [descriptorId,atT,row,atEnt,Option.bind_eq_bind,Option.bind_some,Option.pure_def] using keyAt)
  exact ⟨_,_,_,_,atT,row,atEnt,same,same ▸ atF,target,status⟩

/-- Identify the reached allocation site, its successful return and the two installed slots. -/
theorem observedPair {h w e c pipe} (inv : Invariant installed h e.before w)
    («slots» : Pid1FdsSlots e.after) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (who : c.tid = pid1) (created : createdPipe e c = some pipe) :
    ∃ (a : List Answer) (which : Proof.Launch.Pipe2Which) (rd wr : Nat), e.decision = .reply a ∧ e.after.regValue .rax = 0 ∧
      Proof.Launch.PendingPipe2 which.fildes which.retPC e.before ∧
      Pid1Prov.ForkPairReply e.before e.after c.args.arg1.toNat rd wr := by
  have nr : c.nr = 293 := by
    apply Classical.byContradiction
    intro bad
    simp [createdPipe,bad,guard,failure,Alternative.failure] at created
  obtain ⟨_,_,result,_,_,_⟩ := Pid1OpenSites.Marker.created_descriptor nr created
  cases e with | mk s d u es =>
  rcases Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec; subst d
    obtain ⟨ref,pending,num,args,_⟩ := Attempt.call_reply rfl call
    let ref1 : KernelData.PendingSyscall s.external pid1 := who ▸ ref
    have pending1 : s.external.pendingSyscall? pid1 = some ref1 := by cases c; cases who; exact pending
    have number : Engine.syscallNumber ref1.entry.context = 293 := by
      cases c; cases who; exact BitVec.eq_of_toNat_eq (num.symm.trans nr)
    have arguments : c.args = Engine.syscallArguments ref1.entry.context := by cases c; cases who; exact args
    have src := inv.sourceFacts
    obtain ⟨_,which,_,body,_⟩ := Pid1FdSources.PipeSlots.pending_allocation inv src ref1 number
    obtain ⟨other,seen,_,buf,flag,_⟩ := body.call
    cases Option.some.inj (pending1.symm.trans seen)
    have buffers := buf ▸ which.fildes_cases
    have flags : (Engine.syscallArguments ref1.entry.context).arg2.setWidth 32 = Syscalls.Files.OpenFlags.O_CLOEXEC := by rw [flag]; rfl
    have allowed : (Engine.syscallArguments ref1.entry.context).arg1.toNat ∈ [0x451080,0x451088,0x451090] := by
      rcases buffers with eq | eq | eq <;> rw [eq] <;> decide
    have agree := ledgerAt inv src.prefixMachine descriptorFrame
    obtain ⟨r,v,ran,out,_⟩ := ledger_pipe2 inv src.machine step pending1 number agree
    obtain ⟨r',dis,done⟩ := Proof.Files.pid1_dispatch inv.endpoint.pid1Process step call who
    rw [arguments,nr] at dis
    cases Except.ok.inj (dis.symm.trans ran)
    obtain ⟨_,tasks,_⟩ := (privconst% ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeReply
      ProvableZdr.Gate.Proof.Pid1Prov.prepPipeHandler) inv ref1 allowed flags ran
    have beforeTask : s.external.task? pid1 = some ref1.task := Option.get_mem ref1.present
    have task : r.kernel.task? pid1 = some ref1.task := by simpa only [KernelData.task?,tasks] using beforeTask
    have quiet (t : Task) (atT : r.kernel.task? pid1 = some t) : t.signalPending = false := by
      cases Option.some.inj (atT.symm.trans task)
      exact inv.endpoint.pid1Quiet.not_pending beforeTask
    have observed := (Cleanup.completed_reply_observation call out (who ▸ quiet) (who ▸ done)).1
    have vZero : v = 0 := BitVec.toInt_inj.mp (Option.some.inj (observed.symm.trans result))
    subst v
    have zero : u.regValue .rax = 0 := (Cleanup.completed_reply_value out quiet done).2.1
    obtain ⟨rd,wr,pair⟩ := Pid1Prov.forkPair_at_reply inv src.machine «slots» pending1 number buffers flags step zero
    exact ⟨a,which,rd,wr,rfl,zero,body,arguments ▸ pair⟩
  · change d = .resume c.tid a at dec
    subst d
    obtain ⟨_,t,en,wait,found,blocked,nums,_,_⟩ := Attempt.call_resume (e := ⟨s,.resume c.tid a,u,es⟩) rfl call
    have bad := inv.sourceFacts.extra.stop.pid1_blocked_number (who ▸ found) blocked
    rw [show Engine.syscallNumber en.context = 293 from BitVec.eq_of_toNat_eq (nums.symm.trans nr)] at bad
    exact (by decide : (293 : BitVec 64) ∉ [0,1,20,34,42,61,230]) bad |>.elim

/-- The observer's four-byte reader word on an actual pipe2 names the read-only
description on the newly allocated kernel pipe. -/
theorem observedPipeBirth {h w e c bytes key pipe} (inv : Invariant installed h e.before w)
    («slots» : Pid1FdsSlots e.after) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (call : e.call = some c) (who : c.tid = pid1) (created : createdPipe e c = some pipe)
    (memoryAt : memory e.after pid1 c.args.arg1.toNat 4 = some bytes)
    (keyAt : descriptorId e.after pid1 (little bytes) = some key) :
    pipe = e.before.external.freshPipe ∧ PipeSlot e.after (little bytes) key pipe 0 := by
  have nr : c.nr = 293 := by
    apply Classical.byContradiction
    intro bad
    simp [createdPipe,bad,guard,failure,Alternative.failure] at created
  obtain ⟨_,f,result,mem,opened,target⟩ := Pid1OpenSites.Marker.created_descriptor nr created
  rw [who] at mem opened
  cases Option.some.inj (memoryAt.symm.trans mem)
  obtain ⟨_,_,rd,wr,_,_,_,pair⟩ := observedPair inv «slots» step call who created
  have eqBytes := Pid1OpenSites.Marker.memory_of_taskBytes pair.words memoryAt
  obtain ⟨_,_,_,_,installed⟩ := pair.tables
  have ordered := installed.choice.ordered
  have small := pair.range.2
  have fd : little bytes = rd := eqBytes ▸ Pid1OpenSites.Marker.little_leBytes4 (by omega)
  have lookup := pair.files rd
  simp only [ite_eq_right (Nat.ne_of_lt ordered),ite_true] at lookup
  rw [fd] at opened keyAt ⊢
  cases Option.some.inj (lookup.symm.trans opened)
  have same : e.before.external.freshPipe = pipe := OpenTarget.pipe.inj target
  exact ⟨same.symm,PipeSlot.of_lookup keyAt lookup (same ▸ rfl) rfl⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
