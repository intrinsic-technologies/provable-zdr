import ProvableZdr.Gate.Contracts.CallSetup.WrapperRetHistory
import ProvableZdr.Gate.Contracts.CallSetup.WrapperQuietTail

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CryptoBridge X86 X86Proofs

private theorem run_shape {e : Edge} {i} (choice : e.decision = .run i) (empty : e.events = []) :
    e = ⟨e.before,.run i,e.after,[]⟩ := by cases e; simp_all

/-- Backward from the actual getrandom RET to its still-unmatched CALL and
the wrapper's first issue and reply. A returning child-free reply supplies
the idle suffix, with no assumption about which edges were in that suffix. -/
theorem getrandom_matched_continuation {h s w i u es f older} (inv : Invariant installed h s w)
    (sel : Control.selected s) (ip : s.RIP = 0x400157) (step : Engine.step P s (.run i) = .next u es)
    (landed : parentAt u 0x401458) (head : callStack h = f :: older) (saved : SlotSaved s f)
    (top : stackPtr s = f.slot) :
    ∃ pre cs ci cu setup issue delay reply rest answers task entry,
      h = (((pre ++ (⟨cs,.run ci,cu,[]⟩ : Edge) :: setup) ++ issue :: delay) ++ reply :: rest) ∧
      cs.RIP = 0x401453 ∧ Ordinary pid1 cs ci cu ∧
      (∀ e ∈ setup, parentInstruction e ≠ some getrandomPrelude.issue) ∧
      parentInstruction issue = some getrandomPrelude.issue ∧
      (∀ e ∈ delay, ∀ a, e.decision ≠ .reply a) ∧ reply.decision = .reply answers ∧
      reply.before.external.current = some pid1 ∧ reply.before.external.task? pid1 = some task ∧
      task.phase = .syscall entry ∧ Engine.syscallNumber entry.context = getrandomPrelude.number ∧
      entry.returnPoint.rip = 0x400157 ∧
      (Solo pid1 reply.after → reply.after.RIP = 0x400157 → ∀ e ∈ rest, parentInstruction e = none) := by
  obtain ⟨pre,body,v,split,src,caller,_,span,episode,_,_,_,_⟩ := getrandom_ret_history inv sel ip step landed head saved top
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  obtain ⟨_,ci,choice,active,ordinary,direct⟩ := callStack_origin member
  have actual := last_segment (e := f.edge) (split ▸ inv.reached)
  have empty : f.edge.events = [] := (Step.Result.next.inj ((choice ▸ actual.1).symm.trans ordinary.step)).2
  have callShape := run_shape choice empty
  obtain ⟨setup,issue,delay,reply,rest,answers,task,entry,cut,first,record,cur,lookup,_,early,
    decision,owner,old,ph,_,number,ret,_,_,suffix⟩ := episode
  have source (e : Edge) (mem : e ∈ body) : ∃ g, Control.MachineControl g e.before := by
    have inHistory : e ∈ h := split ▸ List.mem_append_right pre (List.mem_cons_of_mem f.edge mem)
    obtain ⟨n,pos⟩ := List.getElem?_of_mem inHistory
    obtain ⟨_,earlier⟩ := inv.prefix n e pos
    exact ⟨_,earlier.endpoint.refined.machine⟩
  have m := src.endpoint.refined.machine
  have solo := dispatcher_solo src.endpoint active (by rw [caller]; decide)
  obtain ⟨row,_,place,_⟩ := gateCallSite_of_length direct
  have enteredSolo := solo.of_tables (row.push m active place ordinary.step).2.2.1
  obtain ⟨taskU,foundU,phaseU⟩ := enteredSolo.user
  have activeU : Control.selected f.edge.after := ⟨enteredSolo.current,by simp [foundU,phaseU,Task.Phase.isUser]⟩
  have addr : relativeBranchAt f.edge.before.RIP.toNat = some getrandomPrelude.entry := by rw [caller]; decide +kernel
  have width : gateCallLength f.edge.before.RIP.toNat = some 5 := by rw [caller]; decide +kernel
  have measured := (direct_call_target m active width ordinary.step (target := f.edge.after.RIP)
    ⟨_,Control.activeContext activeU.1 activeU.2,rfl⟩).2.2
  refine ⟨pre,_,ci,_,setup,issue,delay,reply,rest,answers,task,entry,?_,caller,ordinary,
    first,record,early,decision,owner,old,ph,number,ret,?_⟩
  · rw [split,cut]
    simp only [List.append_assoc,List.cons_append]
    exact congrArg (fun e => pre ++ e :: (setup ++ issue :: (delay ++ reply :: rest))) callShape
  · exact wrapper_reply_rest_idle _ (by simp [measuredPreludes]) span actual.2 cut source enteredSolo
      (Option.some.inj (measured.symm.trans addr)) first record cur lookup ph early decision suffix

end ProvableZdr.Gate.Proof.CallSetup
