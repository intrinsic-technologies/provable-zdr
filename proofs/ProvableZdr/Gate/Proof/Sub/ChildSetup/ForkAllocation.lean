import ProvableZdr.Gate.Proof.Pid1Prov.ForkPipeOrigins
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker.FreshPipe

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Pid1Prov Pid1FdSources

/-- The ID read by the monitor at a successful allocation names the newly
allocated empty kernel pipe. Both descriptor slots hold its full descriptions. -/
theorem allocation_pipe {h s w pre e tail i n q id}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ e :: tail) (alloc : PipeAllocationAt pre e i n q id) :
    id = e.before.external.freshPipe ∧ e.after.external.pipe? id = some {} ∧
      ∃ rd wr, rd < wr ∧ descriptorFile? e.after pid1 rd = some (Llama2c.pipeFile id 0) ∧
        descriptorFile? e.after pid1 wr = some (Llama2c.pipeFile id 1) := by
  obtain ⟨c,bytes,file,seen,tid,nr,zero,read,opened,target⟩ := alloc.descriptor
  obtain ⟨v,prior⟩ := inv_at inv cut
  have earlier := src_at src cut
  obtain ⟨_,after,atSource⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src cut
  have step := step_at inv cut
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · have pending := Contracts.Attempt.call_reply dec seen
    rw [tid] at pending
    obtain ⟨call,found,num,args,_⟩ := pending
    have number : Engine.syscallNumber call.entry.context = 293 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
    obtain ⟨_,which,_,prep,_⟩ := PipeSlots.pending_allocation prior earlier call number
    obtain ⟨call',found',_,buf,flags,_⟩ := prep.call
    cases Option.some.inj (found'.symm.trans found)
    rcases e with ⟨before,d,u,es⟩
    change d = .reply a at dec
    subst d
    obtain ⟨solo,_⟩ := Launch.pipe2_reply_step prior earlier.machine after atSource.machine which.fildes_cases prep step
    have ok : u.regValue .rax = 0 := by
      have eq := zero.symm.trans (Pid1OpenSites.NoChild.reply_result solo call.selected seen)
      exact BitVec.eq_of_toInt_eq (by simpa using (Option.some.inj eq).symm)
    obtain ⟨rd,wr,pair⟩ := forkPair_at_reply prior earlier.machine atSource.machine.fds.1 found number
      (buf ▸ which.fildes_cases) (by rw [flags]; decide) step ok
    obtain ⟨_,_,_,_,installedPair⟩ := pair.tables
    have lt := installedPair.choice.ordered
    have readSlot := pair.files rd
    rw [ite_eq_right (Nat.ne_of_lt lt),ite_eq_left rfl] at readSlot
    have writeSlot := pair.files wr
    rw [ite_eq_left rfl] at writeSlot
    rw [args] at read
    have content := Pid1OpenSites.Marker.memory_of_taskBytes pair.words read
    have small := pair.range
    have fd := Pid1OpenSites.Marker.little_leBytes4 (rd := rd) (by omega)
    rw [content,fd,readSlot] at opened
    cases Option.some.inj opened
    have ident := OpenTarget.pipe.inj target
    exact ident ▸ ⟨rfl,pair.pipe,rd,wr,lt,readSlot,writeSlot⟩
  · obtain ⟨_,task,entry,wait,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec seen
    rw [tid] at found
    exact ((fdCallsAt prior earlier).notBlocked _ _ _ found blocked (by rw [← num,nr]; decide)).elim

end ProvableZdr.Gate.Proof.Sub.ChildSetup
