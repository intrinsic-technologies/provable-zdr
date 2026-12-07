import ProvableZdr.Gate.Proof.Pid1Prov.ForkBytes
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86.UserProcess CallSetup Census.Prov

private theorem forkSaved {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x400214) (step : Engine.step P s (.run i) = .next u es) :
    ∃ t en, u.external.task? pid1 = some t ∧ t.phase = .syscall en ∧
      en.context.get .rbx = s.regValue .rbx ∧ en.context.get .rsp = s.regValue .rsp ∧
      en.returnPoint.rip.toNat = 0x400216 ∧
      (∀ a, Extra.taskByte u pid1 a = Extra.taskByte s pid1 a) ∧
      (∀ fd, Extra.descriptorCloexec u pid1 fd = Extra.descriptorCloexec s pid1 fd) ∧
      ∀ fd, descriptorFile? u pid1 fd = descriptorFile? s pid1 fd := by
  obtain ⟨task,found,ran⟩ := launch_syscall_entry inv on (Or.inl pc) i
  obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans ran)
  let entry := Syscall.entryOf (attemptState s i.bits)
  have installedTask : (Syscall.pending s pid1 task i.bits).external.task? pid1 =
      some {task with phase := .syscall entry} := by
    simp [Syscall.pending,entry,Syscall.entryOf,task?_setTask]
  refine ⟨_,entry,installedTask,rfl,?_,?_,?_,?_,?_,?_⟩
  · change (Syscall.afterSyscall (attemptState s i.bits)).GPR[_] = s.GPR[_]
    rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ (by decide), Vector.getElem_set_ne _ _ (by decide)]
  · change (Syscall.afterSyscall (attemptState s i.bits)).GPR[_] = s.GPR[_]
    rw [Syscall.afterSyscall_gpr, Vector.getElem_set_ne _ _ (by decide), Vector.getElem_set_ne _ _ (by decide)]
  · unfold entry
    rw [Syscall.entryOf_returnPoint]
    change (s.RIP + 2).toNat = _
    rw [pc]; rfl
  · intro a
    simp only [Extra.taskByte,installedTask,found,bind,Option.bind]
    rfl
  · intro fd
    simp only [Extra.descriptorCloexec,installedTask,found,bind,Option.bind]
    rfl
  · intro fd
    simp only [descriptorFile?,installedTask,found,bind,Option.bind]
    rfl

/-- On the actual fork issue the pending-fork record receives the two descriptor
words, flags and pipe identities supplied by the source setup. -/
theorem forkPendingSetup_at_issue_of_table {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (pc : s.RIP = 0x400214) (nr : s.regValue .rax = 57)
    (setup : Extra.ForkSetupAt s) (step : Engine.step P s (.run i) = .next u es) : Extra.PendingForkAt u := by
  obtain ⟨base,ret,input,output,cloexec,pipes⟩ := setup on pc nr
  obtain ⟨t,en,found,phase,bx,sp,back,bytes,flags,files⟩ := forkSaved inv on pc step
  intro task entry lookup pending _
  obtain rfl := Option.some.inj (found.symm.trans lookup)
  obtain rfl := Task.Phase.syscall.inj (phase.symm.trans pending)
  refine ⟨bx ▸ base,back,sp ▸ fun j small => (bytes _).trans (ret j small),
    fun j small => (bytes _).trans (input j small),fun j small => (bytes _).trans (output j small),?_,?_⟩
  · intro fd flag lookup
    exact cloexec fd flag ((flags fd).symm.trans lookup)
  · intro inf outf a b iFound oFound iTarget oTarget
    exact pipes inf outf a b ((files 2).symm.trans iFound) ((files 5).symm.trans oFound) iTarget oTarget

end ProvableZdr.Gate.Proof.Pid1Prov
