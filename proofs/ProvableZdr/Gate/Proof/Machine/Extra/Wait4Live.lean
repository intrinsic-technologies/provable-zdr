import ProvableZdr.Gate.Proof.Machine.Extra.BlockPause
import LinuxUserProofs.Process.BlockFrame

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem process_bounds {k : KernelData} {id : ProcessId} {proc : Process}
    (valid : k.processesValid = true) (found : k.process? id = some proc) :
    0 < id.val ∧ id.val < pidMaxLimit := by
  letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨by
    intro a b eq
    cases a; cases b
    simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
    exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)⟩
  simp only [KernelData.processesValid, Bool.and_eq_true] at valid
  have row := List.all_eq_true.mp valid.2 (id,proc) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at row
  exact row.1.1.1

/-- Blocking on a particular live child preserves the complete stop field,
including the PID and status pointer needed when the wait is retried. -/
theorem live_wait4_reply_step {h s u answers es proc} (stop : KernelStop h s) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (number : Engine.syscallNumber call.entry.context = Wait4.number)
    (safe : AddressSpace.isUserRange (Engine.syscallArguments call.entry.context).arg2.toNat 4 = true)
    (group : s.external.process? ⟨((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat⟩ = some proc)
    (parent : proc.parentThread = some pid1) (live : proc.exitStatus = none)
    (step : Engine.step P s (.reply answers) = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let raw := Engine.syscallArguments call.entry.context
  let child : Tid := ⟨(raw.arg1.setWidth 32).toNat⟩
  obtain ⟨current,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found phase
  obtain ⟨opts,usage⟩ := regs.1.wait (by rw [number]; rfl)
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨lo,hi⟩ := process_bounds facts.groups group
  change 0 < (raw.arg1.setWidth 32).toNat at lo
  change (raw.arg1.setWidth 32).toNat < pidMaxLimit at hi
  have positive : 0 < (raw.arg1.setWidth 32).toInt := by
    have fit : 2 * (raw.arg1.setWidth 32).toNat < 2^32 := by
      unfold pidMaxLimit at hi
      omega
    rw [BitVec.toInt_eq_toNat_of_lt fit]
    exact_mod_cast lo
  obtain ⟨_,_,rfl⟩ := TwoProcessFrame.wait4_block_frame current found phase (mi.seccomp _ _ found)
    number (by rw [opts]; rfl) positive group parent live step
  let w := Wait.child (.pid child) raw.arg2 raw.arg4
  let suspended := {call.task with phase := Task.Phase.blocked call.entry w}
  let k := s.external.setTask pid1 suspended
  have here : k.task? pid1 = some suspended := by simp [k,task?_setTask]
  have args {v t} : waitArgs v pid1 t call.entry w :=
    ⟨rfl,number,rfl,rfl,usage,safe,child,lo,hi,rfl,.inl rfl⟩
  have parentArgs : ParentWaitArgs call.entry w := ⟨number,rfl,rfl⟩
  unfold TwoProcessFrame.afterBlock
  split
  · apply formed stop call suspended rfl (.inr (.inl ⟨_,_,_,rfl⟩)) args (fun ne => (ne rfl).elim)
      (fun _ => parentArgs) rfl rfl rfl rfl here
    intro id ne; change k.task? id = _; simp [k,task?_setTask,ne.symm]
  · apply formed stop call (Rseq.scheduleRefresh suspended) rfl (.inr (.inl ⟨_,_,_,rfl⟩)) args
      (fun ne => (ne rfl).elim) (fun _ => parentArgs) rfl rfl rfl rfl
    · change (k.modifyTask pid1 _).task? pid1 = _
      simp [task?_modifyTask,here]
    · intro id ne; change (k.modifyTask pid1 _).task? id = _
      simp [task?_modifyTask,k,task?_setTask,ne.symm]

end ProvableZdr.Gate.Proof.Extra.KernelStop
