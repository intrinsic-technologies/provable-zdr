import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PreparedPair
import ProvableZdr.Gate.Proof.Machine.ParentBss
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply

/-! # The bytes copied by PID 1's pipe allocation, including EFAULT -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Sub.Kept Sub.Pid1OpenSites ForkHistory

/-- The actual prefix written to the pipe array, together with every untouched BSS byte. -/
structure PipeCopy (s u : KernelState) (addr : Nat) (bytes : List UInt8) : Prop where
  written : ∀ j (hj : j < bytes.length), Control.gateByte u (addr+j) = some bytes[j]
  outside : ∀ a, Pid1BssAddress a → (∀ j < bytes.length, a ≠ addr+j) →
    Control.gateByte u a = Control.gateByte s a

private theorem PipeCopy.transport {s u t addr bytes} (copy : PipeCopy s u addr bytes)
    (eq : ∀ a, Control.gateByte t a = Control.gateByte u a) : PipeCopy s t addr bytes :=
  ⟨fun j hj => (eq _).trans (copy.written j hj),fun a b away => (eq a).trans (copy.outside a b away)⟩

private theorem of_copy {h s w addr k bytes} (inv : Invariant installed h s w)
    (cur : s.external.current = some pid1) (copy : s.external.copyToUser addr bytes = some k)
    (bss : ∀ j < bytes.length, Pid1BssAddress (addr+j)) : PipeCopy s {s with external := k} addr bytes :=
  ⟨fun _ hj => copyToUser_parent_readback inv cur copy bss hj,
    fun _ range away => (BssStep.copyToUser_parent_outside inv cur copy range away).1⟩

private theorem pair_bounds {L : Ledger} {s : KernelState} {task : Task} {tbl : FileTable}
    {rd wr : Nat} {ent : DescriptorEntry} (agrees : Agrees L s)
    («slots» : Pid1FdsSlots s) (found : s.external.task? pid1 = some task)
    (table : s.external.fileTable? task.fileTable = some tbl)
    (zero : (L 0).isSome = true) (one : (L 1).isSome = true)
    (read : tbl.occupied rd = false) (below : ∀ c < rd, tbl.occupied c = true)
    (write : (tbl.insert rd ent).occupied wr = false) (before : ∀ c < wr, (tbl.insert rd ent).occupied c = true) :
    (2 ≤ rd ∧ rd ≤ 8) ∧ (2 ≤ wr ∧ wr ≤ 9) := by
  have low (n : Nat) (held : (L n).isSome = true) : tbl.occupied n = true := by
    obtain ⟨g,old⟩ := Option.isSome_iff_exists.mp held
    obtain ⟨_,file,_⟩ := agrees.held _ _ old
    exact occupied_of_descriptor found table file
  have high := «slots».2.2.2.2.2.2.2.2
  have free (n : Nat) (bound : 8 ≤ n) : tbl.occupied n = false :=
    agrees.free n (ledgerNone_of_descriptor agrees (high n bound)) task tbl found table
  have r0 : rd ≠ 0 := by rintro rfl; simp [low 0 zero] at read
  have r1 : rd ≠ 1 := by rintro rfl; simp [low 1 one] at read
  have maxR : rd ≤ 8 := Nat.le_of_not_gt fun lt => Bool.noConfusion ((free 8 (by decide)).symm.trans (below _ lt))
  rw [occupied_insert] at write
  have w0 : wr ≠ 0 := by rintro rfl; simp [low 0 zero] at write
  have w1 : wr ≠ 1 := by rintro rfl; simp [low 1 one] at write
  have maxW : wr ≤ 9 := by
    apply Nat.le_of_not_gt
    intro h
    have was := before 9 (by omega)
    simp [occupied_insert,show 9 ≠ rd by omega,free 9 (by decide)] at was
  omega

/-- On failure the kernel may have copied a prefix of either reserved descriptor.
The numbers come from the same lowest-free choices as on successful installation. -/
theorem pipe_copy_at_reply_of_agreement (agree : SourceAgreement) {h s w ans u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 293) (step : Engine.step P s (.reply ans) = .next u es)
    (zero : (pid1FdLedger h 0).isSome = true) (one : (pid1FdLedger h 1).isSome = true) :
    let addr := (Engine.syscallArguments call.entry.context).arg1.toNat
    addr ∈ [0x451080,0x451088,0x451090] ∧
      (PipeCopy s u addr [] ∨ ∃ rd wr n, (2 ≤ rd ∧ rd ≤ 8) ∧ (2 ≤ wr ∧ wr ≤ 9) ∧ n ≤ 8 ∧
        PipeCopy s u addr ((littleEndianBytes rd 4 ++ littleEndianBytes wr 4).take n)) := by
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨_,which,_,ready,_⟩ := PipeSlots.pending_allocation inv src call nr
  obtain ⟨ref,pend,_,buf,_⟩ := ready.call
  have eq : ref = call := Option.some.inj (pend.symm.trans pending)
  subst ref
  have addr : raw.arg1.toNat ∈ [0x451080,0x451088,0x451090] := by
    change (Engine.syscallArguments call.entry.context).arg1.toNat ∈ _
    rw [buf]; cases which <;> decide
  refine ⟨addr,?_⟩
  have bss (j : Nat) (hj : j < 8) : Pid1BssAddress (raw.arg1.toNat+j) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
    unfold Pid1BssAddress; omega
  obtain ⟨c,seen,pid,num,args⟩ : ∃ c, (Edge.mk s (.reply ans) u es).call = some c ∧ c.tid = pid1 ∧
      c.nr = 293 ∧ c.args = raw := by simp [raw,Edge.call,call.selected,pending,nr]
  obtain ⟨r,ran,done⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
  rw [num,args] at ran
  have executed : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) raw ans (Engine.cpuInfo P) = .ok r := by
    rw [nr]; exact ran
  have keep := KernelFrame.handler_completion_gateByte src.machine call pending executed done
  have agrees := agree inv src
  obtain ⟨v,_,_,_,out⟩ := pid1_pipe2_execute inv call.selected inv.endpoint.noKvm agrees.noReserved bss ran
  have found : s.external.task? pid1 = some call.task := Option.get_mem call.present
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨init,got,_,alive,_⟩ := src.machine.pid1.pid1Process.task
  obtain rfl := Option.some.inj (got.symm.trans found)
  obtain ⟨_,_,⟨tbl,table⟩,_⟩ := KernelFrame.task_resources facts.tasks found (by simp [Task.holdsResources,alive])
  rcases out with ⟨_,_,_,same | ⟨rd,wr,n,short,chosen,copy⟩⟩ |
    ⟨_,rd,wr,_,k,chosen,_,copy,spaces,back,tasks,_,_⟩
  · exact .inl (PipeCopy.transport (u := s) ⟨(fun _ bad => by cases bad),fun _ _ _ => rfl⟩
      (fun a => (keep a).trans (by rw [same])))
  · obtain ⟨rf,rl,wf,wl⟩ := chosen call.task tbl found table
    obtain ⟨left,right⟩ := pair_bounds agrees src.machine.fds.1 found table zero one rf rl wf wl
    exact .inr ⟨rd,wr,n,left,right,by omega,(of_copy inv call.selected copy (fun j hj => bss j
      (by rw [List.length_take] at hj; omega))).transport keep⟩
  · obtain ⟨rf,rl,wf,wl⟩ := chosen call.task tbl found table
    obtain ⟨left,right⟩ := pair_bounds agrees src.machine.fds.1 found table zero one rf rl wf wl
    have len : (littleEndianBytes rd 4 ++ littleEndianBytes wr 4).length = 8 := by simp [littleEndianBytes]
    refine .inr ⟨rd,wr,8,left,right,by decide,?_⟩
    rw [List.take_of_length_le (Nat.le_of_eq len)]
    apply (of_copy inv call.selected copy (fun j hj => bss j (len ▸ hj))).transport
    intro a
    rw [keep]
    simp only [Control.gateByte,KernelData.task?,KernelData.space?,spaces,back,tasks]

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
