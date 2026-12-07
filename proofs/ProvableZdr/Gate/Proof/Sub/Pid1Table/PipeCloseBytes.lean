import ProvableZdr.Gate.Proof.Sub.Pid1Table.Pipe2Buffer
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Boot
import ProvableZdr.Gate.Proof.Machine.ParentBss
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Sub.Pid1OpenSites Sub.Pid1FdSources ForkHistory

/-- With descriptor two occupied, neither reserved descriptor has a byte equal
to two. This applies even if the kernel copies a prefix and returns EFAULT. -/
private theorem pair_no_two {L : Pid1FdSources.Ledger} {s : KernelState} {task : Task} {tbl : FileTable}
    {rd wr : Nat} {ent : DescriptorEntry} (agrees : Agrees L s) («slots» : Pid1FdsSlots s)
    (found : s.external.task? pid1 = some task) (table : s.external.fileTable? task.fileTable = some tbl)
    (held : (L 2).isSome = true) (read : tbl.occupied rd = false) (below : ∀ c < rd, tbl.occupied c = true)
    (write : (tbl.insert rd ent).occupied wr = false) (before : ∀ c < wr, (tbl.insert rd ent).occupied c = true) :
    (2 : UInt8) ∉ littleEndianBytes rd 4 ++ littleEndianBytes wr 4 := by
  obtain ⟨g,atTwo⟩ := Option.isSome_iff_exists.mp held
  obtain ⟨_,file,_⟩ := agrees.held _ _ atTwo
  have used := occupied_of_descriptor found table file
  have free (n : Nat) (le : 8 ≤ n) : tbl.occupied n = false :=
    agrees.free n (ledgerNone_of_descriptor agrees («slots».2.2.2.2.2.2.2.2 n le)) _ _ found table
  have rmax : rd ≤ 8 := Nat.le_of_not_gt fun lt => Bool.noConfusion ((free 8 (by decide)).symm.trans (below _ lt))
  have wmax : wr ≤ 9 := by
    apply Nat.le_of_not_gt
    intro lt
    have was := before 9 lt
    simp [occupied_insert,show 9 ≠ rd by omega,free 9 (by decide)] at was
  have re : rd ≠ 2 := fun eq => Bool.noConfusion ((eq ▸ read).symm.trans used)
  have we : wr ≠ 2 := by
    rintro rfl
    simp [occupied_insert,used] at write
  have noByte : ∀ n ∈ List.range 10, n ≠ 2 → (2 : UInt8) ∉ littleEndianBytes n 4 := by decide
  simpa only [List.mem_append,not_or] using
    And.intro (noByte rd (List.mem_range.mpr (by omega)) re) (noByte wr (List.mem_range.mpr (by omega)) we)

theorem pipe_reply_keeps_byte_ne_two_of_agreement (agree : SourceAgreement) {h s w ans u es a}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 293) (run : Engine.step P s (.reply ans) = .next u es)
    (held : (pid1FdLedger h 2).isSome = true) (bss : Pid1BssAddress a)
    (old : Control.gateByte s a ≠ some 2) : Control.gateByte u a ≠ some 2 := by
  let raw := Engine.syscallArguments call.entry.context
  have buffer := pid1_pipe2_buffer inv src call nr
  obtain ⟨c,seen,pid,num,args⟩ : ∃ c, (Edge.mk s (.reply ans) u es).call = some c ∧ c.tid = pid1 ∧
      c.nr = 293 ∧ c.args = raw := by simp [raw,Edge.call,call.selected,pending,nr]
  obtain ⟨r,ran,done⟩ := Files.pid1_dispatch inv.endpoint.pid1Process run seen pid
  rw [num,args] at ran
  have executed : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) raw ans (Engine.cpuInfo P) = .ok r := nr ▸ ran
  have keep := KernelFrame.handler_completion_gateByte src.machine call pending executed done
  have agrees := agree inv src
  obtain ⟨_,_,_,_,out⟩ := pid1_pipe2_execute inv call.selected inv.endpoint.noKvm agrees.noReserved buffer ran
  have found : s.external.task? pid1 = some call.task := Option.get_mem call.present
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨init,got,_,alive,_⟩ := src.machine.pid1.pid1Process.task
  obtain rfl := Option.some.inj (got.symm.trans found)
  obtain ⟨_,_,⟨tbl,table⟩,_⟩ := KernelFrame.task_resources facts.tasks found (by simp [Task.holdsResources,alive])
  have copied {k : KernelData} {bs : List UInt8} (len : bs.length ≤ 8) (apart : 2 ∉ bs)
      (copy : s.external.copyToUser raw.arg1.toNat bs = some k) :
      Control.gateByte {s with external := k} a ≠ some 2 := by
    by_cases inside : ∃ j < bs.length, a = raw.arg1.toNat + j
    · obtain ⟨j,hj,eq⟩ := inside
      rw [eq,copyToUser_parent_readback inv call.selected copy (fun j h => buffer j (by omega)) hj]
      exact fun bad => apart (Option.some.inj bad ▸ List.getElem_mem hj)
    · rw [(BssStep.copyToUser_parent_outside inv call.selected copy bss (fun j hj eq => inside ⟨j,hj,eq⟩)).1]
      exact old
  rw [keep a]
  rcases out with ⟨_,_,_,same | ⟨rd,wr,n,short,chosen,copy⟩⟩ | ⟨_,rd,wr,_,k,chosen,_,copy,spaces,back,tasks,_,_⟩
  · simpa only [same] using old
  · obtain ⟨rf,rl,wf,wl⟩ := chosen call.task tbl found table
    have clean := pair_no_two agrees src.machine.fds.1 found table held rf rl wf wl
    exact copied (by rw [List.length_take]; omega) (fun mem => clean (List.mem_of_mem_take mem)) copy
  · obtain ⟨rf,rl,wf,wl⟩ := chosen call.task tbl found table
    have clean := pair_no_two agrees src.machine.fds.1 found table held rf rl wf wl
    simpa only [Control.gateByte,KernelData.task?,KernelData.space?,spaces,back,tasks] using
      copied (by simp [littleEndianBytes]) clean copy

end ProvableZdr.Gate.Proof.Sub.Pid1Table
