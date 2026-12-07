import ProvableZdr.Gate.Contracts.Wire.ReadResumeDispatch

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs
open LinuxUser.Syscalls.Files

/-- The wait installed by a blocking read names the original scalar buffer
and a file that is still held by a descriptor at its next resume. -/
def ReadWaitOrigin : Prop :=
  ∀ {h s w t entry wait}, Invariant installed h s w → MachineInv s → siteAt h s = .readFrame →
    s.external.task? pid1 = some t → t.phase = .blocked entry wait → Engine.syscallNumber entry.context = 0 →
    let args := Syscalls.Files.Read.Arguments.decode (Engine.syscallArguments entry.context)
    ∃ file flags, wait = .socket (.vsock (.receive
      (Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount)))) ∧
      args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit ∧ DescriptorRetains s.external file

/-- Source-history part: the initially accepted scalar read saved its original
buffer and length, and that buffer passed the syscall's address check. -/
def ReadWaitIterator : Prop :=
  ∀ {h s w t entry wait}, Invariant installed h s w → MachineInv s → siteAt h s = .readFrame →
    s.external.task? pid1 = some t → t.phase = .blocked entry wait → Engine.syscallNumber entry.context = 0 →
    let args := Syscalls.Files.Read.Arguments.decode (Engine.syscallArguments entry.context)
    ScalarReadWait args wait ∧ args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit

/-- Descriptor-owner premise. At a suspended PID-1 read, some descriptor
still references the open description named by the saved receive. -/
def ReadWaitDescriptorRetained : Prop :=
  ∀ {h s w t entry it}, Invariant installed h s w → MachineInv s → siteAt h s = .readFrame →
    s.external.task? pid1 = some t → t.phase = .blocked entry (.socket (.vsock (.receive it))) →
    Engine.syscallNumber entry.context = 0 → DescriptorRetains s.external it.file

theorem readWaitDescriptorRetained_of_fds : ReadWaitDescriptorRetained := by
  intro h s w t entry it _inv mi _site found blocked _number
  obtain retained := mi.fds.blockedSession found (.inl blocked)
  simpa only [Pid1DescriptorRetains, DescriptorRetains] using retained

theorem readWaitOrigin_of (iterator : ReadWaitIterator) (retained : ReadWaitDescriptorRetained) : ReadWaitOrigin := by
  intro h s w t entry wait inv mi site found blocked nr
  obtain ⟨⟨file,flags,shape⟩,range⟩ := iterator inv mi site found blocked nr
  exact ⟨file,flags,shape,range,retained inv mi site found (shape ▸ blocked) nr⟩

/-- The accepted decision exposes the result of the saved scalar receive in
the actual successor. Reblocking saves the very same entry and iterator. -/
private theorem read_resume_successor {h s w answers u es c task entry it file flags}
    (inv : Invariant installed h s w) (mi : MachineInv s) (site : siteAt h s = .readFrame)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    {args : Syscalls.Files.Read.Arguments}
    (shape : it = Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount))
    (range : args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit)
    (held : DescriptorRetains s.external it.file) :
    es = [] ∧ ReadResumeResult args entry it u.external := by
  have off : s.external.current ≠ some pid1 := by
    intro current
    obtain ⟨_,procs⟩ := mi.procs
    have valid := procs.tasks
    simp [KernelData.tasksValid,KernelData.currentTask?,current,found,blocked] at valid
  obtain ⟨id,sock,peer,q,conn,_⟩ := read_resume_socket inv site call pid nr found blocked answers none (Engine.cpuInfo P)
  obtain ⟨r,ran,_⟩ := Attempt.resume_step_run step
  obtain ⟨after,events⟩ := accepted_resume_state ran step
  obtain ⟨empty,post⟩ := read_resume_dispatch found blocked off (inv.endpoint.pid1Quiet.not_pending found)
    (args := args) shape range held inv.endpoint.noKvm conn ran
  exact ⟨events.trans empty,after ▸ post⟩

/-- A successful retry that remains blocked retains its original checked
user range and scalar iterator, including after stack-growth retries. -/
theorem read_reblock_iterator {h s w answers u es c t entry wait next nextEntry nextWait}
    (inv : Invariant installed h s w) (mi : MachineInv s) (site : siteAt h s = .readFrame)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0)
    (found : s.external.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (number : Engine.syscallNumber entry.context = 0)
    (old : CheckedReadWait (Syscalls.Files.Read.Arguments.decode (Engine.syscallArguments entry.context)) wait)
    (retained : ReadWaitDescriptorRetained)
    (lookup : u.external.task? pid1 = some next) (later : next.phase = .blocked nextEntry nextWait) :
    nextEntry = entry ∧ nextWait = wait := by
  obtain ⟨⟨file,flags,rfl⟩,range⟩ := old
  have held := retained inv mi site found phase number
  obtain ⟨_,task,seen,again | ⟨_,parked,_⟩⟩ :=
    read_resume_successor inv mi site step call pid nr found phase (file := file) (flags := flags) rfl range held
  · cases Option.some.inj (seen.symm.trans lookup)
    exact Task.Phase.blocked.inj (later.symm.trans again)
  · cases Option.some.inj (seen.symm.trans lookup)
    rw [later] at parked
    contradiction

/-- The observed read on a resumed edge exposes its signed result, buffer and
events from the actual successor, including stack-growth retries. -/
theorem read_resume_classified (origin : ReadWaitOrigin) {h s w answers u es c}
    (inv : Invariant installed h s w) (mi : MachineInv s) (site : siteAt h s = .readFrame)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    ReadOutcome ⟨s,.resume pid1 answers,u,es⟩ c := by
  obtain ⟨_,task,entry,wait,found,phase,number,arguments,observed⟩ := Attempt.call_resume rfl call
  have zero : Engine.syscallNumber entry.context = 0 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
  obtain ⟨file,flags,shape,range,held⟩ := origin inv mi site found phase zero
  rw [← arguments] at shape range
  let args := Syscalls.Files.Read.Arguments.decode c.args
  let it := Socket.Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount)
  have blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))) := shape ▸ phase
  obtain ⟨empty,observedPost⟩ :=
    read_resume_successor inv mi site step call pid nr found blocked (args := args) rfl range held
  obtain ⟨t,lookup,saved | ⟨v,parked,bound,pages⟩⟩ := observedPost
  · apply ReadOutcome.waiting _ empty
    simpa [Attempt.callValue,lookup,saved] using observed
  · have result : c.result = some v.toInt := by simpa [Attempt.callValue,lookup,parked,Attempt.complete_rax] using observed
    by_cases pos : 0 < v.toInt
    · change v.toInt.toNat ≤ c.args.arg3.toNat at bound
      change c.args.arg2.toNat + c.args.arg3.toNat ≤ _ at range
      obtain ⟨sp,mapped,_⟩ := pages 0 (by omega)
      obtain ⟨bs,copy,size⟩ := memory_of_readable_pages (a := c.args.arg2.toNat) (n := v.toInt.toNat) lookup mapped (by
        intro i hi
        obtain ⟨sp',other,read⟩ := pages i hi
        cases Option.some.inj (other.symm.trans mapped)
        exact ⟨by unfold AddressSpace.isUserAddress; simp only [decide_eq_true_eq]; omega,read⟩)
      apply ReadOutcome.data result pos _ size (size ▸ bound) empty
      simpa [returnedBytes,result,pid,show 0 ≤ v.toInt by omega,guard] using copy
    · exact .ended result (by omega) empty

/-- Both decisions yielding an observed read now use the executable VSOCK
semantics. The remaining history fact identifies a suspended reader. -/
theorem readCallClassified_of_wait_origin (origin : ReadWaitOrigin) : ReadCallClassified :=
  readCallClassified_of_resume (read_resume_classified origin)

end ProvableZdr.Gate.Contracts.Wire
