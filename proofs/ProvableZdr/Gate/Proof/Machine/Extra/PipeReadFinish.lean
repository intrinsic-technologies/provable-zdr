import ProvableZdr.Gate.Proof.Machine.Extra.PipeRetryFinish

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A successful inner scalar or vectored read always completes the outer
resume step, including checked release of the saved description and driver sweep. -/
theorem pipe_read_completion {h s cursor task entry wait file bs n}
    (inv : Invariant installed h s cursor) (mi : MachineInv s) (field : KernelStop h s)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (off : s.external.current ≠ some pid1) (kind : PipeReadWait file wait bs n) :
    PipeReadCompletion s task entry file bs n := by
  intro k packet out mid why grown normal ran failed
  let ctx : Context := ⟨k,packet,[],some [],Engine.cpuInfo P⟩
  let c := {ctx with kernel := pipeCaller k task entry}
  obtain ⟨opened,id,pipe,sp,fileRow,target,live,blocking,current,space,parent,pages,openFiles,kvm⟩ :=
    pipe_read_inputs inv mi field found blocked kind grown
  have files : PipeFiles file c.kernel := by
    refine ⟨⟨opened,id,fileRow,target⟩,?_,Contracts.Attempt.noKvm_of_tables inv.endpoint.noKvm openFiles kvm⟩
    intro key f atFile ep shape
    have source : s.external.openFiles.openFiles.get? key = some f := by rwa [← openFiles]
    have ok := field.files _ _ source
    rw [shape] at ok
    exact ok
  have args := (field.blocked _ _ _ _ found blocked (.inl rfl)).1
  have bound : n ≤ Files.maxRwCount := by cases kind <;> simpa only [Nat.zero_add] using args.1
  have seen := pipe_read_done (c := c) pages (by simp [c,ctx]) files fileRow target live blocking rfl current
    space parent rfl bound ran
  have tables := grown.induct_state (A := Contracts.Attempt.SameTables s.external) (.refl _) fun v id a l m _ old =>
    old.trans (Contracts.Attempt.sameTables_grow v id a l m.permissions m.kind)
  have row : k.task? pid1 = some task := by simpa only [KernelData.task?,tables.tasks] using found
  have away : k.current ≠ some pid1 := tables.current ▸ off
  obtain ⟨final,step,clean⟩ := pipe_retry_finish (c := ctx) row blocked away normal (fun _ => inv.endpoint.pid1Quiet.not_pending found)
    (body := Pipe.resumeRead file bs n) (signal := Pipe.interruptRead file) (by cases kind <;> rfl)
    (by intro k; cases kind <;> rfl) ran seen
  have swept := resume_sweep_ok row step clean
  change (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run ctx = _ at failed
  rw [swept] at failed
  contradiction

/-- A stopped raw PID-1 pipe read is quiet for scalar and vectored waits, through
stack growth, reblocking, successful short reads, EOF and final release. -/
theorem pipe_read_resume_stop {h s cursor task entry wait file bs n answers why}
    (inv : Invariant installed h s cursor) (mi : MachineInv s) (field : KernelStop h s)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (off : s.external.current ≠ some pid1) (kind : PipeReadWait file wait bs n)
    (raw : Syscalls.run s.external answers (resume pid1) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why :=
  pipe_read_resume_of_field inv mi field found blocked off kind
    (pipe_read_completion inv mi field found blocked off kind) raw

end ProvableZdr.Gate.Proof.Extra.KernelStop
