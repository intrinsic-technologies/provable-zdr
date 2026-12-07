import ProvableZdr.Llama2c.Main.Cleanup.StdinPipe
import ProvableZdr.Llama2c.Pipe.Completion

namespace ProvableZdr.Llama2c.Main.Cleanup

open LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition

/-- The accepted reply for the pending stdin seek resumes userspace, records one
allowed syscall with signed result -29, and preserves Safe and every pipe queue. -/
theorem stdinReply {l : Launch} {s : KernelState} {task : Task} {e : SyscallEntry}
    (pipes : PipeFrame l s) (safe : Safe l.initial s l.tid l.ports)
    (quiet : Quiet s.external) (noKvm : NoKvm s.external)
    (current : s.external.current = some l.tid) (found : s.external.task? l.tid = some task)
    (phase : task.phase = .syscall e) (num : e.context.get .rax &&& 0xffffffff = 8)
    (fd : (Engine.syscallArguments e.context).arg1 = 0)
    (cur : (Engine.syscallArguments e.context).arg3 = SEEK_CUR) :
    let t := returned s e Errno.ESPIPE.result (s.external.setTask l.tid {task with phase := .user})
    Engine.step P s (.reply []) = .next t [] ∧ Safe l.initial t l.tid l.ports ∧
      PipeFrame l t ∧ (∀ id, pipeBytes t id = pipeBytes s id) ∧
      ∃ c, Ladder.completedSyscall P s [] = some c ∧ CallOk l.tid s c ∧
        c.number = SYS_lseek ∧ c.arguments = Engine.syscallArguments e.context ∧ c.result = some (-29) := by
  intro t
  have exec cpu : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) [] cpu = .ok ⟨.returns Errno.ESPIPE.result,s.external,[]⟩ := by
    rw [num]
    exact stdinSeekDispatch pipes current noKvm _ fd cur [] cpu
  obtain ⟨step,completions,c,recorded,tid,nr,args,result⟩ :=
    Pipe.visible_return current found phase quiet safe.completions exec (by decide) rfl rfl
  have descriptors n : descriptorFile? t l.tid n = descriptorFile? s l.tid n := by
    simp only [descriptorFile?,t,returned,task?_setTask,↓reduceIte,found]
    rfl
  have ids n : descriptionId? t l.tid n = descriptionId? s l.tid n := by
    simp only [descriptionId?,t,returned,task?_setTask,↓reduceIte,found]
    rfl
  have mapped : MappedOnly l.initial t l.tid l.ports.model := by
    intro u space selected spaceFound
    change (s.external.setTask l.tid {task with phase := .user}).task? l.tid = some u at selected
    simp only [task?_setTask,↓reduceIte,Option.some.injEq] at selected
    subst u
    exact safe.mapped task space found spaceFound
  have callNumber : c.number = SYS_lseek := by rw [nr,num]; rfl
  have ok : CallOk l.tid s c := by
    refine ⟨tid,?_,?_⟩
    · rw [callNumber,args]
      exact stdinSeekAllowed _ fd cur
    · intro opened
      exact False.elim ((by decide : SYS_lseek ≠ SYS_open) (callNumber.symm.trans opened))
  refine ⟨step,⟨completions,safe.files,?_,mapped,safe.ttys,safe.bounded⟩,
    ⟨(descriptors 0).trans pipes.stdin,(descriptors 1).trans pipes.stdout,(descriptors 2).trans pipes.stderr,
      fun n present => (ids n).trans (pipes.identities n present),pipes.source,pipes.closed,pipes.sink,pipes.reader⟩,
    fun _ => rfl,c,recorded,ok,callNumber,args,result⟩
  intro n f desc
  exact safe.opened n f ((descriptors n).symm.trans desc)

end ProvableZdr.Llama2c.Main.Cleanup
