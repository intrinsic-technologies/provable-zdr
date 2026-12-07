import ProvableZdr.Llama2c.Pipe.Transfer
import ProvableZdr.Llama2c.Pipe.Frame

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition
open LinuxUser.Syscalls

/-- The device handler's observable queue changes before the engine restores the saved registers. -/
structure QueueReturn {l s e} (r : PipeRequest l s e) (k : KernelData) (v : BitVec 64) : Prop where
  size : v.toInt.toNat ≤ (r.buffers.map (·.length)).sum
  bytes : if r.writing then
    v.toInt.toNat ≤ r.bytes.length ∧
    pipeBytes {s with external := k} l.ports.sink = pipeBytes s l.ports.sink ++ r.bytes.take v.toInt.toNat ∧
    pipeBytes {s with external := k} l.ports.source = pipeBytes s l.ports.source
    else pipeBytes {s with external := k} l.ports.sink = pipeBytes s l.ports.sink ∧
      pipeBytes {s with external := k} l.ports.source = (pipeBytes s l.ports.source).drop v.toInt.toNat

/-- Lift an actual classified handler return through the engine's task-phase change and
the frozen completion observer. Any unused answers reject the entire transaction. -/
theorem returned_rest {l s e} (p : PendingPipe l s e)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    {as rest : List Answer} {body : SysM Outcome} {v : BitVec 64} {k : KernelData}
    (dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body)
    (ret : ∀ cpu, body.run ⟨s.external,as,[],some [],cpu⟩ = .ok (.returns v,⟨k,rest,[],some [],cpu⟩))
    (kvm : k.allKvmReferenced = true) (restart : Errno.restartCode? v = none)
    (phys : PipeEffects s.external k) (frame : PipeFrame l {s with external := k})
    (data : QueueReturn r k v) :
    (rest = [] → ∃ t, Engine.step P s (.reply as) = .next t [] ∧ PipeReturned r as t) ∧
    (rest ≠ [] → Engine.step P s (.reply as) = .reject) := by
  obtain ⟨cur,⟨task,ht,phase⟩,_⟩ := p
  have current := phys.current.trans cur
  have caller : k.task? l.tid = some task := by simpa [KernelData.task?,phys.tasks] using ht
  have here : k.currentTask?.isSome = true := by simp [KernelData.currentTask?,current,caller]
  have exec cpu := execute_rest dispatch (ret cpu) kvm here
  constructor
  · rintro rfl
    let t := returned s e v (k.setTask l.tid {task with phase := .user})
    obtain ⟨step, visible, c, recd, tid, num, arg, result⟩ := visible_return cur ht phase quiet
      safe.completions (fun cpu => by simpa using exec cpu) restart phys.current phys.tasks
    have ft (fd) : descriptorFile? t l.tid fd = descriptorFile? {s with external := k} l.tid fd := by
      simp only [descriptorFile?, t, returned, task?_setTask, ↓reduceIte, caller]; rfl
    have ids (fd) : descriptionId? t l.tid fd = descriptionId? {s with external := k} l.tid fd := by
      simp only [descriptionId?, t, returned, task?_setTask, ↓reduceIte, caller]; rfl
    have framed : PipeFrame l t := ⟨(ft 0).trans frame.stdin, (ft 1).trans frame.stdout,
      (ft 2).trans frame.stderr, fun fd h => (ids fd).trans (frame.identities fd h),
      frame.source,frame.closed,frame.sink,frame.reader⟩
    have user : t.external.current = some l.tid ∧ ∃ u, t.external.task? l.tid = some u ∧ u.phase = .user :=
      ⟨current,{task with phase := .user},by simp [t,returned,task?_setTask],rfl⟩
    have tty (id) : ttyWritten l.initial t id = [] := by
      simpa only [ttyWritten, Ladder.ttyWritten, t, returned, KernelData.tty?, KernelData.setTask, phys.ttys] using safe.ttys id
    exact ⟨t,step,framed,user,visible,tty,c,v.toInt,recd,result,num,arg,request_callOk r c tid num arg,data.size,data.bytes⟩
  · intro extra
    exact engine_reply_input s _ _ _ _ .extra cur ht phase (quiet _ _ ht).filters (by simpa [extra] using exec profileCpu)

end ProvableZdr.Llama2c.Pipe
