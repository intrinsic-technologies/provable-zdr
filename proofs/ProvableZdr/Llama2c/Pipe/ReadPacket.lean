import ProvableZdr.Llama2c.Pipe.SourceMemory
import ProvableZdr.Llama2c.Pipe.Device

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition
open LinuxUser.Syscalls LinuxUser.Syscalls.Files

theorem scalar_read_memory {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : PipeQuiet s) (r : PipeRequest l s e)
    (read : r.writing = false) (buffers : r.buffers = scalarBuffers e)
    (nr : pipeNumber e = SYS_read) (fd : (pipeArgs e).arg1 = 0)
    {as t events} (next : Engine.step P s (.reply as) = .next t events) : ReadWitness r as t := by
  let a := Read.Arguments.decode (pipeArgs e)
  let n := min a.count.toNat maxRwCount
  let body := Read.execute a
  obtain ⟨_,ft,d,df,opened⟩ := resolve_fd p.1 frame.stdin
  obtain ⟨q,queue⟩ := frame.source
  have num := number_of_nat (n := Read.number) nr
  have dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body := ⟨_,by rw [num]; rfl,rfl⟩
  have dfd : a.descriptor.toNat = d.descriptor := by rw [df]; simp [a,Read.Arguments.decode,fd]
  have vfs cpu := read_pipe (⟨s.external,as,[],some [],cpu⟩ : Context) d a dfd ft r.selected
    (id := l.ports.source) (by rw [opened]; rfl) (by rw [opened]; change (pipeFile 0 0).Readable; decide)
  by_cases valid : AddressSpace.isUserRange a.buffer.toNat a.count.toNat = true
  · have bs : r.buffers = [⟨a.buffer.toNat,n⟩] := buffers
    have sum : (r.buffers.map (·.length)).sum = n := by simp [bs]
    apply read_iterator_memory p safe quiet r read queue dispatch (tail := as) _ rfl
      (by rw [sum]; exact Nat.min_le_right ..) next
    intro cpu
    rw [show body = Read.execute a from rfl,vfs,ite_eq_left valid,sum,bs]
    exact source_read _ _ _ queue frame.closed _ _
  · exact read_without_copy p safe quiet r queue dispatch (v := Errno.EFAULT.result)
      (fun cpu => by simpa only [valid,Bool.false_eq_true,ite_false] using vfs cpu) (fun h => by rw [h]; rfl) (by decide) (by decide) next

theorem vector_read_memory {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : PipeQuiet s) (r : PipeRequest l s e)
    (read : r.writing = false) (nr : pipeNumber e = SYS_readv) (fd : (pipeArgs e).arg1 = 0)
    (arity : (pipeArgs e).arg3 = 2) (vec : PipeVector s r.space e r.buffers)
    {as t events} (next : Engine.step P s (.reply as) = .next t events) : ReadWitness r as t := by
  let a := Readv.Arguments.decode (pipeArgs e)
  let body := Readv.execute a
  obtain ⟨q,queue⟩ := frame.source
  obtain ⟨_,ft,d,df,opened⟩ := resolve_fd p.1 frame.stdin
  have num := number_of_nat (n := Readv.number) nr
  have dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body := ⟨_,by rw [num]; rfl,rfl⟩
  have vfs cpu := LinuxUserProofs.EngineProjection.PipeVector.readv_pipe
    (⟨s.external,as,[],some [],cpu⟩ : Context) d a (by rw [df]; simp [a,Readv.Arguments.decode,fd]) ft r.selected
    (id := l.ports.source) (by rw [opened]; rfl) (by rw [opened]; change (pipeFile 0 0).Readable; decide)
  obtain ⟨raw,len,range,array,decoded⟩ := vec
  have count : a.count.toNat = 2 := by simp [a,Readv.Arguments.decode,arity]
  have two : raw.length = 2 := by rw [len,arity]; rfl
  have imp cpu := import_mapped s.external r.space a.vector raw as (some []) cpu r.selected
    (by rw [two]; decide) range array
  rw [show raw.length = a.count.toNat from two.trans count.symm] at imp
  cases packet : copyAnswers raw as with
  | error err =>
    have reject := refused_body p quiet.1 dispatch (as := as) (err := err) (by
      rw [show body = Readv.execute a from rfl,vfs]
      exact (vector_import false (t := ⟨s.external,[],[],none,profileCpu⟩)).2.2 (.input err)
        (by simpa [packet] using imp profileCpu)) (copyAnswers_reject packet)
    rw [reject] at next; cases next
  | ok pair =>
    obtain ⟨opt,rest⟩ := pair
    cases opt with
    | some errno =>
      have ret cpu := (vector_import (file := d.entry.openFileId) (opened := d.openFile) (id := l.ports.source)
        false (t := ⟨s.external,rest,[],some [],cpu⟩)).2.1 errno (by simpa [packet,finishCopy] using imp cpu)
      have none := copyAnswers_count packet
      rcases copyAnswers_errno packet with rfl | rfl <;>
        exact read_without_copy p safe quiet r queue dispatch (fun cpu => (vfs cpu).trans (ret cpu))
          (fun h => by rw [none h]; rfl) (by decide) (by decide) next
    | none =>
      by_cases zero : (r.buffers.map (·.length)).sum = 0
      · apply read_without_copy p safe quiet r queue dispatch (v := 0) (rest := rest) _ (fun h => by rw [copyAnswers_count packet,h]; rfl) (by decide) (by decide) next
        intro cpu
        rw [show body = Readv.execute a from rfl,vfs]
        exact (vector_import false).1 (by simpa only [packet,decoded,zero,ite_true,finishCopy] using imp cpu)
      · apply read_iterator_memory p safe quiet r read queue dispatch (tail := rest) _ (copyAnswers_count packet)
          (import_bounds (by rw [two]; decide) decoded).1 next
        intro cpu
        rw [show body = Readv.execute a from rfl,vfs]
        exact source_readv _ _ _ _ queue frame.closed _ _ _
          (by simpa only [packet,decoded,zero,ite_false,finishCopy] using imp cpu)

/-- Extra postcondition for any accepted physical stdin read or readv. The
ordinary pipe post and the memory witness refer to the same answer and successor. -/
theorem read_accepted {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : PipeQuiet s) (r : PipeRequest l s e)
    (read : r.writing = false) {as t events} (next : Engine.step P s (.reply as) = .next t events) :
    events = [] ∧ PipeReturned r as t ∧ ReadWitness r as t := by
  obtain ⟨ev,post⟩ := ((device l).transfer p frame safe quiet r).accepted next
  refine ⟨ev,post,?_⟩
  have classify {writing bs} (shape : PipeShape s r.space e writing bs)
      (direction : r.writing = writing) (buffers : r.buffers = bs) : ReadWitness r as t := by
    cases shape with
    | read nr fd => exact scalar_read_memory p frame safe quiet r read buffers nr fd next
    | readv nr fd arity vec => exact vector_read_memory p frame safe quiet r read nr fd arity (buffers ▸ vec) next
    | write _ _ => simp [read] at direction
    | writev _ _ _ _ => simp [read] at direction
  exact classify r.shape rfl rfl

end ProvableZdr.Llama2c.Pipe
