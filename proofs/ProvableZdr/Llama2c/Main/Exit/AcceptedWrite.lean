import ProvableZdr.Llama2c.Main.Exit.Flush
import ProvableZdr.Llama2c.Pipe.SinkTransfer

namespace ProvableZdr.Llama2c.Main.Exit

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Pipe

/-- The kernel result seen by musl and by the release observer. Only a pipe
update (possibly waking epoll readers) and the syscall return can change the store. -/
def FlushReturned (l : Launch) (s t : KernelState) (e : SyscallEntry) (as : List Answer) (n : Nat) : Prop :=
  ∃ (v : BitVec 64) (k : KernelData) (task : Task), s.external.task? l.tid = some task ∧
    (v = BitVec.ofNat 64 n ∨ v = Errno.ENOMEM.result ∨ v = Errno.EFAULT.result ∨ v = Errno.EINVAL.result) ∧
    (k = s.external ∨ ∃ q, k = afterWrite s.external l.ports.sink q) ∧
    t = returned s e v (k.setTask l.tid {task with phase := .user}) ∧
    ∃ c, Ladder.completedSyscall P s as = some c ∧ c.result = some v.toInt

private theorem accepted {l s e t} (p : PendingPipe l s e) (safe : Safe l.initial s l.tid l.ports)
    (quiet : Quiet s.external) {as rest : List Answer} {v : BitVec 64} {k : KernelData} {body : SysM Outcome}
    (go : Engine.step P s (.reply as) = .next t [])
    (dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧ f (pipeArgs e) = growingStacks body)
    (bodyRet : ∀ cpu, body.run ⟨s.external,as,[],some [],cpu⟩ = .ok (.returns v,⟨k,rest,[],some [],cpu⟩))
    (kvm : k.allKvmReferenced = true) (restart : Errno.restartCode? v = none)
    (current : k.current = s.external.current) (tasks : k.tasks = s.external.tasks) :
    ∃ task, s.external.task? l.tid = some task ∧ t = returned s e v (k.setTask l.tid {task with phase := .user}) ∧
      ∃ c, Ladder.completedSyscall P s as = some c ∧ c.result = some v.toInt := by
  obtain ⟨cur,⟨task,found,phase⟩,_⟩ := p
  have now : k.task? l.tid = some task := by simpa only [KernelData.task?,tasks] using found
  have active : k.currentTask?.isSome = true := by simp [KernelData.currentTask?,current,cur,now]
  have run cpu := execute_rest dispatch (bodyRet cpu) kvm active
  by_cases done_ : rest = []
  · obtain ⟨step',_,c,record,_,_,_,num⟩ := visible_return cur found phase quiet safe.completions
      (fun cpu => by simpa only [done_,ite_true] using run cpu) restart current tasks
    rw [step'] at go
    cases go
    exact ⟨task,found,rfl,c,record,num⟩
  · have refused := engine_reply_input s l.tid task e as .extra cur found phase (quiet _ _ found).filters
        (by simpa only [done_,ite_false] using run profileCpu)
    rw [refused] at go
    contradiction

private theorem packetStore {ctx out : Context} {id q n segments bs v}
    (h : writePacket ctx id q n segments bs = .ok (.returns v,out)) :
    out.kernel = ctx.kernel ∨ ∃ q', out.kernel = afterWrite ctx.kernel id q' := by
  unfold writePacket at h
  split at h
  · contradiction
  · split at h
    · cases h; exact .inr ⟨_,rfl⟩
    · contradiction
  · cases h; exact .inr ⟨_,rfl⟩
  · split at h
    · cases h; exact .inr ⟨_,rfl⟩
    · contradiction

/-- Classify the recorded result of an accepted native stdout writev. Copying
the iovec itself may return EINVAL or EFAULT before the queue is touched. -/
theorem acceptedFlush {l s e t} (pending : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : PipeQuiet s) (r : PipeRequest l s e)
    (num : pipeNumber e = SYS_writev) (fd : (pipeArgs e).arg1 = 1)
    (arity : (pipeArgs e).arg3.toNat ≤ 2) (vec : PipeVector s r.space e r.buffers)
    (write : r.writing = true) (pos : (r.buffers.map (·.length)).sum ≠ 0)
    {as : List Answer} (go : Engine.step P s (.reply as) = .next t []) :
    FlushReturned l s t e as (r.buffers.map (·.length)).sum := by
  let a := Writev.Arguments.decode (pipeArgs e)
  let body := Writev.execute a
  obtain ⟨_,ft,d,df,ofile⟩ := resolve_fd pending.1 (sink_fd frame (.inl fd))
  obtain ⟨q,queue,packed⟩ := frame.sink
  have nr := number_of_nat (n := Writev.number) num
  have dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body := ⟨_,by rw [nr]; rfl,rfl⟩
  have vfs (answers cpu) := LinuxUserProofs.EngineProjection.PipeVector.writev_pipe
    (⟨s.external,answers,[],some [],cpu⟩ : Context) d a df.symm ft r.selected
    (id := l.ports.sink) (by rw [ofile]; rfl) (by rw [ofile]; change (pipeFile 0 1).Writable; decide)
  have vector : a.vector = (pipeArgs e).arg2 := rfl
  have count : a.count.toNat = (pipeArgs e).arg3.toNat := by
    change ((pipeArgs e).arg3.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨raw,len,range,array,decoded⟩ := vec
  have eq := count.trans len.symm
  have imp cpu := import_mapped s.external r.space (pipeArgs e).arg2 raw as (some []) cpu r.selected
    (by change _ ≤ 8; omega) range array
  rw [←eq] at imp
  cases scan : copyAnswers raw as with
  | error err =>
    have rejected := refused_body pending quiet.1 dispatch (err := err) (by
      rw [show body = Writev.execute a from rfl,vfs]
      exact (vector_import true (t := ⟨s.external,[],[],none,profileCpu⟩)).2.2 (.input err)
        (by simpa only [vector,scan] using imp profileCpu)) (copyAnswers_reject scan)
    rw [rejected] at go
    contradiction
  | ok pair =>
    obtain ⟨error,tail⟩ := pair
    cases error with
    | some errno =>
      have ret cpu := (vector_import (file := d.entry.openFileId) (opened := d.openFile) (id := l.ports.sink) true
        (t := ⟨s.external,tail,[],some [],cpu⟩)).2.1 errno (by simpa only [vector,scan,finishCopy] using imp cpu)
      rcases copyAnswers_errno scan with rfl | rfl <;>
        obtain ⟨task,was,done_,rec⟩ := accepted pending safe quiet.1 go dispatch
          (fun cpu => (vfs as cpu).trans (ret cpu)) quiet.2.allKvmReferenced (by decide) rfl rfl
      · exact ⟨_,_,task,was,.inr (.inr (.inl rfl)),.inl rfl,done_,rec⟩
      · exact ⟨_,_,task,was,.inr (.inr (.inr rfl)),.inl rfl,done_,rec⟩
    | none =>
      have bounds := import_bounds (show raw.length ≤ 2 by omega) decoded
      have small := r.short write
      obtain ⟨size,segments,gather⟩ := site_gather r write (Nat.le_trans (Nat.le_of_eq bounds.2) (by omega)) pos
      obtain ⟨charge⟩ := r.charge write
      have limit : queued q + (r.buffers.map (·.length)).sum ≤ Spec.Llama2c.outMax := by
        rw [queued_eq queue,←charge.demand]; have := charge.bound; omega
      have via cpu : body.run ⟨s.external,as,[],some [],cpu⟩ =
          writePacket ⟨s.external,tail,[],some [],cpu⟩ l.ports.sink q r.bytes.length segments r.bytes := by
        rw [show body = Writev.execute a from rfl,vfs,size]
        exact (packet_write (ctx := ⟨s.external,tail,[],some [],cpu⟩) (opened := d.openFile) queue
          frame.reader packed (by rw [ofile]; simp [pipeFile, OpenFile.hasFlag]; decide)
          (Nat.pos_of_ne_zero pos) small limit size).2 _ _ _ _
            (by simpa only [vector,scan,decoded,pos,ite_false,finishCopy] using imp cpu) rfl
            (fun t fault => gather t fault cpu)
      rcases sink_packet r write frame quiet.2 queue packed size (by rw [size]; exact Nat.pos_of_ne_zero pos)
          (by rw [size]; exact small) segments tail with stop | ⟨v,k,rest,phys,_,plain,restart,_,ret⟩
      · have rejected := refused_body pending quiet.1 dispatch ((via profileCpu).trans (stop profileCpu)) (.inr rfl)
        rw [rejected] at go
        contradiction
      · obtain ⟨task,was,done_,rec⟩ := accepted pending safe quiet.1 go dispatch (fun cpu => (via cpu).trans (ret cpu))
          plain.allKvmReferenced restart phys.current phys.tasks
        have result := flushPacketResult (ret profileCpu)
        rw [size] at result
        exact ⟨v,k,task,was,result.imp_right (fun h => h.imp_right Or.inl),packetStore (ret profileCpu),done_,rec⟩

open Musl.Stdio Musl.Stdio.WriteRequest

/-- A native nonempty flush spends its buffered bytes or returns a concrete errno.
The pipe contract supplies the queue postcondition for the same engine step. -/
theorem stdoutFlushReply {l : Launch} {base s before : KernelState} {e sp c bs}
    (here : Here Concrete.carry l .exit base) (device : PipeDevice l)
    (file : WriteRequest.file c = stdout) (mem : c.mem = before.external)
    (rep : FileRep before.external stdout .stdout) (zero : count c = 0)
    (dirty : ¬ ExitFile.drained before.external stdout) (sameOut : stdoutPending before = stdoutPending base)
    (sameErr : stderrPending s = stderrPending base)
    (sink : pipeBytes s l.ports.sink = pipeBytes base l.ports.sink)
    (pending : PendingPipe l s e) (frame : PipeFrame l s) (safe : Safe l.initial s l.tid l.ports)
    (quiet : PipeQuiet s) (buffers : Buffers c s.external sp bs) (num : pipeNumber e = SYS_writev)
    (fd : (pipeArgs e).arg1 = 1) (vec : (pipeArgs e).arg2 = iovAddr c) (arity : (pipeArgs e).arg3 = iovCount c) :
    ∃ r : PipeRequest l s e, r.writing = true ∧ r.buffers = entries c ∧ PipeTurn r ∧ ∀ as t es, Engine.step P s (.reply as) = .next t es →
      es = [] ∧ PipeReturned r as t ∧ FlushReturned l s t e as (stdoutPending base) := by
  obtain ⟨r,write,entries_,turn⟩ := flushTurn here device file mem rep zero sameOut sameErr sink
    pending frame safe quiet buffers num fd vec arity
  have drained := rep.writeBounds
  change WriteBounds _ (field before.external stdout 56 64) (field before.external stdout 40 64) _ _ at drained
  have positive : 0 < stdoutPending before := by
    change 0 < (field before.external stdout 40 64).toNat - (field before.external stdout 56 64).toNat
    rcases drained with ⟨lo,hi,_⟩ | ⟨_,ordered,_,_⟩
    · exact (dirty (hi.trans lo.symm)).elim
    · have diff : (field before.external stdout 40 64).toNat ≠ (field before.external stdout 56 64).toNat :=
        fun eq => dirty (BitVec.eq_of_toNat_eq eq)
      have le := BitVec.le_def.mp ordered
      omega
  obtain ⟨actual,atMost⟩ := writeVector buffers vec arity
  have space := Option.some.inj (r.selected.symm.trans buffers.selected)
  have size : (r.buffers.map (·.length)).sum = stdoutPending before := by
    rw [entries_,requestSize,(flushSize file mem rep zero).1]
  refine ⟨r,write,entries_,turn,fun as t es go => ?_⟩
  obtain ⟨rfl,post⟩ := turn.accepted go
  have result := acceptedFlush pending frame safe quiet r num fd atMost
    (by rw [space,entries_]; exact actual) write (by rw [size]; omega) go
  exact ⟨rfl,post,(size.trans sameOut) ▸ result⟩

end ProvableZdr.Llama2c.Main.Exit
