import ProvableZdr.Llama2c.Pipe.Site
import ProvableZdr.Llama2c.Pipe.Completion
import ProvableZdr.Llama2c.Pipe.Dispatch
import ProvableZdr.Llama2c.Pipe.Import
import ProvableZdr.Llama2c.Pipe.Queue
import ProvableZdr.Llama2c.Pipe.CopyStop

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition
open LinuxUser.Syscalls LinuxUser.Syscalls.Files

theorem request_callOk {l s e} (r : PipeRequest l s e) (c : Ladder.Syscall)
    (tid : c.tid = l.tid) (nr : c.number = pipeNumber e) (args : c.arguments = pipeArgs e) :
    CallOk l.tid s c := by
  apply callOk tid
  rw [nr,args]
  obtain ⟨sp,_,writing,bs,shape,access,_,charge⟩ := r
  cases shape with
  | read n f => exact .inl ⟨n,f⟩
  | readv n f a _ => exact .inr (.inl ⟨n,f,a⟩)
  | write n f => exact .inr (.inr (.inl ⟨n,f⟩))
  | writev n f a _ => exact .inr (.inr (.inr ⟨n,f,a⟩))

/-- A packet whose handler returns EOF or an errno with the original kernel
discharges the whole local postcondition, including the exact completed call. -/
theorem neutral_return {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external)
    (r : PipeRequest l s e) {answers : List Answer} {v : BitVec 64}
    (exec : ∀ cpu, Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
        (pipeArgs e) answers cpu = .ok ⟨.returns v,s.external,[]⟩)
    (restart : Errno.restartCode? v = none) (empty : v.toInt.toNat = 0) :
    ∃ t, Engine.step P s (.reply answers) = .next t [] ∧ PipeReturned r answers t := by
  obtain ⟨current, ⟨task, found, phase⟩, _⟩ := p
  let t := returned s e v (s.external.setTask l.tid {task with phase := .user})
  obtain ⟨step, visible, c, recorded, tid, nr, arg, value⟩ :=
    visible_return current found phase quiet safe.completions exec restart rfl rfl
  have ft (fd) : descriptorFile? t l.tid fd = descriptorFile? s l.tid fd := by
    simp only [descriptorFile?, t, returned, task?_setTask, ↓reduceIte, found]
    rfl
  have ids (fd) : descriptionId? t l.tid fd = descriptionId? s l.tid fd := by
    simp only [descriptionId?, t, returned, task?_setTask, ↓reduceIte, found]
    rfl
  have endpts : PipeFrame l t := ⟨(ft 0).trans frame.stdin, (ft 1).trans frame.stdout,
    (ft 2).trans frame.stderr, fun fd h => (ids fd).trans (frame.identities fd h),
    frame.source, frame.closed, frame.sink, frame.reader⟩
  have user : t.external.current = some l.tid ∧ ∃ u, t.external.task? l.tid = some u ∧ u.phase = .user :=
    ⟨current, {task with phase := .user}, by simp [t, returned, task?_setTask], rfl⟩
  refine ⟨t, step, endpts, user, visible, safe.ttys, c, v.toInt, recorded, value, nr, arg,
    request_callOk r c tid nr arg, ?_, ?_⟩
  · simp [empty]
  · cases wr : r.writing <;> simp [empty, t, returned, pipeBytes, KernelData.pipe?, KernelData.setTask]

/-- Run the returning VFS handler through stack-growth handling, final driver
release, and the check for unused answers. -/
theorem execute_rest {k out : KernelData} {nr : BitVec 64} {a : RawArguments}
    {body : SysM Outcome} {v : BitVec 64} {answers rest : List Answer} {cpu : CpuInfo}
    (dispatch : ∃ f, catalog.lookup nr = some f ∧ f a = growingStacks body)
    (raw : body.run ⟨k,answers,[],some [],cpu⟩ = .ok (.returns v,⟨out,rest,[],some [],cpu⟩))
    (kvm : out.allKvmReferenced = true) (caller : out.currentTask?.isSome = true) :
    Syscalls.execute k nr a answers cpu =
      if rest = [] then .ok ⟨.returns v,out,[]⟩ else .error (.input .extra) := by
  obtain ⟨f, catalogued, eq⟩ := dispatch
  simp only [Syscalls.execute, catalogued, eq]
  exact runOutcome_release_rest k out answers rest (growingStacks body) v
    (growingStacks_run_ok body ⟨k,answers,[],none,cpu⟩ _ _ raw) kvm caller

/-- When the VFS returns before any user copy, the empty packet returns to the caller.
Every nonempty packet has trailing answers and the engine rejects it. -/
theorem no_copy_turn {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    {body : SysM Outcome} {v : BitVec 64}
    (dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body)
    (ret : ∀ answers cpu, body.run ⟨s.external,answers,[],some [],cpu⟩ =
      .ok (.returns v,⟨s.external,answers,[],some [],cpu⟩))
    (kvm : s.external.allKvmReferenced = true) (restart : Errno.restartCode? v = none)
    (empty : v.toInt.toNat = 0) : PipeTurn r := by
  obtain ⟨current, ⟨task, found, phase⟩, call⟩ := p
  have caller : s.external.currentTask?.isSome = true := by
    simp [KernelData.currentTask?, current, found]
  have exec (answers cpu) := execute_rest dispatch (ret answers cpu) kvm caller
  have ok := neutral_return ⟨current, ⟨task, found, phase⟩, call⟩
    frame safe quiet r (answers := []) (fun cpu => by simpa using exec [] cpu) restart empty
  obtain ⟨t, step, post⟩ := ok
  refine ⟨⟨[],t,step⟩, ?_⟩
  intro answers
  cases answers with
  | nil => exact .inr ⟨t,step,post⟩
  | cons hd tl =>
    exact .inl (engine_reply_input s l.tid task e (hd :: tl) .extra current found phase
      (quiet _ _ found).filters (by simpa using exec (hd :: tl) profileCpu))

theorem number_of_nat {e : SyscallEntry} {n : BitVec 64}
    (h : pipeNumber e = n.toNat) : e.context.get .rax &&& 0xffffffff = n :=
  BitVec.eq_of_toNat_eq h

theorem sink_fd {l s e} (frame : PipeFrame l s)
    (fd : (pipeArgs e).arg1 = 1 ∨ (pipeArgs e).arg1 = 2) :
    descriptorFile? s l.tid ((pipeArgs e).arg1.setWidth 32).toNat = some (pipeFile l.ports.sink 1) := by
  rcases fd with h | h <;> rw [h]
  · exact frame.stdout
  · exact frame.stderr

/-- An empty writev array returns zero before importing a buffer or publishing any bytes. -/
theorem empty_writev_turn {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    (nr : pipeNumber e = SYS_writev) (fd : (pipeArgs e).arg1 = 1 ∨ (pipeArgs e).arg1 = 2)
    (zero : (pipeArgs e).arg3 = 0) (kvm : s.external.allKvmReferenced = true) : PipeTurn r := by
  let a := Writev.Arguments.decode (pipeArgs e)
  obtain ⟨table, ft, d, df, ofile⟩ := resolve_fd p.1 (sink_fd frame fd)
  have id := number_of_nat (n := Writev.number) nr
  refine no_copy_turn p frame safe quiet r (body := Writev.execute a) (v := 0)
    ⟨_, by rw [id]; rfl, rfl⟩ ?_ kvm (by decide) (by decide)
  intro answers cpu
  let ctx : Context := ⟨s.external,answers,[],some [],cpu⟩
  change (Writev.execute a).run ctx = _
  rw [LinuxUserProofs.EngineProjection.PipeVector.writev_pipe ctx d a df.symm ft r.selected
    (id := l.ports.sink) (by rw [ofile]; rfl) (by rw [ofile]; change (pipeFile 0 1).Writable; decide)]
  have n : a.count.toNat = 0 := by simp [a, Writev.Arguments.decode, zero]
  apply (vector_import true).1
  simp [importUserIovecs, n]
  rfl

/-- A zero scalar write reaches the pipe only when the original address is in user range.
Both the zero and EFAULT branches return visibly with the same endpoint state. -/
theorem zero_write_turn {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    (nr : pipeNumber e = SYS_write) (fd : (pipeArgs e).arg1 = 1 ∨ (pipeArgs e).arg1 = 2)
    (zero : (pipeArgs e).arg3 = 0) (kvm : s.external.allKvmReferenced = true) : PipeTurn r := by
  let a := Write.Arguments.decode (pipeArgs e)
  obtain ⟨table, ft, d, df, ofile⟩ := resolve_fd p.1 (sink_fd frame fd)
  have id := number_of_nat (n := Write.number) nr
  have z : a.count = 0 := zero
  by_cases valid : AddressSpace.isUserRange a.buffer.toNat a.count.toNat = true
  all_goals
    refine no_copy_turn p frame safe quiet r (body := Write.execute a)
      (v := if AddressSpace.isUserRange a.buffer.toNat a.count.toNat then 0 else Errno.EFAULT.result)
      ⟨_, by rw [id]; rfl, rfl⟩ ?_ kvm (by simp [valid]; decide) (by simp [valid] <;> decide)
    intro answers cpu
    let ctx : Context := ⟨s.external,answers,[],some [],cpu⟩
    change (Write.execute a).run ctx = _
    rw [write_pipe ctx d a df.symm ft r.selected (id := l.ports.sink)
      (by rw [ofile]; rfl) (by rw [ofile]; change (pipeFile 0 1).Writable; decide)]
    first | rw [ite_eq_left valid, ite_eq_left valid, z, scalar_zero] | rw [ite_eq_right valid, ite_eq_right valid]

/-- A zero read or a read on the drained, writerless source always completes.
The VFS range check precedes both early returns. -/
theorem drained_read_turn {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    (nr : pipeNumber e = SYS_read) (fd : (pipeArgs e).arg1 = 0)
    (finished : (pipeArgs e).arg3 = 0 ∨
      ∀ q, s.external.pipe? l.ports.source = some q → q.isEmpty = true)
    (kvm : s.external.allKvmReferenced = true) : PipeTurn r := by
  let a := Read.Arguments.decode (pipeArgs e)
  obtain ⟨table, ft, d, df, ofile⟩ := resolve_fd p.1 frame.stdin
  obtain ⟨q, queue⟩ := frame.source
  have number := number_of_nat (n := Read.number) nr
  have dfd : a.descriptor.toNat = d.descriptor := by rw [df]; simp [a, Read.Arguments.decode, fd]
  have stop : (min a.count.toNat maxRwCount == 0 || q.isEmpty) = true := by
    rcases finished with z | h
    · simp [a, Read.Arguments.decode, z]
    · simp [h q queue]
  by_cases valid : AddressSpace.isUserRange a.buffer.toNat a.count.toNat = true
  all_goals
    refine no_copy_turn p frame safe quiet r (body := Read.execute a)
      (v := if AddressSpace.isUserRange a.buffer.toNat a.count.toNat then 0 else Errno.EFAULT.result)
      ⟨_, by rw [number]; rfl, rfl⟩ ?_ kvm (by simp [valid]; decide) (by simp [valid] <;> decide)
    intro answers cpu
    let ctx : Context := ⟨s.external,answers,[],some [],cpu⟩
    change (Read.execute a).run ctx = _
    rw [read_pipe ctx d a dfd ft r.selected (id := l.ports.source)
      (by rw [ofile]; rfl) (by rw [ofile]; change (pipeFile 0 0).Readable; decide)]
  · rw [ite_eq_left valid, ite_eq_left valid, source_read ctx _ _ queue frame.closed]
    simp only [sourceResult, stop, ite_true]; rfl
  · rw [ite_eq_right valid, ite_eq_right valid]

/-- After a neutral VFS return, any trailing answers reject the packet. Otherwise the
same return value identifies the completed syscall for every CPU used by the model. -/
theorem neutral_rest {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    {as rest : List Answer} {body : SysM Outcome} {v : BitVec 64}
    (dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body)
    (ret : ∀ cpu, body.run ⟨s.external,as,[],some [],cpu⟩ =
      .ok (.returns v,⟨s.external,rest,[],some [],cpu⟩))
    (kvm : s.external.allKvmReferenced = true) (restart : Errno.restartCode? v = none)
    (empty : v.toInt.toNat = 0) :
    Engine.step P s (.reply as) = .reject ∨
      ∃ t, Engine.step P s (.reply as) = .next t [] ∧ PipeReturned r as t := by
  obtain ⟨current, ⟨task, found, phase⟩, call⟩ := p
  have caller : s.external.currentTask?.isSome = true := by simp [KernelData.currentTask?, current, found]
  have exec cpu := execute_rest dispatch (ret cpu) kvm caller
  cases rest with
  | nil =>
    exact .inr (neutral_return ⟨current,⟨task,found,phase⟩,call⟩ frame safe quiet r
      (fun cpu => by simpa using exec cpu) restart empty)
  | cons hd tl =>
    exact .inl (engine_reply_input s _ _ _ _ .extra current found phase (quiet _ _ found).filters
      (by simpa using exec profileCpu))

theorem refused_body {l s e} (p : PendingPipe l s e) (quiet : Quiet s.external)
    {as : List Answer} {body : SysM Outcome} {err : ReplyError}
    (dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body)
    (reject : body.run ⟨s.external,as,[],some [],profileCpu⟩ = .error (.input err))
    (code : err = .missing ∨ err = .invalid) :
    Engine.step P s (.reply as) = .reject := by
  obtain ⟨current, ⟨task, found, phase⟩, _⟩ := p
  apply engine_reply_input s _ task e as err current found phase (quiet _ _ found).filters
  obtain ⟨f, lookup, applied⟩ := dispatch
  simp only [Syscalls.execute, lookup, applied]
  apply runOutcome_release_error
  exact growingStacks_run_error body _ _ reject (by rcases code with rfl | rfl <;> intro _ _ _ _ h <;> cases h)

/-- readv and writev import the physical user array before touching the device.
The caller only has to classify the nonempty, successfully imported iterator. -/
theorem vector_answers {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    {body : SysM Outcome} {file : OpenFileId} {opened : OpenFile} {id : PipeId}
    {n : BitVec 32} {writing : Bool} {bs : List UserBuffer}
    (dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body)
    (vfs : ∀ as cpu, let ctx : Context := ⟨s.external,as,[],some [],cpu⟩
      body.run ctx = (Syscalls.Pipe.vector file opened id (pipeArgs e).arg2 n writing).run ctx)
    (vec : PipeVector s r.space e bs) (count : n.toNat = (pipeArgs e).arg3.toNat)
    (fast : n.toNat ≤ fastIovCount) (kvm : s.external.allKvmReferenced = true)
    (as : List Answer)
    (positive : ∀ rest, (bs.map (·.length)).sum ≠ 0 →
      (∀ cpu, (importUserIovecs (pipeArgs e).arg2 n.toNat).run ⟨s.external,as,[],some [],cpu⟩ =
        .ok (.imported ⟨bs,(bs.map (·.length)).sum⟩,⟨s.external,rest,[],some [],cpu⟩)) →
      Engine.step P s (.reply as) = .reject ∨
        ∃ t, Engine.step P s (.reply as) = .next t [] ∧ PipeReturned r as t) :
    Engine.step P s (.reply as) = .reject ∨
      ∃ t, Engine.step P s (.reply as) = .next t [] ∧ PipeReturned r as t := by
  obtain ⟨raw, len, range, array, imported⟩ := vec
  have eq := count.trans len.symm
  have imp cpu := import_mapped s.external r.space (pipeArgs e).arg2 raw as (some []) cpu
    r.selected (eq ▸ fast) range array
  rw [← eq] at imp
  cases packet : copyAnswers raw as with
  | error err =>
    apply Or.inl
    apply refused_body p quiet dispatch _ (copyAnswers_reject packet)
    rw [vfs]
    exact (vector_import writing (t := ⟨s.external,[],[],none,profileCpu⟩)).2.2 (.input err)
      (by simpa [packet] using imp profileCpu)
  | ok pair =>
    obtain ⟨error, rest⟩ := pair
    cases error with
    | some errno =>
      have ret cpu := (vector_import (file := file) (opened := opened) (id := id) writing (t := ⟨s.external,rest,[],some [],cpu⟩)).2.1 errno
        (by simpa only [packet, finishCopy] using imp cpu)
      rcases copyAnswers_errno packet with rfl | rfl <;>
        exact neutral_rest p frame safe quiet r dispatch (fun cpu => (vfs as cpu).trans (ret cpu))
          kvm (by decide) (by decide)
    | none =>
      by_cases zero : (bs.map (·.length)).sum = 0
      · refine neutral_rest p frame safe quiet r dispatch (v := 0) (rest := rest) ?_ kvm (by decide) (by decide)
        intro cpu
        rw [vfs]
        apply (vector_import writing).1
        simpa only [packet, imported, zero, ite_true, finishCopy] using imp cpu
      · exact positive rest zero (fun cpu => by simpa only [packet, imported, zero, ite_false, finishCopy] using imp cpu)

/-- A nonempty, one- or two-entry vector has a complete packet in either direction,
regardless of sink occupancy or the content available on stdin. -/
theorem vector_enabled {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    {body : SysM Outcome} {file : OpenFileId} {opened : OpenFile} {id : PipeId}
    {n : BitVec 32} {writing : Bool} {bs : List UserBuffer}
    (dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body)
    (vfs : ∀ as cpu, let ctx : Context := ⟨s.external,as,[],some [],cpu⟩
      body.run ctx = (Syscalls.Pipe.vector file opened id (pipeArgs e).arg2 n writing).run ctx)
    (vec : PipeVector s r.space e bs) (count : n.toNat = (pipeArgs e).arg3.toNat)
    (arity : n.toNat = 1 ∨ n.toNat = 2) (kvm : s.external.allKvmReferenced = true) :
    ∃ answers t, Engine.step P s (.reply answers) = .next t [] := by
  obtain ⟨raw, len, range, array, _⟩ := vec
  have length := count.trans len.symm
  have positive : 0 < raw.length := by omega
  have bounds := range (List.ne_nil_of_length_pos positive)
  have first := range_slice bounds (Nat.le_refl _) (show (pipeArgs e).arg2.toNat + 16 ≤ _ by omega)
  obtain ⟨bytes,mem,_⟩ := array 0 positive
  simp only [Nat.mul_zero, Nat.add_zero] at mem
  have full : r.space.accessiblePrefix s.external.backing .read (pipeArgs e).arg2.toNat 16 = 16 := by
    by_cases h : r.space.accessiblePrefix s.external.backing .read (pipeArgs e).arg2.toNat 16 = 16
    · exact h
    · simp [AddressSpace.readBytes, h, guard, failure] at mem
  have packet cpu := vector_packet s.external r.space file opened id (pipeArgs e).arg2 n writing r.selected arity
    (by simpa only [Iovec.size, length] using bounds) first full (some []) cpu
  obtain ⟨cur,⟨task,ht,phase⟩,call⟩ := p
  have current : s.external.currentTask?.isSome = true := by simp [KernelData.currentTask?, cur, ht]
  have ran cpu := execute_rest dispatch ((vfs _ cpu).trans (packet cpu)) kvm current
  obtain ⟨t,step,_⟩ := neutral_return ⟨cur,⟨task,ht,phase⟩,call⟩ frame safe quiet r
    (fun cpu => by simpa using ran cpu) (by decide) (by decide)
  exact ⟨_,t,step⟩

/-- EOF for a real two-entry musl readv, on every packet. Iovec faults and zero
imported length return before the source queue is inspected. -/
theorem drained_readv_turn {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    (nr : pipeNumber e = SYS_readv) (fd : (pipeArgs e).arg1 = 0)
    (arity : (pipeArgs e).arg3 = 2) {bs : List UserBuffer} (vec : PipeVector s r.space e bs)
    {q : LinuxUser.Pipe} (source : s.external.pipe? l.ports.source = some q)
    (eof : q.isEmpty = true) (kvm : s.external.allKvmReferenced = true) : PipeTurn r := by
  let a := Readv.Arguments.decode (pipeArgs e)
  let body := Readv.execute a
  obtain ⟨table, ft, d, df, ofile⟩ := resolve_fd p.1 frame.stdin
  have num := number_of_nat (n := Readv.number) nr
  have dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body := ⟨_, by rw [num]; rfl, rfl⟩
  have count : a.count.toNat = 2 := by simp [a, Readv.Arguments.decode, arity]
  have size : a.count.toNat = (pipeArgs e).arg3.toNat := by rw [count, arity]; rfl
  have vfs (as cpu) := LinuxUserProofs.EngineProjection.PipeVector.readv_pipe
    (⟨s.external,as,[],some [],cpu⟩ : Context) d a (by rw [df]; simp [a, Readv.Arguments.decode, fd])
    ft r.selected (id := l.ports.source) (by rw [ofile]; rfl)
      (by rw [ofile]; change (pipeFile 0 0).Readable; decide)
  refine ⟨vector_enabled p frame safe quiet r (body := body) (file := d.entry.openFileId) (opened := d.openFile)
    (id := l.ports.source) (n := a.count) (writing := false) dispatch vfs vec size (.inr count) kvm, ?_⟩
  intro as
  apply vector_answers p frame safe quiet r (body := body) (file := d.entry.openFileId) (opened := d.openFile)
    (id := l.ports.source) (n := a.count) (writing := false) dispatch vfs vec size (by rw [count]; decide) kvm
  intro rest _ imported
  refine neutral_rest p frame safe quiet r dispatch (v := 0) (rest := rest) ?_ kvm (by decide) (by decide)
  intro cpu
  change (Readv.execute a).run _ = _
  rw [vfs]
  change (Syscalls.Pipe.vector d.entry.openFileId d.openFile l.ports.source (pipeArgs e).arg2 a.count false).run _ = _
  rw [source_readv _ _ d.entry.openFileId d.openFile source frame.closed _ _ _ (imported cpu)]
  simp [sourceResult, eof]; rfl

end ProvableZdr.Llama2c.Pipe
