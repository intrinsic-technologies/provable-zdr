import ProvableZdr.Llama2c.Pipe.SinkReturn
import ProvableZdr.Llama2c.Pipe.SiteGather

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition
open LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem charge_bound {l s e} (r : PipeRequest l s e) (write : r.writing = true)
    {q : LinuxUser.Pipe} (found : s.external.pipe? l.ports.sink = some q) :
    queued q + (r.buffers.map (·.length)).sum ≤ Spec.Llama2c.outMax := by
  obtain ⟨credit⟩ := r.charge write
  rw [queued_eq found,← credit.demand]
  have := credit.bound
  omega

private theorem write_response {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    (write : r.writing = true) (noKvm : NoKvm s.external) {q : LinuxUser.Pipe}
    (queue : s.external.pipe? l.ports.sink = some q) (packed : Packed q)
    {body : SysM Outcome} (dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body)
    (size : r.bytes.length = (r.buffers.map (·.length)).sum) (pos : 0 < r.bytes.length)
    (small : r.bytes.length ≤ LinuxUser.Pipe.pageSize) {segments : Nat} {as tail : List Answer}
    (via : ∀ cpu, body.run ⟨s.external,as,[],some [],cpu⟩ =
      writePacket ⟨s.external,tail,[],some [],cpu⟩ l.ports.sink q r.bytes.length segments r.bytes) :
    (Engine.step P s (.reply as) = .reject ∨
      ∃ t, Engine.step P s (.reply as) = .next t [] ∧ PipeReturned r as t) ∧
    (tail = [] → ∃ t, Engine.step P s (.reply as) = .next t []) := by
  rcases sink_packet r write frame noKvm queue packed size pos small segments tail with stop |
    ⟨v,k,rest,phys,fr,plain,restart,data,ret⟩
  · refine ⟨.inl (refused_body p quiet dispatch ((via profileCpu).trans (stop profileCpu)) (.inr rfl)),?_⟩
    rintro rfl
    have impossible := stop profileCpu
    cases impossible
  · have h := returned_rest p safe quiet r dispatch (fun cpu => (via cpu).trans (ret cpu))
        plain.allKvmReferenced restart phys fr data
    by_cases done : rest = []
    · obtain ⟨t,step,post⟩ := h.1 done
      exact ⟨.inr ⟨t,step,post⟩,fun _ => ⟨t,step⟩⟩
    · refine ⟨.inl (h.2 done),?_⟩
      rintro rfl
      have imp := ret profileCpu
      have tails := congrArg (fun out : Except Stop (Outcome × Context) =>
        match out with | .ok (_,ctx) => ctx.answers | .error _ => []) imp
      exact False.elim (done tails.symm)

/-- Real scalar write to stdout or stderr. All admissible one-page writes either publish
the gathered bytes or return a supported error with zero bytes published. -/
theorem scalar_write_turn {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    (nr : pipeNumber e = SYS_write) (fd : (pipeArgs e).arg1 = 1 ∨ (pipeArgs e).arg1 = 2)
    (write : r.writing = true) (bs : r.buffers = scalarBuffers e)
    (small : (r.buffers.map (·.length)).sum ≤ LinuxUser.Pipe.pageSize)
    (noKvm : NoKvm s.external) : PipeTurn r := by
  let a := Write.Arguments.decode (pipeArgs e)
  let body := Write.execute a
  by_cases z : (pipeArgs e).arg3 = 0
  · exact zero_write_turn p frame safe quiet r nr fd z noKvm.allKvmReferenced
  obtain ⟨_,ft,d,df,ofile⟩ := resolve_fd p.1 (sink_fd frame fd)
  obtain ⟨q,queue,packed⟩ := frame.sink
  have num := number_of_nat (n := Write.number) nr
  have dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body := ⟨_,by rw [num]; rfl,rfl⟩
  have vfs (as cpu) := write_pipe (⟨s.external,as,[],some [],cpu⟩ : Context) d a df.symm ft r.selected
    (id := l.ports.sink) (by rw [ofile]; rfl) (by rw [ofile]; change (pipeFile 0 1).Writable; decide)
  by_cases range : AddressSpace.isUserRange a.buffer.toNat a.count.toNat = true
  case neg =>
    exact no_copy_turn p frame safe quiet r dispatch (v := Errno.EFAULT.result)
      (fun as cpu => by simpa only [range,Bool.false_eq_true,ite_false] using vfs as cpu)
      noKvm.allKvmReferenced (by decide) (by decide)
  let n := min a.count.toNat maxRwCount
  have buf : r.buffers = [⟨a.buffer.toNat,n⟩] := bs
  have sum : (r.buffers.map (·.length)).sum = n := by simp [buf]
  have nonzero : a.count.toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
  have pos : 0 < n := Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero nonzero,by decide⟩
  obtain ⟨size,segments,gather⟩ := site_gather r write (by simp [buf]) (by rw [sum]; omega)
  have bound := charge_bound r write queue
  have via (as cpu) : body.run ⟨s.external,as,[],some [],cpu⟩ =
      writePacket ⟨s.external,as,[],some [],cpu⟩ l.ports.sink q r.bytes.length segments r.bytes := by
    rw [show body = Write.execute a from rfl,vfs,ite_eq_left range]
    rw [sum] at small bound size
    rw [size]
    apply (packet_write (ctx := ⟨s.external,as,[],some [],cpu⟩) (opened := d.openFile) queue frame.reader packed
      (by rw [ofile]; simp [pipeFile, OpenFile.hasFlag]; decide) pos small bound size).1
      a.buffer a.count rfl
    intro tail fault
    simpa [buf] using gather tail fault cpu
  have result (as : List Answer) := write_response p frame safe quiet r write noKvm queue packed dispatch size
    (by rw [size,sum]; exact pos) (by rw [size]; exact small) (as := as) (via as)
  obtain ⟨t,go⟩ := (result []).2 rfl
  exact ⟨⟨[],t,go⟩,fun as => (result as).1⟩

/-- Writev imports its saved zero, one or two entries, then executes the one-page write. -/
theorem vector_write_turn {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    (nr : pipeNumber e = SYS_writev) (fd : (pipeArgs e).arg1 = 1 ∨ (pipeArgs e).arg1 = 2)
    (arity : (pipeArgs e).arg3.toNat ≤ 2) (vec : PipeVector s r.space e r.buffers) (write : r.writing = true)
    (small : (r.buffers.map (·.length)).sum ≤ LinuxUser.Pipe.pageSize)
    (noKvm : NoKvm s.external) : PipeTurn r := by
  let a := Writev.Arguments.decode (pipeArgs e)
  let body := Writev.execute a
  by_cases z : (pipeArgs e).arg3 = 0
  · exact empty_writev_turn p frame safe quiet r nr fd z noKvm.allKvmReferenced
  obtain ⟨_,ft,d,df,ofile⟩ := resolve_fd p.1 (sink_fd frame fd)
  obtain ⟨q,queue,packed⟩ := frame.sink
  have num := number_of_nat (n := Writev.number) nr
  have dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body := ⟨_,by rw [num]; rfl,rfl⟩
  have vfs (as cpu) := LinuxUserProofs.EngineProjection.PipeVector.writev_pipe
    (⟨s.external,as,[],some [],cpu⟩ : Context) d a df.symm ft r.selected
    (id := l.ports.sink) (by rw [ofile]; rfl) (by rw [ofile]; change (pipeFile 0 1).Writable; decide)
  have count : a.count.toNat = (pipeArgs e).arg3.toNat := by
    change ((pipeArgs e).arg3.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  have nz : (pipeArgs e).arg3.toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
  have ⟨raw,len,_,_,decoded⟩ := vec
  have bounds := import_bounds (show raw.length ≤ 2 by omega) decoded
  have length : r.buffers.length ≤ 2 := Nat.le_trans (Nat.le_of_eq bounds.2) (by omega)
  refine ⟨vector_enabled p frame safe quiet r (body := body) (file := d.entry.openFileId) (opened := d.openFile)
    (id := l.ports.sink) (n := a.count) (writing := true) dispatch vfs vec count (by omega) noKvm.allKvmReferenced,?_⟩
  intro as
  apply vector_answers p frame safe quiet r (body := body) (file := d.entry.openFileId) (opened := d.openFile)
    (id := l.ports.sink) (n := a.count) (writing := true) dispatch vfs vec count
    (by rw [count]; exact Nat.le_trans arity (by decide)) noKvm.allKvmReferenced
  intro tail positive imported
  obtain ⟨size,segments,gather⟩ := site_gather r write length positive
  have pos := Nat.pos_of_ne_zero positive
  have bound := charge_bound r write queue
  have via cpu : body.run ⟨s.external,as,[],some [],cpu⟩ =
      writePacket ⟨s.external,tail,[],some [],cpu⟩ l.ports.sink q r.bytes.length segments r.bytes := by
    rw [show body = Writev.execute a from rfl,vfs,size]
    exact (packet_write (ctx := ⟨s.external,tail,[],some [],cpu⟩) (opened := d.openFile) queue frame.reader packed
      (by rw [ofile]; simp [pipeFile, OpenFile.hasFlag]; decide) pos small bound size).2
      _ _ _ _ (imported cpu) rfl (fun t fault => gather t fault cpu)
  exact (write_response p frame safe quiet r write noKvm queue packed dispatch size
    (by rw [size]; exact pos) (by rw [size]; exact small) via).1

end ProvableZdr.Llama2c.Pipe
