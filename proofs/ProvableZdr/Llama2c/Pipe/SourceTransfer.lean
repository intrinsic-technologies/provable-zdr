import ProvableZdr.Llama2c.Pipe.VectorBounds
import ProvableZdr.Llama2c.Pipe.Scatter
import ProvableZdr.Llama2c.Pipe.SiteReturn

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition
open LinuxUser.Syscalls LinuxUser.Syscalls.Files

theorem writable_of_site {l : Launch} {s : KernelState} {t sp}
    (safe : Safe l.initial s l.tid l.ports) (task : s.external.task? l.tid = some t)
    (space : s.external.space? t.space = some sp) (bs : List UserBuffer) (left offered : Nat)
    (cap : offered ≤ left) (access : PipeAccess s sp .write bs left) :
    WritableSlices sp s.external.backing bs offered := by
  induction bs generalizing left offered with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨first,tail⟩ := access
    refine ⟨fun pos => ?_, ih _ _ (by omega) tail⟩
    obtain ⟨range,mapped⟩ := first (by omega)
    have full := full_slice (start := b.address) (count := min b.length offered) mapped (by omega) (by omega)
    exact ⟨range_slice range (by omega) (by omega),full,noFile_of_writable safe task space full (by omega)⟩

def afterRead (k : KernelData) (bk : BackingStore) (id : PipeId) (q : LinuxUser.Pipe) (used : Nat) : KernelData :=
  let rest := q.consume used
  let out := {k with backing := bk, pipes := k.pipes.insert id rest}
  if q.isFull && rest.buffers.length < q.buffers.length then out.notifyPipeWriters id (Poll.writableMask.setWidth 32)
  else out

theorem read_effect (k : KernelData) (bk : BackingStore) (id : PipeId) (q : LinuxUser.Pipe) (used : Nat)
    (found : k.pipe? id = some q) (noKvm : NoKvm k) :
    let out := afterRead k bk id q used
    PipeEffects k out ∧ NoKvm out ∧ out.pipes = k.pipes.insert id (q.consume used) := by
  dsimp only [afterRead]
  let u := {k with backing := bk, pipes := k.pipes.insert id (q.consume used)}
  have store := PipeEffects.store k bk (k.pipes.insert id (q.consume used)) (KeepsReaders.insert found rfl)
  have plain : NoKvm u := ⟨noKvm.files, noKvm.vms⟩
  split
  · exact ⟨store.trans (PipeEffects.epolls u _), noKvm_epolls plain _, rfl⟩
  · exact ⟨store,plain,rfl⟩

theorem signed_count {n : Nat} (bound : n ≤ maxRwCount) : (BitVec.ofNat 64 n).toInt.toNat = n := by
  rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le] <;> unfold maxRwCount at bound <;> omega

private theorem read_post {l s e} (r : PipeRequest l s e) (read : r.writing = false)
    (frame : PipeFrame l s) {q : LinuxUser.Pipe} (queue : s.external.pipe? l.ports.source = some q)
    (bk : BackingStore) {used : Nat} (within : used ≤ (r.buffers.map (·.length)).sum)
    (bound : used ≤ maxRwCount) (noKvm : NoKvm s.external) :
    let k := afterRead s.external bk l.ports.source q used
    let v := if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used
    PipeEffects s.external k ∧ PipeFrame l {s with external := k} ∧ NoKvm k ∧
      Errno.restartCode? v = none ∧ QueueReturn r k v := by
  intro k v
  obtain ⟨phys,plain,qs⟩ := read_effect s.external bk l.ports.source q used queue noKvm
  have src : k.pipe? l.ports.source = some (q.consume used) := by simp [KernelData.pipe?, k, qs]
  have sink : k.pipe? l.ports.sink = s.external.pipe? l.ports.sink := by
    change k.pipes.get? l.ports.sink = _
    rw [show k.pipes = _ from qs, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
    simp [l.ok.distinct, KernelData.pipe?]
  have num : v.toInt.toNat = used := by
    by_cases z : used = 0
    · subst used; decide
    · simp [v,z,signed_count bound]
  have restart : Errno.restartCode? v = none := by
    by_cases z : used = 0
    · simp [v,z]; decide
    · simpa [v,z] using restartCode?_ofNat bound
  refine ⟨phys,phys.frame frame ⟨_,src⟩ (sink ▸ frame.sink),plain,restart,?_,?_⟩
  · rw [num]; exact within
  · simp only [read, Bool.false_eq_true, ite_false, num, pipeBytes, src, queue, sink, Option.map_some,
      Option.getD_some, consume_bytes, and_self]

/-- Any source scatter with a positive request and a nonempty pipe either rejects the
answer or returns after consuming exactly the completed pipe-buffer shares. -/
theorem source_data {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (r : PipeRequest l s e) (read : r.writing = false)
    {q : LinuxUser.Pipe} (queue : s.external.pipe? l.ports.source = some q)
    (active : ((r.buffers.map (·.length)).sum == 0 || q.isEmpty) = false)
    (bounded : (r.buffers.map (·.length)).sum ≤ maxRwCount) (noKvm : NoKvm s.external)
    (as : List Answer) :
    let n := (r.buffers.map (·.length)).sum
    (∃ err, (err = .missing ∨ err = .invalid) ∧ ∀ cpu,
      sourceResult ⟨s.external,as,[],some [],cpu⟩ l.ports.source q r.buffers n = .error (.input err)) ∨
    ∃ v k rest, PipeEffects s.external k ∧ PipeFrame l {s with external := k} ∧ NoKvm k ∧
      Errno.restartCode? v = none ∧ QueueReturn r k v ∧ ∀ cpu,
      sourceResult ⟨s.external,as,[],some [],cpu⟩ l.ports.source q r.buffers n =
        .ok (.returns v,⟨k,rest,[],some [],cpu⟩) := by
  intro n
  change (n == 0 || q.isEmpty) = false at active
  obtain ⟨cur,⟨t,ht,_⟩,_⟩ := p
  have task : s.external.currentTask? = some t := by simp [KernelData.currentTask?,cur,ht]
  have space : s.external.space? t.space = some r.space := by
    simpa only [KernelData.currentSpace?,task,Option.bind_some] using r.selected
  have access := r.access
  simp only [read, Bool.false_eq_true,ite_false] at access
  have len : (q.peek n).length ≤ (pipeBytes s l.ports.source).length := by simpa only [LinuxUser.Pipe.peek,pipeBytes,queue,Option.map_some,Option.getD_some,List.length_take] using Nat.min_le_right n (q.buffers.flatMap (·.bytes)).length
  have slices := writable_of_site safe ht space r.buffers _ _ len access
  rcases scatter_answers r.buffers (q.peek n) as task space slices with ⟨err,code,stop⟩ | ⟨copied,bk,rest,_,_,ret⟩
  · exact .inl ⟨err,code,fun cpu => by simp only [sourceResult,active,Bool.false_eq_true,ite_false,stop]; rfl⟩
  · let used := q.consumedLength n copied
    have fits : used ≤ n := (consumed_le q n copied).1
    have post := read_post r read frame queue bk fits (Nat.le_trans fits bounded) noKvm
    exact .inr ⟨_,_,rest,post.1,post.2.1,post.2.2.1,post.2.2.2.1,post.2.2.2.2,fun cpu => by
      simp only [sourceResult,active,Bool.false_eq_true,ite_false,ret]; rfl⟩

/-- Classify a physical scalar read, including a nonempty scatter, all partial fault
counts, a completely drained pipe and the outer access_ok error. -/
theorem scalar_read_turn {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external)
    (r : PipeRequest l s e) (read : r.writing = false) (buffers : r.buffers = scalarBuffers e)
    (nr : pipeNumber e = SYS_read) (fd : (pipeArgs e).arg1 = 0) (noKvm : NoKvm s.external) : PipeTurn r := by
  let a := Read.Arguments.decode (pipeArgs e)
  let n := min a.count.toNat maxRwCount
  let body := Read.execute a
  obtain ⟨tab,ft,d,df,opened⟩ := resolve_fd p.1 frame.stdin
  obtain ⟨q,queue⟩ := frame.source
  have num := number_of_nat (n := Read.number) nr
  have dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧
      f (pipeArgs e) = growingStacks body := ⟨_,by rw [num]; rfl,rfl⟩
  have dfd : a.descriptor.toNat = d.descriptor := by rw [df]; simp [a, Read.Arguments.decode, fd]
  have vfs (as cpu) := read_pipe (⟨s.external,as,[],some [],cpu⟩ : Context) d a dfd ft r.selected
    (id := l.ports.source) (by rw [opened]; rfl) (by rw [opened]; change (pipeFile 0 0).Readable; decide)
  by_cases valid : AddressSpace.isUserRange a.buffer.toNat a.count.toNat = true
  case neg =>
    exact no_copy_turn p frame safe quiet r dispatch (v := Errno.EFAULT.result)
      (fun as cpu => by simpa only [valid,Bool.false_eq_true,ite_false] using vfs as cpu) noKvm.allKvmReferenced (by decide) (by decide)
  by_cases active : (n == 0 || q.isEmpty) = true
  case pos =>
    exact no_copy_turn p frame safe quiet r dispatch (v := 0) (fun as cpu => by
      rw [show body = Read.execute a from rfl,vfs,ite_eq_left valid,source_read _ _ _ queue frame.closed]
      change sourceResult _ _ _ _ n = _; simp [sourceResult,active]; rfl)
      noKvm.allKvmReferenced (by decide) (by decide)
  have bs : r.buffers = [⟨a.buffer.toNat,n⟩] := buffers
  have sum : (r.buffers.map (·.length)).sum = n := by simp [bs]
  have classification (as) := source_data p frame safe r read queue (by rw [sum]; simpa using active)
    (by rw [sum]; exact Nat.min_le_right ..) noKvm as
  have via (as cpu) : body.run ⟨s.external,as,[],some [],cpu⟩ =
      sourceResult ⟨s.external,as,[],some [],cpu⟩ l.ports.source q r.buffers (r.buffers.map (·.length)).sum := by
    rw [show body = Read.execute a from rfl,vfs,ite_eq_left valid,sum,bs]
    exact source_read _ _ _ queue frame.closed _ _
  have reply (as) :
      Engine.step P s (.reply as) = .reject ∨ ∃ t, Engine.step P s (.reply as) = .next t [] ∧ PipeReturned r as t := by
    rcases classification as with ⟨err,code,stop⟩ | ⟨v,k,rest,phys,fr,plain,restart,data,h⟩
    · exact .inl (refused_body p quiet dispatch ((via as profileCpu).trans (stop profileCpu)) code)
    · have result := returned_rest p safe quiet r dispatch (fun cpu => (via as cpu).trans (h cpu))
        plain.allKvmReferenced restart phys fr data
      by_cases consumed : rest = []
      · exact .inr (result.1 consumed)
      · exact .inl (result.2 consumed)
  refine ⟨?_,reply⟩
  have ready : let bytes := q.peek n; let size := min n bytes.length; 0 < size →
      AddressSpace.isUserRange a.buffer.toNat size = true ∧
        r.space.accessiblePrefix s.external.backing .write a.buffer.toNat size = size := by
    intro bytes size pos
    have h := r.access
    rw [bs,read] at h
    simp only [Bool.false_eq_true,ite_false] at h
    have orig := h.1
    have limit : bytes.length ≤ (pipeBytes s l.ports.source).length := by
      simpa only [bytes,LinuxUser.Pipe.peek,pipeBytes,queue,Option.map_some,Option.getD_some,List.length_take]
        using Nat.min_le_right n (q.buffers.flatMap (·.bytes)).length
    have bound : size ≤ min n (pipeBytes s l.ports.source).length := by dsimp [size]; omega
    obtain ⟨range,full⟩ := orig (by dsimp only; omega)
    dsimp only at range full
    exact ⟨range_slice range (by omega) (by omega),full_slice full (by omega) (by omega)⟩
  obtain ⟨as,v,after,ran,done⟩ := source_packet s.external r.space d.entry.openFileId d.openFile
    l.ports.source q queue frame.closed r.selected a.buffer a.count (some []) profileCpu ready
  rw [source_read _ _ _ queue frame.closed] at ran
  change sourceResult _ _ q [⟨a.buffer.toNat,n⟩] n = _ at ran
  rw [← bs, ← sum] at ran
  rcases classification as with ⟨_,_,stop⟩ | ⟨v',k,rest,phys,fr,plain,restart,data,ret⟩
  · rw [stop] at ran; cases ran
  · rw [ret] at ran
    cases ran
    obtain ⟨t,step,_⟩ := (returned_rest p safe quiet r dispatch (fun cpu => (via as cpu).trans (ret cpu))
      plain.allKvmReferenced restart phys fr data).1 done
    exact ⟨as,t,step⟩

/-- All replies at a physical two-entry readv, including partial scatters. -/
theorem vector_read_turn {l s e} (p : PendingPipe l s e) (frame : PipeFrame l s)
    (safe : Safe l.initial s l.tid l.ports) (quiet : Quiet s.external) (r : PipeRequest l s e)
    (nr : pipeNumber e = SYS_readv) (fd : (pipeArgs e).arg1 = 0)
    (arity : (pipeArgs e).arg3 = 2) (vec : PipeVector s r.space e r.buffers)
    (read : r.writing = false) (noKvm : NoKvm s.external) : PipeTurn r := by
  obtain ⟨q,source⟩ := frame.source
  have kvm := noKvm.allKvmReferenced
  by_cases eof : q.isEmpty = true
  · exact drained_readv_turn p frame safe quiet r nr fd arity vec source eof kvm
  have ⟨raw,len,_,_,decoded⟩ := vec
  have bound := (import_bounds (raw := raw) (by rw [len,arity]; decide) decoded).1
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
  intro rest nz imported
  have via cpu : body.run ⟨s.external,as,[],some [],cpu⟩ =
      sourceResult ⟨s.external,rest,[],some [],cpu⟩ l.ports.source q r.buffers (r.buffers.map (·.length)).sum :=
    (vfs as cpu).trans (source_readv _ _ _ _ source frame.closed _ _ _ (imported cpu))
  rcases source_data p frame safe r read source (by simp [nz,eof]) bound noKvm rest with
    ⟨err,code,stop⟩ | ⟨v,k,tail,phys,fr,plain,restart,data,ret⟩
  · exact .inl (refused_body p quiet dispatch ((via profileCpu).trans (stop profileCpu)) code)
  · have result := returned_rest p safe quiet r dispatch (fun cpu => (via cpu).trans (ret cpu))
        plain.allKvmReferenced restart phys fr data
    by_cases done : tail = []
    · exact .inr (result.1 done)
    · exact .inl (result.2 done)

end ProvableZdr.Llama2c.Pipe
