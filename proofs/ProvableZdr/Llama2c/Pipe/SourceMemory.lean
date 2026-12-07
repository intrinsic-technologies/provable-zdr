import ProvableZdr.Llama2c.Pipe.ReadMemory

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition
open LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- A witness for this particular engine successor and its frozen syscall observation. -/
def ReadWitness {l s e} (r : PipeRequest l s e) (as : List Answer) (t : KernelState) : Prop :=
  ∃ q copied value, ReadCopy r as t q copied value

theorem read_without_copy {l s e} (p : PendingPipe l s e) (safe : Safe l.initial s l.tid l.ports)
    (quiet : PipeQuiet s) (r : PipeRequest l s e) {q : LinuxUser.Pipe}
    (queue : s.external.pipe? l.ports.source = some q) {as rest : List Answer} {body : SysM Outcome} {v : BitVec 64}
    (dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧ f (pipeArgs e) = growingStacks body)
    (ret : ∀ cpu, body.run ⟨s.external,as,[],some [],cpu⟩ = .ok (.returns v,⟨s.external,rest,[],some [],cpu⟩))
    (packet : rest = [] → (readCount? as).getD 0 = 0)
    (restart : Errno.restartCode? v = none) (zero : v.toInt.toNat = 0)
    {t events} (next : Engine.step P s (.reply as) = .next t events) : ReadWitness r as t := by
  have ⟨done,call,bk,sp,sel⟩ := accepted_read_body p safe quiet.1 r dispatch ret quiet.2 restart (PipeEffects.refl _) rfl next
  refine ⟨q,0,v.toInt,queue,call,Nat.zero_le _,packet done,?_,?_,sp,sel⟩
  · rw [zero]; exact Nat.eq_zero_of_le_zero (consumed_le q _ 0).2 |>.symm
  · simpa [sourceWrites,applyWrites] using bk

/-- Lift an accepted iterator, with the actual imported source buffers and the
remaining packet, through scatter, pipe accounting, syscall dispatch and resume. -/
theorem read_iterator_memory {l s e} (p : PendingPipe l s e) (safe : Safe l.initial s l.tid l.ports)
    (quiet : PipeQuiet s) (r : PipeRequest l s e) (read : r.writing = false) {q : LinuxUser.Pipe}
    (queue : s.external.pipe? l.ports.source = some q) {as tail : List Answer} {body : SysM Outcome}
    (dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧ f (pipeArgs e) = growingStacks body)
    (via : ∀ cpu, body.run ⟨s.external,as,[],some [],cpu⟩ =
      sourceResult ⟨s.external,tail,[],some [],cpu⟩ l.ports.source q r.buffers (r.buffers.map (·.length)).sum)
    (packet : readCount? as = readCount? tail)
    (bound : (r.buffers.map (·.length)).sum ≤ maxRwCount)
    {t events} (next : Engine.step P s (.reply as) = .next t events) : ReadWitness r as t := by
  let n := (r.buffers.map (·.length)).sum
  by_cases stop : (n == 0 || q.isEmpty) = true
  · apply read_without_copy p safe quiet r queue dispatch (v := 0) (rest := tail) _ (fun h => by rw [packet,h]; rfl) (by decide) (by decide) next
    intro cpu
    rw [via]
    change sourceResult _ _ _ _ n = _
    simp [sourceResult,stop]; rfl
  have active : (n == 0 || q.isEmpty) = false := by simpa using stop
  have ⟨cur,⟨task,ht,_⟩,_⟩ := p
  have caller : s.external.currentTask? = some task := by simp [KernelData.currentTask?,cur,ht]
  have space : s.external.space? task.space = some r.space := by
    simpa only [KernelData.currentSpace?,caller,Option.bind_some] using r.selected
  have access := r.access
  simp only [read,Bool.false_eq_true,ite_false] at access
  have source : pipeBytes s l.ports.source = q.buffers.flatMap (·.bytes) := by simp [pipeBytes,queue]
  have limit : (q.peek n).length ≤ (pipeBytes s l.ports.source).length := by
    simp only [LinuxUser.Pipe.peek,source,List.length_take]; exact Nat.min_le_right ..
  have slices := writable_of_site safe ht space r.buffers _ _ limit access
  rcases scatter_answers_with_packet r.buffers (q.peek n) tail caller space slices with
    ⟨err,code,fault⟩ | ⟨copied,bk,rest,cap,_,stored,select,scatter⟩
  · have reject := refused_body p quiet.1 dispatch (as := as) (err := err) (by
      rw [via]; change sourceResult _ _ _ _ n = _; simp only [sourceResult,active,Bool.false_eq_true,ite_false,fault]; rfl) code
    rw [reject] at next; cases next
  · let used := q.consumedLength n copied
    let v := if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used
    let out := afterRead s.external bk l.ports.source q used
    have ⟨phys,plain,_⟩ := read_effect s.external bk l.ports.source q used queue quiet.2
    have size : used ≤ maxRwCount := Nat.le_trans (consumed_le q n copied).1 bound
    have signed : v.toInt.toNat = used := by
      by_cases z : used = 0
      · rw [show v = Errno.EFAULT.result by simp [v,z],z]; decide
      · simp [v,z,signed_count size]
    have restart : Errno.restartCode? v = none := by
      by_cases z : used = 0
      · rw [show v = Errno.EFAULT.result by simp [v,z]]; decide
      · simpa [v,z] using restartCode?_ofNat size
    have ret cpu : body.run ⟨s.external,as,[],some [],cpu⟩ = .ok (.returns v,⟨out,rest,[],some [],cpu⟩) := by
      rw [via]; change sourceResult _ _ _ _ n = _
      simp only [sourceResult,active,Bool.false_eq_true,ite_false,scatter]; rfl
    have unchanged : out.spaces = s.external.spaces ∧ out.backing = bk := by
      dsimp only [out,afterRead]; split <;> exact ⟨rfl,rfl⟩
    have ⟨done,call,mem,spaces,sel⟩ := accepted_read_body p safe quiet.1 r dispatch ret plain restart phys unchanged.1 next
    refine ⟨q,copied,v.toInt,queue,call,cap,by rw [packet]; exact select done,signed,?_,spaces,sel⟩
    have fits : copied ≤ n := by simp only [LinuxUser.Pipe.peek,List.length_take] at cap; omega
    rw [mem,unchanged.2,← stored]
    simp only [sourceWrites,source,LinuxUser.Pipe.peek,List.take_take,Nat.min_eq_left fits]

end ProvableZdr.Llama2c.Pipe
