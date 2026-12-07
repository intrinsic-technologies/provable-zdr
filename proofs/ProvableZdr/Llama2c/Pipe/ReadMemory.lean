import ProvableZdr.Llama2c.Pipe.ReadFault

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition
open LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Ordered byte stores of the actual source prefix, including any trailing
bytes of a pipe-buffer share that the syscall did not report. -/
def sourceWrites {l s e} (r : PipeRequest l s e) (copied : Nat) : List (Nat × UInt8) :=
  scatterWrites r.buffers ((pipeBytes s l.ports.source).take copied)

/-- An observed source read. The completed call fixes the signed return. The
pre-call source pipe fixes the consumed shares, and the full backing-store
equality records even writes past the reported count. -/
structure ReadCopy {l s e} (r : PipeRequest l s e) (as : List Answer) (t : KernelState)
    (q : LinuxUser.Pipe) (copied : Nat) (value : Int) : Prop where
  queue : s.external.pipe? l.ports.source = some q
  call : ∃ c, Ladder.completedSyscall P s as = some c ∧ c.result = some value
  offered : copied ≤ (q.peek (r.buffers.map (·.length)).sum).length
  chosen : (readCount? as).getD 0 = copied
  reported : value.toNat = q.consumedLength (r.buffers.map (·.length)).sum copied
  backing : t.external.backing = applyWrites r.space s.external.backing (sourceWrites r copied)
  spaces : t.external.spaces = s.external.spaces
  selected : t.external.currentSpace? = some r.space

theorem ReadCopy.prefix {l s e r as t q copied value} (h : @ReadCopy l s e r as t q copied value) :
    (sourceWrites r copied).map Prod.snd = (pipeBytes s l.ports.source).take copied := by
  have le := h.offered
  simp only [LinuxUser.Pipe.peek,List.length_take] at le
  apply scatterWrites_values
  simp only [List.length_take]
  omega

theorem ReadCopy.reported_le_copied {l s e r as t q copied value} (h : @ReadCopy l s e r as t q copied value) :
    value.toNat ≤ copied := h.reported ▸ (consumed_le q _ _).2

theorem ReadCopy.outsideCell {l s e r as t q copied value} (h : @ReadCopy l s e r as t q copied value)
    (page : BackingStore.PageId) (off : Fin BackingStore.pageSize)
    (apart : ∀ w ∈ sourceWrites r copied, LinuxUserProofs.Memory.location r.space w.1 ≠ some (page,off.val)) :
    t.external.backing.read page off = s.external.backing.read page off := by
  rw [h.backing]; exact applyWrites_outsideCell _ _ _ _ _ apart

theorem ReadCopy.outside {l s e r as t q copied value} (h : @ReadCopy l s e r as t q copied value)
    (view : AddressSpace) (x : Nat)
    (apart : ∀ w ∈ sourceWrites r copied, ∀ cell, LinuxUserProofs.Memory.location r.space w.1 = some cell →
      LinuxUserProofs.Memory.location view x ≠ some cell) :
    LinuxUserProofs.Memory.byte view t.external.backing x = LinuxUserProofs.Memory.byte view s.external.backing x := by
  rw [h.backing]; exact applyWrites_outside _ _ _ _ _ apart

theorem ReadCopy.lastByte {l s e r as t q copied value} (h : @ReadCopy l s e r as t q copied value)
    (view : AddressSpace) (x a : Nat) (v : UInt8) {before after}
    (order : sourceWrites r copied = before ++ (a,v)::after) {cell}
    (atA : LinuxUserProofs.Memory.location r.space a = some cell)
    (atX : LinuxUserProofs.Memory.location view x = some cell)
    (last : ∀ w ∈ after, LinuxUserProofs.Memory.location r.space w.1 ≠ some cell) :
    LinuxUserProofs.Memory.byte view t.external.backing x = v := by
  rw [h.backing,order]; exact applyWrites_last _ _ _ _ _ _ _ _ atA atX last

private theorem located_of_access {s : KernelState} {sp : AddressSpace} (bs : List UserBuffer)
    (xs : List UInt8) (left : Nat) (cap : xs.length ≤ left) (access : PipeAccess s sp .write bs left) :
    ∀ w ∈ scatterWrites bs xs, ∃ cell, LinuxUserProofs.Memory.location sp w.1 = some cell := by
  induction bs generalizing xs left with
  | nil => simp [scatterWrites]
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := access
    intro w mem
    rcases List.mem_append.mp mem with inside | later
    · obtain ⟨pair,member,eq⟩ := List.mem_map.mp inside
      subst w
      have offset := List.snd_lt_of_mem_zipIdx member
      simp only [List.length_take] at offset
      have ⟨_,full⟩ := head (by omega)
      have ⟨m,found,_,alloc⟩ := copyPage_of_full (p := b.address + pair.2) full (by omega) (by omega)
      obtain ⟨page,atPage,_⟩ := (Option.any_eq_true _ _).mp alloc
      exact ⟨(page,(b.address+pair.2) % BackingStore.pageSize),by simp [LinuxUserProofs.Memory.location,AddressSpace.resolve,found,atPage]⟩
    · exact ih _ _ (by simp only [List.length_drop]; omega) tail w later

/-- Every listed destination is physically located, even for partially copied buffers. -/
theorem ReadCopy.located {l s e r as t q copied value} (_h : @ReadCopy l s e r as t q copied value)
    (read : r.writing = false) (w) (mem : w ∈ sourceWrites r copied) :
    ∃ cell, LinuxUserProofs.Memory.location r.space w.1 = some cell := by
  have acc := r.access
  simp only [read,Bool.false_eq_true,ite_false] at acc
  exact located_of_access r.buffers _ _ (by simp only [List.length_take]; exact Nat.min_le_right ..) acc w mem

/-- Read the stored byte at its destination address when later stores avoid its
cell. This applies to the individual destinations of a disjoint fgets vector. -/
theorem ReadCopy.byteAt {l s e r as t q copied value} (h : @ReadCopy l s e r as t q copied value)
    (read : r.writing = false) {a v before after}
    (order : sourceWrites r copied = before ++ (a,v)::after)
    (last : ∀ w ∈ after, LinuxUserProofs.Memory.location r.space w.1 ≠ LinuxUserProofs.Memory.location r.space a) :
    LinuxUserProofs.Memory.byte r.space t.external.backing a = v := by
  obtain ⟨cell,loc⟩ := h.located read (a,v) (by simp [order])
  exact h.lastByte _ _ _ _ order loc loc (fun w mem => loc ▸ last w mem)

/-- The queue advances by the reported shares even if the copy continued into the next share. -/
theorem ReadCopy.source_after {l s e r as t q copied value} (h : @ReadCopy l s e r as t q copied value)
    (post : PipeReturned r as t) (read : r.writing = false) :
    pipeBytes t l.ports.source = (pipeBytes s l.ports.source).drop (q.consumedLength (r.buffers.map (·.length)).sum copied) := by
  obtain ⟨c,result,found,val,_,_,_,_,data⟩ := post.completed
  obtain ⟨call,found',val'⟩ := h.call
  rw [found] at found'; cases found'
  rw [val] at val'; cases val'
  simp only [read,Bool.false_eq_true,ite_false] at data
  simpa only [h.reported] using data.2

/-- A returning handler's backing store and selected address space are observable
after the engine resumes the task. Extra answers cannot produce this successor. -/
theorem accepted_read_body {l s e} (p : PendingPipe l s e) (safe : Safe l.initial s l.tid l.ports)
    (quiet : Quiet s.external) (r : PipeRequest l s e)
    {as rest : List Answer} {body : SysM Outcome} {v : BitVec 64} {k : KernelData}
    (dispatch : ∃ f, catalog.lookup (e.context.get .rax &&& 0xffffffff) = some f ∧ f (pipeArgs e) = growingStacks body)
    (ret : ∀ cpu, body.run ⟨s.external,as,[],some [],cpu⟩ = .ok (.returns v,⟨k,rest,[],some [],cpu⟩))
    (kvm : NoKvm k) (restart : Errno.restartCode? v = none) (phys : PipeEffects s.external k)
    (spaces : k.spaces = s.external.spaces) {t events}
    (next : Engine.step P s (.reply as) = .next t events) :
    rest = [] ∧ (∃ c, Ladder.completedSyscall P s as = some c ∧ c.result = some v.toInt) ∧
    t.external.backing = k.backing ∧ t.external.spaces = s.external.spaces ∧ t.external.currentSpace? = some r.space := by
  obtain ⟨cur,⟨task,ht,phase⟩,_⟩ := p
  have current := phys.current.trans cur
  have caller : k.task? l.tid = some task := by simpa [KernelData.task?,phys.tasks] using ht
  have here : k.currentTask?.isSome = true := by simp [KernelData.currentTask?,current,caller]
  have exec cpu := execute_rest dispatch (ret cpu) kvm.allKvmReferenced here
  by_cases used : rest = []
  · obtain ⟨step,_,c,rec,_,_,_,value⟩ := visible_return cur ht phase quiet safe.completions
      (fun cpu => by simpa [used] using exec cpu) restart phys.current phys.tasks
    rw [step] at next
    cases next
    refine ⟨used,⟨c,rec,value⟩,rfl,spaces,?_⟩
    have sel := r.selected
    simpa only [returned,KernelData.currentSpace?,KernelData.currentTask?,KernelData.setTask,KernelData.task?,
      current,cur,Option.bind_some,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert_self,KernelData.space?,spaces]
      using (show s.external.space? task.space = some r.space by simpa [KernelData.currentSpace?,KernelData.currentTask?,cur,ht] using sel)
  · have reject := engine_reply_input s _ _ _ _ .extra cur ht phase (quiet _ _ ht).filters
      (by simpa [used] using exec profileCpu)
    rw [reject] at next
    cases next

end ProvableZdr.Llama2c.Pipe
