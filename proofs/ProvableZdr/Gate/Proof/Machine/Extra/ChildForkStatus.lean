import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkEmpty
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkReady
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackTrap
import ProvableZdr.Gate.Proof.Machine.Extra.ChildStore
import ProvableZdr.Gate.Proof.Machine.Extra.ChildNetwork

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup X86 X86.Helpers

/-- At a cut in a live incarnation, its own birth supplies the four original
bytes of the status descriptor. A task ID can be recycled after wait4. -/
def ForkStatusWord (h : List Edge) (s : KernelState) (tid : Tid) : Prop :=
  ∀ ⦃pre f tail p⦄, h = pre ++ f :: tail → Birth pre f tid p →
    (∀ n ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take n) = some tid) →
    taskBytes s tid 0x451094 (leBytes 4 p.statusFd)

private theorem Birth.statusWord {pre f tid p} (born : Birth pre f tid p) :
    taskBytes f.after tid 0x451094 (leBytes 4 p.statusFd) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,word,_⟩ := born
  exact word

theorem ForkStatusWord.at_fork {h e tid} (free : outstandingChild h = none) :
    ForkStatusWord (h ++ [e]) e.after tid := by
  intro pre f tail p cut born live
  rcases List.eq_nil_or_concat tail with rfl | ⟨xs,x,rfl⟩
  · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp cut
    exact born.statusWord
  · have split : h ++ [e] = ((pre ++ [f]) ++ xs) ++ [x] := by
      simpa only [List.concat_eq_append,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using cut
    have tracked := live xs.length (by simp)
    rw [List.concat_eq_append,List.take_append_of_le_length (Nat.le_refl _),List.take_length,
      ← (List.append_singleton_inj.mp split).1,free] at tracked
    contradiction

/-- Transfer the saved word through an edge that preserves the child's checked
reads. A new incarnation uses the bytes recorded by its own fork. -/
theorem ForkStatusWord.step {h e tid} (old : ForkStatusWord h e.before tid)
    (reads : ∀ i : Fin 4, taskByte e.after tid (0x451094 + i.val) = taskByte e.before tid (0x451094 + i.val)) :
    ForkStatusWord (h ++ [e]) e.after tid := by
  intro pre f tail p cut born live
  rcases List.eq_nil_or_concat tail with rfl | ⟨xs,x,rfl⟩
  · obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp cut
    exact born.statusWord
  · have split : h ++ [e] = (pre ++ f :: xs) ++ [x] := by
      simpa only [List.concat_eq_append,List.append_assoc,List.cons_append] using cut
    obtain ⟨before,rfl⟩ := List.append_singleton_inj.mp split
    have word := old before born (fun n le => by
      have carried := live n (by simp; omega)
      rwa [List.concat_eq_append,List.take_append_of_le_length le] at carried)
    intro i lt
    exact (reads ⟨i,by simpa only [leBytes,List.length_map,List.length_range] using lt⟩).trans (word i lt)

theorem ForkStatusWord.network {h s u id event es tid} (old : ForkStatusWord h s tid)
    (run : Engine.step P s (.network id event) = .next u es) :
    ForkStatusWord (h ++ [⟨s,.network id event,u,es⟩]) u tid :=
  old.step (fun _ => (PeerView.network run tid).byte _)

theorem ForkStatusWord.schedule {h s u pick es tid} (old : ForkStatusWord h s tid)
    (mi : MachineInv s) (run : Engine.step P s (.schedule pick) = .next u es) :
    ForkStatusWord (h ++ [⟨s,.schedule pick,u,es⟩]) u tid := by
  apply old.step
  intro i
  have frame := KernelFrame.schedule mi run
  cases after_ : u.external.task? tid with
  | none =>
    have before : s.external.task? tid = none := by
      cases before : s.external.task? tid with
      | none => rfl
      | some task =>
        have same := frame.rows.tasks tid
        simp [after_,before] at same
    simp [taskByte,after_,before]
  | some task =>
    obtain ⟨prior,found,fields⟩ := frame.tasks.tasks tid task after_
    simp only [taskByte,after_,found,Option.bind_eq_bind,Option.bind_some,fields.1,KernelData.space?,frame.stored.spaces,frame.stored.backing]

/-- The status descriptor uses offsets 0x94 through 0x97 on its page.
The dispatcher flag and its eight-byte return slot have different offsets. -/
def StatusReads (tid : Tid) (s u : KernelState) : Prop :=
  ∀ i : Fin 4, taskByte u tid (0x451094 + i.val) = taskByte s tid (0x451094 + i.val)

theorem StatusReads.same {s u : KernelState} {tid} (same : u.external = s.external) : StatusReads tid s u :=
  fun _ => by simp only [taskByte,same]

theorem StatusReads.flag {s u : KernelState} {tid} (store : u.external = Machine.Platform.writeByte s.external 0x44e000 1) :
    StatusReads tid s u := by
  have apart : ∀ i : Fin 4, 0x44e000 % BackingStore.pageSize ≠ (0x451094 + i.val) % BackingStore.pageSize := by decide +kernel
  exact fun i => taskByte_store_apart store (apart i)

theorem StatusReads.call {s u : KernelState} {tid} (value : BitVec 64)
    (store : u.external = memStore s.external 0x4479c8 value) : StatusReads tid s u := by
  intro i
  let slot := 0x451094 + i.val
  let put (k : KernelData) (n : Nat) := X86.Machine.PhysicalMemory.write k
    ((0x4479c8 : BitVec 64) + BitVec.ofNat 64 n) (UInt8.ofNat (value.toNat >>> (8*n)))
  have apart : ∀ n : Fin 8, ∀ j : Fin 4,
      ((0x4479c8 : BitVec 64) + BitVec.ofNat 64 n.val).toNat % BackingStore.pageSize ≠
        (0x451094 + j.val) % BackingStore.pageSize := by decide +kernel
  have fold (ns : List Nat) (base : KernelState) (bound : ∀ n ∈ ns, n < 8) :
      taskByte {base with external := ns.foldl put base.external} tid slot = taskByte base tid slot := by
    induction ns generalizing base with
    | nil => rfl
    | cons n rest ih =>
      let next := {base with external := put base.external n}
      have one : taskByte next tid slot = taskByte base tid slot := taskByte_store_apart rfl
        (apart ⟨n,bound _ List.mem_cons_self⟩ i)
      exact (ih next (fun k hk => bound k (List.mem_cons_of_mem _ hk))).trans one
  simpa only [taskByte,store,memStore,put,slot] using fold (List.range 8) s (fun _ member => List.mem_range.mp member)

theorem dupCall_status {s u : KernelState} {tid i es} (site : DupCall)
    (mem : ForkMemory s tid) (ref : KernelData.UserExecution s.external tid)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = site.pc)
    (stack : stackPtr s = 0x4479d0) (edge : Engine.step P s (.run i) = .next u es) :
    u.regValue .rbx = s.regValue .rbx ∧ StatusReads tid s u := by
  have slot : pushAddr s = 0x4479c8 := by rw [pushAddr,stack]; decide
  have write : Accessible .Memory_Write s.external (pushAddr s) 8 := by
    rw [slot]
    apply mem.access ref _ (.inr rfl)
    have inside : ∀ n : Fin 8, Pid1BssAddress (0x4479c8 + n.val) := by decide +kernel
    exact fun n lt => inside ⟨n,lt⟩
  obtain ⟨v,run,_,_,store,_,_,keep⟩ := child_call_rel32 ref (user_execution_lookup ref)
    (mem ref.task (TaskAt.lookup ref.toTaskAt)).1 i ready pc
    ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildCall ProvableZdr.Gate.Proof.Extra.ChildTrack.text) site)
    (by cases site <;> decide +kernel) (by cases site <;> decide +kernel) (by rw [slot]; decide) write
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (edge.symm.trans run)
  exact ⟨keep 3 (by decide),StatusReads.call _ (slot ▸ store)⟩

/-- Repeated selections and network events preserve the word between the
positive fork and the first switch into the child. -/
theorem ForkParked.statusWord {h s w tid} (span : ForkParked tid h s)
    (inv : Invariant installed h s w) (prior : ForkSources h) : ForkStatusWord h s tid := by
  induction span generalizing w with
  | @reply pre b m answers events args seen =>
    let e : Edge := ⟨b,.reply answers,m,events⟩
    obtain ⟨v,old⟩ := inv.prefix pre.length e (by simp [e])
    have before : Invariant installed pre b v := by simpa [e] using old
    obtain ⟨mi,_,_,_,transfers⟩ := prior (pre := pre) (e := e) (tail := []) rfl
    obtain ⟨call,_,number,_,_⟩ := Contracts.Attempt.call_reply (e := e) rfl seen
    apply ForkStatusWord.at_fork
    apply empty_at_pending_fork before mi transfers _ call (BitVec.toNat_inj.mp number.symm)
    intro x member
    obtain ⟨front,tail,cut⟩ := List.append_of_mem member
    exact (prior (pre := front) (e := x) (tail := tail ++ [e]) (by simp [cut,e])).1
  | @current h s u picked es span current ih =>
    let e : Edge := ⟨s,.schedule picked,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have before : Invariant installed h s v := by simpa [e] using old
    have word : ForkStatusWord h s tid := ih before (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
    exact word.schedule (prior (pre := h) (e := e) (tail := []) rfl).1 (last_segment inv.reached).1
  | @network h s u id ev es span ih =>
    let e : Edge := ⟨s,.network id ev,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have before : Invariant installed h s v := by simpa [e] using old
    have word : ForkStatusWord h s tid := ih before (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
    exact word.network (last_segment inv.reached).1

theorem FirstForkSwitch.statusWord {h s w tid} (first : FirstForkSwitch h s tid)
    (inv : Invariant installed h s w) (prior : ForkSources h) : ForkStatusWord h s tid := by
  obtain ⟨pre,m,es,rfl,parked⟩ := first
  let e : Edge := ⟨m,.schedule tid,s,es⟩
  obtain ⟨v,old⟩ := inv.prefix pre.length e (by simp [e])
  have before : Invariant installed pre m v := by simpa [e] using old
  have word : ForkStatusWord pre m tid := parked.statusWord before (fun {front f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
  exact word.schedule (prior (pre := pre) (e := e) (tail := []) rfl).1 (last_segment inv.reached).1

end ProvableZdr.Gate.Proof.Extra.ChildTrack
