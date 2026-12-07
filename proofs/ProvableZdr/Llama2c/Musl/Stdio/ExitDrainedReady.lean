import ProvableZdr.Llama2c.Musl.Stdio.ExitDrained

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem representedFile {files p s H phase m} (inv : StdioInv s (FileHeap.owns H) files phase m)
    (rep : Represented files p) : ∃ kind, FileRep m p kind := by
  rcases rep with rfl|rfl|rfl|⟨f,inside,rfl⟩
  · exact ⟨_,inv.staticIn⟩
  · exact ⟨_,inv.staticOut⟩
  · exact ⟨_,inv.staticErr⟩
  · exact ⟨_,(inv.heapFiles f inside).2.2.1⟩

/-- Once stdin and the two regular inputs have been consumed, only the
output cursors on stdout and stderr need an additional drain check. -/
theorem drainedOfInv {a s H phase} (inv : StdioInv s (FileHeap.owns H) a.files phase a.caller.mem)
    (room : StackWords.Room 4 a.caller) (away : StackApart a.caller.mem a.files (scratch a.caller))
    (access : ∀ p, Represented a.files p → FileAccess a.caller.mem p)
    (input : ExitFile.consumed a.caller.mem Stdio.stdin)
    (nodesRead : ∀ f∈a.files, ExitFile.consumed a.caller.mem f.ptr)
    (out : ExitFile.drained a.caller.mem Stdio.stdout) (err : ExitFile.drained a.caller.mem Stdio.stderr) : Drained a := by
  refine ⟨room,away,?_⟩
  intro p member; refine ⟨access p member,?_⟩
  rcases member with rfl|rfl|rfl|⟨f,inside,rfl⟩
  · exact ⟨inv.staticIn.noPendingWrite (by decide) (by decide),input⟩
  · exact ⟨out,inv.staticOut.noPendingRead (.inl rfl)⟩
  · exact ⟨err,inv.staticErr.noPendingRead (.inr rfl)⟩
  · obtain ⟨kind,_,file,_⟩ := inv.heapFiles f inside
    refine ⟨file.noPendingWrite ?_ ?_,nodesRead f inside⟩ <;> rcases kind with k|k <;> simp [k]

theorem Drained.empty {a s H phase p inner} (h : Drained a)
    (inv : StdioInv s (FileHeap.owns H) a.files phase a.caller.mem) (noTimers : NoArmedTimer a.caller.mem)
    (pfile : ExitFile.fp inner=p) (rep : Represented a.files p) (mid : Scratch a.caller inner.mem) (ret : inner.Returnable)
    (i : Slot) (member : i∈([1,2,3,4] : List Slot)) (addr : inner.rsp-8=slot a.caller i)
    (apart : Apart inner.mem inner.rsp 8 (inner.rsp-8) 8) : ExitFile.Ready inner .drained := by
  have now := inv.afterStack mid h.away
  obtain ⟨kind,file⟩ := representedFile now rep
  have acc := WriteRequest.fileAccessOfSpace (h.windows p rep).1 mid.space
  have obj := Apart.of_space' mid.space (h.away.streams p rep _ (List.mem_map.mpr ⟨i,member,rfl⟩)).symm
  have sub : i≠0 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; rcases member with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨drain,read⟩ := h.fields rep mid
  obtain ⟨back,eq⟩ := mid.eq
  refine ⟨⟨?_,ret,addr ▸ mid.readable (h.room.read i),apart,pfile ▸ drain,pfile ▸ read⟩,by rw [eq]; exact noTimers⟩
  exact ⟨pfile ▸ acc,pfile ▸ file.nonnull,pfile ▸ file.lock,addr ▸ mid.writable (h.room.write i sub),by rw [addr,pfile]; exact obj⟩

/-- Static and heap FILEs with drained windows discharge every reached
callback in the exit loop from entry memory and physical stack geometry. -/
theorem readyDrained {a s H phase} (h : Drained a)
    (inv : StdioInv s (FileHeap.owns H) a.files phase a.caller.mem) (entry : Entry a.caller)
    (init : Initial a.caller a.files) (ret : a.caller.Returnable) (noTimers : NoArmedTimer a.caller.mem) : Ready a := by
  refine ⟨entry,init,inv.two,?_,?_⟩
  · intro done m rs past i p rest order v inner reg arg child
    have prev := visitsDrained h past (fun j member => representedAgenda (order ▸ List.mem_append_left _ member))
    have rep : Represented a.files p := representedAgenda (j:=(i,p)) (order ▸ List.mem_append_right _ (List.mem_cons_self ..))
    have mid := child.scratch h prev.1
    have last : inner.ret=i.pc := by
      unfold Call.ret; rw [child.sp,child.store]
      exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (prev.1.writable (h.room.write 2 (by decide)))
    have ok : inner.Returnable := ⟨child.sp ▸ mid.readable (h.room.read 2),by rw [last]; cases i <;> decide⟩
    have addr := childSave child.sp
    have apart : Apart inner.mem inner.rsp 8 (inner.rsp-8) 8 := by
      rw [addr,child.sp]; exact Apart.of_space' mid.space (h.room.apart 2 3 (by decide))
    refine ⟨.drained,h.empty inv noTimers child.arg rep mid ok 3 (by decide) addr apart,?_⟩
    intro ptr member
    refine ⟨?_,trivial⟩; rw [addr]; apply Apart.of_space' mid.space
    rcases List.mem_append.mp member with stack|outside
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at stack
      rcases stack with rfl|rfl
      · simpa [slot] using h.room.apart 0 3 (by decide)
      · exact h.room.apart 1 3 (by decide)
    · exact init.apart _ outside 3
  · intro m rs past inner tail_ mem
    have old := visitsDrained h past (fun j member => representedAgenda member)
    have mid : Scratch a.caller inner.mem := mem ▸ old.1
    have ok : inner.Returnable := ⟨tail_.sp ▸ mid.readable ret.1,tail_.ret ▸ ret.2⟩
    have addr : inner.rsp-8=slot a.caller (1 : Slot) := by rw [tail_.sp]; rfl
    have apart : Apart inner.mem inner.rsp 8 (inner.rsp-8) 8 := by
      rw [addr,tail_.sp]; simpa [slot] using Apart.of_space' mid.space (h.room.apart 0 1 (by decide))
    exact ⟨.drained,h.empty inv noTimers tail_.arg (.inr (.inr (.inl rfl))) mid ok 1 (by decide) addr apart⟩

end ProvableZdr.Llama2c.Musl.Stdio.Exit
