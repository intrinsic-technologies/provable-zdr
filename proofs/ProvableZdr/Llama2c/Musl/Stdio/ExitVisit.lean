import ProvableZdr.Llama2c.Musl.Stdio.ExitSpec

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- A direct call to close_file at any of the three call sites. The next
block sees the same loop cursor and the accumulated syscall records. -/
theorem visit {K : Knows} {L : Lifting image K} {tid B} {α : Type} (obs : KernelState → Decision → List α)
    (base : List α) (s : List (Frame KernelData)) (a : Context) (h : Ready a) {i p v m rs done rest}
    (past : Visits a.caller done m rs) (order : agenda a.files=done++(i,p)::rest)
    (view : View a.caller a.files m) (r : Live a.caller v) (arg : Site.argument v m p i) (tasks : CallsTaskEntry m tid)
    (then_ : ∀ (mid : Out) more, Visits a.caller (done++[(i,p)]) mid.store (rs++more) →
      View a.caller a.files mid.store → Live a.caller mid.values → word mid.values 3=word v 3 → CallsTaskEntry mid.store tid →
      CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs base) B (base++callsObserved obs (rs++more))
        (block (i.index+1) i.after_ mid.values mid.store s)) :
    CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs base) (119+B) (base++callsObserved obs rs)
      (block i.index i.body v m s) := by
  have wr := view.writable (h.entry.room.write 2 (by decide))
  obtain ⟨inner,t,child,ent,⟨j,cap,path⟩⟩ := dispatch i r arg wr s
  obtain ⟨mode,ready,protect⟩ := h.callback done m rs past i p rest order v inner r arg child
  obtain ⟨u,entered,game⟩ := ExitFile.budget 0 (inner,mode) _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,ready⟩ (frame (i.index+1) i.pc::s)
  obtain rfl := Option.some.inj (ent.symm.trans entered)
  obtain ⟨_,mem⟩ := (KeptBytes.store m (childSlot a.caller) i.pc).eq
  have input := child.store.trans mem
  have next : CallsTaskEntry inner.mem tid := tasks.of_tasks (by rw [input]) (by rw [input])
  have atEntry := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr ent)
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs base) (116+(B+1)) (base++callsObserved obs rs) t := by
    apply Calls.resumeOrStop (b:=B) (game K L tid next.current next.alone α obs (base++callsObserved obs rs)) (atEntry ▸ next)
    · intro o more post running
      obtain ⟨reg,bx,jump⟩ := child.resume r wr post.1 s
      refine ⟨_,jump,?_⟩
      have follow := then_ o more (.call past r arg child ready post.1 post.2.2) (view.after h.entry h.initial child protect post.2.2) reg bx running
      simpa only [callsObserved,List.flatMap_append,List.append_assoc] using follow
    · intro u rs stop no; exact no.elim
    · intro u rs fault no; exact no.elim
  apply (CallsInvariant.steps (fun loc => ?_) path tail_).mono (by omega)
  exact loc "__stdio_exit" _ i.index _ lookup (by cases i <;> rfl)

end ProvableZdr.Llama2c.Musl.Stdio.Exit
