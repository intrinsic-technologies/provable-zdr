import ProvableZdr.Llama2c.Musl.Stdio.ExitVisit

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- Restore the caller's RBX and tail-call close_file on the linked stderr. -/
theorem last {K : Knows} {L : Lifting image K} {tid} {α : Type} (obs : KernelState → Decision → List α)
    (base : List α) (s : List (Frame KernelData)) (a : Context) (h : Ready a) {v m rs}
    (past : Visits a.caller (agenda a.files) m rs) (view : View a.caller a.files m)
    (r : Live a.caller v) (tasks : CallsTaskEntry m tid) :
    CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs base) 119 (base++callsObserved obs rs)
      (block 7 Fn.__stdio_exit.b7 v m s) := by
  obtain ⟨inner,t,child,mem,ent,⟨j,cap,path⟩⟩ := tail h.entry h.initial view r s
  obtain ⟨mode,ready⟩ := h.stderr m rs past inner child mem
  obtain ⟨u,entered,game⟩ := ExitFile.budget 0 (inner,mode) _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,ready⟩ s
  obtain rfl := Option.some.inj (ent.symm.trans entered)
  have nested : CallsTaskEntry inner.mem tid := mem ▸ tasks
  have run := Calls.mapEnd (game K L tid nested.current nested.alone α obs (base++callsObserved obs rs))
    (Q:=fun log u => CallsEnd image spec a s tid obs base log u K) (by
      rintro log u ((⟨F,o,more,hf,inside,stk,step,post,eq⟩ | ⟨_,_,no,_⟩) | ⟨_,_,no,_⟩)
      · apply CallsEnd.of_returnThread (rs:=rs++more) ⟨F,hf,inside,stk,step⟩
        · exact ⟨child.returns post.1,m,rs,inner,mode,more,past,child,mem,ready,post.2.2,rfl⟩
        · simpa only [callsObserved,List.flatMap_append,List.append_assoc] using eq
      · exact no.elim
      · exact no.elim)
  exact (CallsInvariant.steps (fun loc => loc "__stdio_exit" _ 7 _ lookup rfl) path run).mono (by omega)

/-- After the list terminates, visit stdin and stdout in order, then stderr. -/
theorem statics {K : Knows} {L : Lifting image K} {tid} {α : Type} (obs : KernelState → Decision → List α)
    (base : List α) (s : List (Frame KernelData)) (a : Context) (h : Ready a) {v m rs}
    (past : Visits a.caller (nodes a.files) m rs) (view : View a.caller a.files m) (r : Live a.caller v) (tasks : CallsTaskEntry m tid) :
    CallsSegment L tid obs (CallsEnd (K:=K) image spec a s tid obs base) 357 (base++callsObserved obs rs)
      (block 5 Fn.__stdio_exit.b5 v m s) := by
  apply visit (i:=.input) (B:=238) (p:=Stdio.stdin) obs base s a h past (rest:=[(.output,Stdio.stdout)]) rfl view r
    (view.ref h.initial (0x417108,Stdio.stdin) (by decide)) tasks
  intro mid more visited view' reg _ cur
  apply visit (i:=.output) (B:=119) (p:=Stdio.stdout) obs base s a h visited (rest:=[])
    (by simp [agenda,List.append_assoc]) view' reg (view'.ref h.initial (0x417208,Stdio.stdout) (by decide)) cur
  intro final_ bytes seen finalMem regs _ task
  exact last obs base s a h (by simpa [agenda,List.append_assoc] using seen) finalMem regs task

end ProvableZdr.Llama2c.Musl.Stdio.Exit
