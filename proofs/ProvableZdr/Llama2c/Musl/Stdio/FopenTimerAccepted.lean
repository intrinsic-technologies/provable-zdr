import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerSpec

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- After a successful SYS_open, the FILE construction and its failure cleanup
share one bound for all allocator observations and both returns. -/
theorem timerAccepted {K : Knows} {L : Lifting image K} {tid limit n} {α : Type} (obs : KernelState → Decision → List α)
    {a : Context} {v m e} (base : List α) (s : List (Frame KernelData))
    (wrap : CallsBudgetAt image "__fdopen" (Fdopen.timerSpec tid) limit n) (bound : 0≤limit)
    (h : TimerReady a) (r : Saved a.caller v) (eq : ReplyMemory a.caller m)
    (open_ : TimerReply a tid e (fd a.token) m) (df : v[22].get 1=0) (ax : word v 0=fd a.token)
    (tasks : CallsTaskEntry m tid) (desc : DescriptorIs m a.kind.fd (.file a.inode)) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (timerSpec tid) a s tid obs base) (n+42)
      (base++obs e.1 e.2) (block 5 Fn.fopen.b5 v m s) := by
  obtain ⟨norm,_,write,_⟩ := geom h.layout h.errno r eq
  obtain ⟨inner,t,ent,⟨cost,cap,path⟩,child,direction⟩ := toChild r norm ax write s
  have clear : inner.args[22].get 1=0 := direction ▸ df
  obtain ⟨ready,outer⟩ := h.allocate tid e v m inner open_ r eq desc child clear
  have held := (KeptBytes.store m (word v 4-8) normPC).trans (KeptBytes.store (spilled v m) (slot a.caller (6 : Slot)) childPC)
  obtain ⟨b,mem⟩ := held.eq
  have childMemEq : inner.mem={m with backing:=b} := child.mem.trans mem
  have atFn : CallsTaskEntry inner.mem tid := tasks.of_tasks (by rw [childMemEq]) (by rw [childMemEq])
  obtain ⟨g,entered,run⟩ := wrap (a.wrap inner) inner.args inner.mem bound ⟨⟨rfl,rfl⟩,ready,atFn.current⟩ (childFrame::s)
  have same := Option.some.inj (ent.symm.trans entered); subst g
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (timerSpec tid) a s tid obs base) (n+16)
      (base++obs e.1 e.2) t := by
    apply (run K L tid atFn.current atFn.alone α obs (base++obs e.1 e.2)).thenNext (b:=16)
    intro observed state end_
    rcases end_.returnOrStop with ⟨mid,rs,returned,out,rfl⟩|⟨_,_,stop,_⟩
    · have push := KeptBytes.store m (word v 4-8) normPC
      have physical := fdopenTimerFrame outer ready out
      have next := child.resume physical.2.2.2.1 (push.writable write) s
      apply CallsStep.step (returned.step.trans next)
      by_cases zero : word mid.values 0 = 0
      · apply failedTimerTail s child rfl outer ready a.fdEq out h.ret zero
        intro close start nominal o t expired record phase effect table abi null_ clear history popped
        apply CallsEnd.of_returnThread (rs := e::rs++[close]) popped
        · exact ⟨abi, clear, .failed open_ r child out zero ⟨record, ⟨start, expired, phase⟩, effect, table⟩ null_ history⟩
        · simp [callsObserved,List.flatMap_append,List.append_assoc]
      · apply CallsSegment.mono (n := 10) _ (by decide)
        apply openedTimerTail s child rfl outer ready out h.ret zero
        intro o t abi result clear history popped
        apply CallsEnd.of_returnThread (rs := e::rs) popped
        · exact ⟨abi, clear, .opened open_ r child out zero result history⟩
        · simp [callsObserved,List.append_assoc]
    · exact False.elim stop
  exact (CallsInvariant.steps (fun loc => loc "fopen" _ 5 _ lookup rfl) path tail_).mono (by omega)

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
