import ProvableZdr.Llama2c.Musl.Stdio.FopenRelease

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- After a successful SYS_open, the FILE construction and its failure cleanup
share one bound for all allocator observations and both returns. -/
theorem accepted {K : Knows} {L : Lifting image K} {tid limit n} {α : Type} (obs : KernelState → Decision → List α)
    {a : Context} {v m e} (base : List α) (s : List (Frame KernelData))
    (wrap : CallsBudgetAt image "__fdopen" (Fdopen.spec tid) limit n) (bound : 0≤limit)
    (h : Ready a) (r : Saved a.caller v) (eq : ReplyMemory a.caller m)
    (open_ : Reply a tid e (fd a.token) m) (df : v[22].get 1=0) (ax : word v 0=fd a.token)
    (nt : NoArmedTimer m) (tasks : CallsTaskEntry m tid) (desc : DescriptorIs m a.kind.fd (.file a.inode)) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (spec tid) a s tid obs base) (n+42)
      (base++obs e.1 e.2) (block 5 Fn.fopen.b5 v m s) := by
  obtain ⟨norm,_,write,_⟩ := geom h.layout h.errno r eq
  obtain ⟨inner,t,ent,⟨cost,cap,path⟩,child,direction⟩ := toChild r norm ax write s
  have clear : inner.args[22].get 1=0 := direction ▸ df
  obtain ⟨ready,outer⟩ := h.allocate tid e v m inner open_ r eq nt desc child clear
  have held := (KeptBytes.store m (word v 4-8) normPC).trans (KeptBytes.store (spilled v m) (slot a.caller (6 : Slot)) childPC)
  obtain ⟨b,mem⟩ := held.eq
  have childMemEq : inner.mem={m with backing:=b} := child.mem.trans mem
  have atFn : CallsTaskEntry inner.mem tid := tasks.of_tasks (by rw [childMemEq]) (by rw [childMemEq])
  obtain ⟨g,entered,run⟩ := wrap (a.wrap inner) inner.args inner.mem bound ⟨⟨rfl,rfl⟩,ready,atFn.current⟩ (childFrame::s)
  have same := Option.some.inj (ent.symm.trans entered); subst g
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (spec tid) a s tid obs base) (n+16)
      (base++obs e.1 e.2) t := by
    apply (run K L tid atFn.current atFn.alone α obs (base++obs e.1 e.2)).thenNext (b:=16)
    intro observed state end_
    rcases end_.returnOrStop with ⟨mid,rs,returned,out,rfl⟩|⟨_,_,stop,_⟩
    · have push := KeptBytes.store m (word v 4-8) normPC
      have next := child.resume out.1 (push.writable write) s
      apply CallsStep.step (returned.step.trans next)
      have res := fileResult (L:=L) obs base s open_ r child out ready outer h.ret
      simpa only [callsObserved,List.flatMap_cons,List.append_assoc] using res
    · exact False.elim stop
  exact (CallsInvariant.steps (fun loc => loc "fopen" _ 5 _ lookup rfl) path tail_).mono (by omega)

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
