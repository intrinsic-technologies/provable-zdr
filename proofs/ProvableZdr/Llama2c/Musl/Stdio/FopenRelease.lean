import ProvableZdr.Llama2c.Musl.Stdio.FopenSpec

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- A failed FILE allocation resumes fopen with its fd live. The second raw
syscall closes it, and every accepted reply returns null with the fd erased. -/
theorem failedFile {K : Knows} {L : Lifting image K} {tid} {α : Type} (obs : KernelState → Decision → List α)
    {a : Context} {v m inner mid e rs} (base : List α) (s : List (Frame KernelData))
    (open_ : Reply a tid e (fd a.token) m) (saved : Saved a.caller v)
    (child : Child a.caller inner (spilled v m) a.token) (out : Fdopen.Outcome (a.wrap inner) mid tid rs)
    (zero : word mid.values 0=0) (ret : a.caller.Returnable) (f : Footer a.caller mid.store)
    (nt : NoArmedTimer mid.store) (kernel : Musl.CallsReady mid.store) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (spec tid) a s tid obs base) 15
      (base++callsObserved obs (e::rs)) (block 11 Fn.fopen.b11 mid.values mid.store s) := by
  obtain ⟨r,bp⟩ := child.regs out.1
  obtain ⟨w,⟨n,cost,path⟩,request,requestDF⟩ := closeRequest r bp zero s
  have site : CallsSegment L tid obs (CallsEnd (K:=K) image (spec tid) a s tid obs base) (8+2)
      (base++callsObserved obs (e::rs)) (block 17 Fn.fopen.b17 w mid.store s) := by
    apply CallsInvariant.inlineSyscall closeSite (·=w)
    · intro k expired; obtain rfl := CallReturn.expiry_eq nt expired; exact ⟨_,rfl,closeStep ..⟩
    · intro raw eq y regs k call
      subst raw
      obtain rfl := CallReturn.expiry_eq nt call.ready
      have captured := request.captured call.number call.live
      have cur := call.phase.current.symm.trans call.pending.current
      have pre := Musl.CallsReady.phase call.phase kernel
      have desc : DescriptorIs mid.store (fd a.token).toNat (.file a.inode) := a.fdEq ▸ out.2.2.1
      have live := phaseDescriptor call.phase cur desc
      have mem := call.phase.memory cur
      obtain ⟨every_,reply⟩ := cleanupEvery captured call.agrees call.pending call.alone live pre.kvm pre.quiet
        (pre.noHandler _ _) (call.phase.noArmedTimer nt) (f.ofMemory mem.1 mem.2) ret
      refine ⟨every_,?_⟩
      intro answers z u step running
      rcases reply answers with reject|⟨k,scope,state,outcome,resume,table,unarmed,returnedDF,o,finish_,abi,null_,store⟩
      · rw [reject] at step; contradiction
      · cases resume.step.symm.trans step
        have thread := running.thread_eq resume.running; subst u
        have closed : Closed a tid (y.machine,.reply answers) mid.store o.store := by
          rw [store]; exact ⟨closeCompleted captured call.pending pre.quiet pre.kvm outcome resume,call.phase,call.pending.current,
            ⟨callArguments regs,k,captured.arg,outcome,resume.store⟩,table⟩
        have entry : Thread.enter image "fopen" 18 scope z.machine.external [] =
            some (block 18 Fn.fopen.b18 scope z.machine.external []) := by rw [Thread.enter_of_func lookup]; rfl
        have flag : o.values[22].get 1=0 := by
          rw [Direction.within (by decide) entry finish_,returnedDF,call.live 22 (by decide) (by decide),requestDF]
          exact out.df
        apply CallReturn.segment finish_ rfl s unarmed (fun loc => loc "fopen" _ 18 _ lookup rfl)
        intro x ending
        apply CallsEnd.of_returnThread (rs:=e::rs++[(y.machine,.reply answers)]) ending
        · exact ⟨abi,.failed open_ saved child out zero closed null_ flag⟩
        · simp [callsObserved,List.flatMap_append,List.append_assoc]
  exact (CallsInvariant.steps (fun loc => loc "fopen" _ 11 _ lookup rfl) path site).mono (by omega)

theorem fileResult {K : Knows} {L : Lifting image K} {tid} {α : Type} (obs : KernelState → Decision → List α)
    {a : Context} {v m inner mid e rs} (base : List α) (s : List (Frame KernelData))
    (open_ : Reply a tid e (fd a.token) m) (saved : Saved a.caller v)
    (child : Child a.caller inner (spilled v m) a.token) (out : Fdopen.Outcome (a.wrap inner) mid tid rs)
    (ready : Fdopen.Ready (a.wrap inner)) (geometry : OuterWords a.caller (a.wrap inner)) (ret : a.caller.Returnable) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (spec tid) a s tid obs base) 15
      (base++callsObserved obs (e::rs)) (block 11 Fn.fopen.b11 mid.values mid.store s) := by
  obtain ⟨f,nt,kernel⟩ := geometry.after ready out
  by_cases zero : word mid.values 0=0
  · exact failedFile obs base s open_ saved child out zero ret f nt kernel
  · obtain ⟨o,done_,abi,result,store⟩ := fileReturn (child.regs out.1).1 f ret zero
    refine CallsSegment.mono (n:=10) ?_ (by decide)
    apply CallReturn.segment done_ rfl s nt (fun loc => loc "fopen" _ 11 _ lookup rfl)
    intro x ending
    have entry : Thread.enter image "fopen" 11 mid.values mid.store [] =
        some (block 11 Fn.fopen.b11 mid.values mid.store []) := by rw [Thread.enter_of_func lookup]; rfl
    have flag : o.values[22].get 1=0 := by rw [Direction.within (by decide) entry done_]; exact out.df
    exact CallsEnd.of_returnThread ending ⟨abi,Result.opened open_ saved child out zero result store flag⟩ rfl

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
