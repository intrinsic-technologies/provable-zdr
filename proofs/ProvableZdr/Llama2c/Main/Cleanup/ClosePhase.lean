import ProvableZdr.Llama2c.Main.Cleanup.ClosePending

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer.Descriptor
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Musl
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior

/-- User ranks reserve one physical instruction for the outer RET. A
    pending syscall also reserves the decision which accepts its reply. -/
inductive Phase (l : Launch) (c : Call) (x : State Img.image) : Nat → Prop where
  | user {n src t acc} (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (under t Outer))
      (only : OnlyTask x.machine l.tid) (shift : Shifted src t) (member : graph.InFunction Outer (under t Outer))
      (native : Suffix l c n acc src) : Phase l c x (n+1)
  | pending {n} (pc : x.machine.RIP=Machine.syscallEntry) (game : Pending l c n x) : Phase l c x (n+2)

abbrev Active (l : Launch) (c : Call) (from_ now : List Decision) (x : State Img.image) (rank : Nat) :=
  BlockPrefix l from_ now x ∧ Phase l c x rank

theorem Phase.agree {l c x n} (h : Phase l c x n) : Agrees Img.instrs.lifting x := by
  cases h with
  | user ag _ _ _ _ _ => exact ag
  | pending _ p => cases p with | atCall _ _ call _ _ _ _ => exact call.agrees

theorem Phase.away {l c x n} (h : Phase l c x n) : Unmap.NoSite x.machine.RIP := by
  cases h with
  | user ag run _ _ member _ => exact (cursor member.fn ag run).1
  | pending pc _ => rw [pc]; decide +kernel

theorem Phase.quiet {l c x n e} (input : Close.ModelCall l c) (h : Phase l c x n) : ¬PendingPipe l x.machine e := by
  cases h with
  | user _ run _ _ _ _ =>
    rintro ⟨_,⟨t,found,phase⟩,_⟩
    obtain ⟨u,actual,user⟩ := run.user
    cases Option.some.inj (found.symm.trans actual)
    simp [user] at phase
  | pending _ p => obtain ⟨_,info,_⟩ := p.info input; exact Close.noPipe info

theorem Phase.expire {l c x n f timer st dl tm} (h : Phase l c x n)
    (found : x.machine.external.openFiles.openFiles.get? f=some timer) (kind : timer.target=.timerfd st)
    (armed : st.timer=.armed dl) : Phase l c (expiredState x f st dl tm) n := by
  cases h with
  | @user n src t acc ag run only shift member native =>
    have mem : t.cursor.store=x.machine.external := (running_relation ag run).store
    refine .user (ag.expired f st dl tm) ?_ (onlyTask_expiredKernel only f st dl tm)
      (shift.afterTimer tm (mem ▸ found) kind armed) ⟨member.fn,member.callers⟩ native
    change Running _ _ ((under t Outer).withStore (expiredKernel t.cursor.store f st dl tm))
    rw [mem]; exact run.expired ..
  | pending pc game => exact .pending pc (game.expired found kind armed)

theorem postKept {c : Call} (o : ProvableZdr.Llama2c.Free.Out) (rs) :
    ExpiryKeeps (fun k => (Close.spec Img.code).post (c.args,c.mem) {o with store:=k} rs) := by
  rintro k f opened st dl tm found kind arm ⟨⟨tid,s,d,val,dst,cur,log,pre,call,out,res,rsp,regs,tag,after_⟩,history,bytes⟩
  exact ⟨⟨tid,s,d,val,dst,cur,log,pre,call,out,res,rsp,regs,tag,
    CallsKeptApart.expiredKernel after_ f opened st dl tm found kind arm⟩,history.expired tm found kind arm,bytes.expired tm⟩

theorem returnedUnder {t o} (r : ReturnThread Img.image [] o t) : ReturnThread Img.image Outer o (under t Outer) := by
  obtain ⟨F,found,last,st,done_⟩ := r
  exact ⟨F,found,last,by simp [under,st],done_⟩

theorem beforeOuter {t u} (next : t.step Img.image=.next u) : ∀ o, ¬ReturnThread Img.image Outer o (under t Outer) := by
  rintro o ⟨F,found,last,frames,done_⟩
  have n := congrArg List.length frames
  simp only [under,Thread.withStack_stack,List.length_append] at n
  have bare : ReturnThread Img.image [] o t := ⟨F,found,last,List.length_eq_zero_iff.mp (by omega),done_⟩
  rw [bare.step] at next; contradiction

/-- RIP at the issued SYSCALL, before the raw close reply. -/
theorem issued {l : Launch} {x y t args k f F site cont stack input}
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t)
    (inst : t.step Img.image=.kernel args k (.block f site cont stack)) (siteOk : SysCall Img.image f F site cont)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run input)=.next y []) : y.machine.RIP=Machine.syscallEntry := by
  obtain ⟨task,found,user⟩ := run.user
  obtain ⟨_,eqn⟩ | ⟨_,eqn,_⟩ := Thread.step_kernel inst <;> cases eqn
  obtain ⟨body,block,calls⟩ := siteOk.block.callsSys
  have hat := (running_relation ag run).boundary
  have codeAt := hat.kernel_sys_code inst (hat.callsSys_body siteOk.func block calls)
  have store := (running_relation ag run).store
  have actual := (ag.run_syscall run.current run.position found user
    (by simpa only [Thread.withStore_eq_self store] using inst) codeAt input).1
  change LinuxUserProofs.VM.step Img.image Img.instrs.knows x (.run input)=.next y [] at go
  rw [go] at actual; cases actual
  exact (ag.machine ⟨_,_,run.position⟩).2.2.lstar

end ProvableZdr.Llama2c.Main.Cleanup.Transformer.Descriptor
