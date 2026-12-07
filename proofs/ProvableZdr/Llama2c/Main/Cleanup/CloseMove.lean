import ProvableZdr.Llama2c.Main.Cleanup.ClosePhase

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer.Descriptor
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior Llama2c.RunState

/-- The matching physical RET hands its native post and the extended
    physical prefix to the following free_transformer block. -/
def Finish (l : Launch) (c : Call) (from_ : List Decision) (outer : KernelState) (reserve : Nat) : Prop :=
  ∀ {q x t o seen i y}, BlockPrefix l from_ q x → Unmap.NoSite x.machine.RIP → Agrees Img.instrs.lifting x → Running x l.tid t →
    ReturnThread Img.image Outer o t → (Close.spec Img.code).post (c.args,c.mem) o seen →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [] → Agrees Img.instrs.lifting y →
    Running y l.tid (Free.Owner.transformer.block 15 o.values o.store finalReturn.frames) → OnlyTask y.machine l.tid →
    RowSuffix l .freeTransformer outer reserve (q++[.run i]) y

private theorem callFrames {src t args k f site cont stack} (shift : Shifted src t) (known : graph.InFunction Outer (under t Outer))
    (inst : src.step Img.image=.kernel args k (.block f site cont stack)) :
    graph.Member f ∧ Callers graph.Member Outer (stack++Outer) := by
  obtain ⟨_,_,rfl⟩ := shift
  rcases Thread.step_kernel inst with ⟨_,eqn⟩|⟨_,eqn,_⟩ <;> cases eqn <;> exact ⟨known.fn,known.callers⟩

private theorem nextRun {l : Launch} {x t u} (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t)
    (only : OnlyTask x.machine l.tid) (step : t.step Img.image=.next u) (i) :
    ∃ y, (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [] ∧
      Agrees Img.instrs.lifting y ∧ Running y l.tid u ∧ OnlyTask y.machine l.tid ∧
      y.machine.external={x.machine.external with backing:=y.machine.external.backing} := by
  obtain ⟨y,go,r,a⟩ := Img.instrs.run_step step ag run i
  have store := thread_step_store step
  rw [(running_relation ag run).store,(running_relation a r).store] at store
  exact ⟨y,go,a,r,fun j k hit => only j k (by rw [store] at hit; exact hit),store⟩

/-- One productive decision, including syscall issue and the outer RET.
    The rank of the bare native suffix counts from the same physical cursor. -/
theorem userMove {l c from_ now x n src t acc outer reserve}
    (link : c.ret=Free.Action.fd.pc) (finish : Finish l c from_ outer reserve)
    (span : BlockPrefix l from_ now x) (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (under t Outer))
    (only : OnlyTask x.machine l.tid) (shift : Shifted src t) (known : graph.InFunction Outer (under t Outer))
    (native : Suffix l c n acc src) (i) :
    ∃ y, (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [] ∧ Observed l x.machine (.run i) ∧
      armedCount y.machine.external≤armedCount x.machine.external ∧
      ((∃ j, Active l c from_ (now++[.run i]) y j ∧ j≤n) ∨ RowSuffix l .freeTransformer outer reserve (now++[.run i]) y) := by
  have rel := running_relation ag run
  have actualLoc := localAt rel.boundary known.fn
  have loc : ExpiryLocal Img.code src.cursor.body := by obtain ⟨_,_,rfl⟩ := shift; exact actualLoc
  obtain ⟨pc,observe⟩ := cursor known.fn ag run
  have away := (pc.facts span.state).1
  cases native with
  | stop done_ =>
    rcases done_.returnOrStop with ⟨o,seen,r,post,_⟩|⟨_,_,bad,_⟩
    · obtain ⟨k,_,physical,out⟩ := shift.returnedPost loc r post (postKept o seen)
      have ret := returnedUnder physical
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,tag,_⟩ := out.1
      have pop := actionPop (a:=Free.Action.fd) (tag.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) link))
      obtain ⟨y,go,a,r',one,store⟩ := nextRun ag run only (ret.step.trans pop) i
      refine ⟨y,go,observe i,?_,.inr (finish span pc ag run ret out go a r' one)⟩
      unfold armedCount armedTimers; rw [store]; exact Nat.le_refl _
    · exact bad.elim
  | step inst tail =>
    obtain ⟨v,step,shift'⟩ := shift.next loc inst
    have full := Thread.step_append_next step Outer
    obtain ⟨y,go,a,r,one,store⟩ := nextRun ag run only full i
    have count : armedCount y.machine.external≤armedCount x.machine.external := by
      unfold armedCount armedTimers; rw [store]; exact Nat.le_refl _
    have active := span.append away go (afterInstruction span.memory ag run a r (writes.cursor rel.boundary known.fn) full)
      (fun id => by rw [store]; exact span.sockets id) (span.zombies.of_processes (by rw [store])) count
    exact ⟨y,go,observe i,count,.inl ⟨_,⟨active,.user a r one shift' (ClosureCertificate.nextFunction known rel.boundary (beforeOuter step) full) tail⟩,Nat.le_refl _⟩⟩
  | call P keep inst siteOk ready every tail =>
    have both := shift.under Outer
    have next := both.syscall (both.boundary rel.boundary) (step_append_kernel inst Outer) siteOk
    obtain ⟨y,go,a,phase,regs,pending,num,live⟩ := ag.run_call Img.instrs run next siteOk i
    have files := congrArg KernelData.openFiles phase.eq_tasks
    change y.machine.external.openFiles=x.machine.external.openFiles at files
    have sockets := congrArg KernelData.sockets phase.eq_tasks
    change y.machine.external.sockets=x.machine.external.sockets at sockets
    have count : armedCount y.machine.external≤armedCount x.machine.external := by
      unfold armedCount armedTimers; rw [files]; exact Nat.le_refl _
    obtain ⟨task,e,found,ph,_⟩ := pending.entry
    have mem := span.memory.phase run.current phase (show BuildTokenizerSampler.UserOrSyscall y.machine l.tid from ⟨task,found,.inr ⟨e,ph⟩⟩)
    have active := span.append away go mem (fun id => by unfold KernelData.socket?; rw [sockets]; exact span.sockets id)
      (span.zombies.of_processes phase.processes) count
    obtain ⟨member,frames⟩ := callFrames shift known inst
    exact ⟨y,go,observe i,count,.inl ⟨_,⟨active,.pending (issued ag run next siteOk go)
      (.atCall keep siteOk ⟨a,pending,num,live,phase.onlyTask only,rel.store ▸ shift.ready keep ready,phase⟩ every tail member frames)⟩,Nat.le_refl _⟩⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer.Descriptor
