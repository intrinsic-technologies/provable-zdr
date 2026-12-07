import ProvableZdr.Llama2c.Main.Exit.AfterWrite
import ProvableZdr.Llama2c.Main.Exit.StreamCall
import ProvableZdr.Llama2c.Main.Exit.WriteResume

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Musl.Stdio Musl.Stdio.WriteRequest

theorem flushKernel {l : Launch} {used s t e as r n} (pipe : PendingPipe l s e)
    (ready : TravelReady l s) (kernel : StreamKernel l used s)
    (post : @PipeReturned l s e r as t) (raw : FlushReturned l s t e as n) :
    TravelReady l t ∧ StreamKernel l (pipeBytes t l.ports.sink).length t ∧
    armedCount t.external=armedCount s.external := by
  obtain ⟨safe,exit,only,owner,absent,count⟩ := afterFlush pipe ready.safe ready.exit ready.only ready.owner ready.absent post raw
  obtain ⟨v,k,task,found,_,store,rfl,_⟩ := raw
  obtain ⟨cur,⟨old,sel,phase⟩,_⟩ := pipe
  have eqTask := Option.some.inj (sel.symm.trans found)
  subst old
  have tasks : k.tasks=s.external.tasks := by rcases store with rfl | ⟨q,rfl⟩ <;> rfl
  have selected : k.task? l.tid=some task := by simpa only [KernelData.task?,tasks] using found
  have current : k.current=some l.tid := by rcases store with rfl | ⟨q,rfl⟩ <;> exact cur
  have ch : PhaseChanged k (k.setTask l.tid {task with phase:=.user}) l.tid :=
    ⟨task,.user,selected,by simp [Task.heldWait,phase],rfl,rfl⟩
  have mem := ch.memory current
  have space : (k.setTask l.tid {task with phase:=.user}).currentSpace? = s.external.currentSpace? := by
    apply mem.1.trans; rcases store with rfl | ⟨q,rfl⟩ <;> rfl
  have ks := congrArg (·.getD {}) space
  have base : k.backing=s.external.backing := by rcases store with rfl | ⟨q,rfl⟩ <;> rfl
  have files : k.fileSystem=s.external.fileSystem := by rcases store with rfl | ⟨q,rfl⟩ <;> rfl
  refine ⟨⟨safe,exit,only,owner,absent,?_⟩,⟨post.frame,⟨ch.quiet (kernel.quiet.1.of_tasks tasks),ch.noKvm ?_⟩,?_,rfl,?_,?_⟩,count⟩
  · intro x m p hit write bk
    change (Memory.space (k.setTask l.tid {task with phase:=.user})).mappingAt? x = some m at hit
    rw [show Memory.space (k.setTask l.tid {task with phase:=.user}) = Memory.space s.external from ks] at hit
    change p ∉ k.fileSystem.pages; rw [files]; exact ready.files x m p hit write bk
  · rcases store with rfl | ⟨q,rfl⟩
    · exact kernel.quiet.2
    · exact Pipe.noKvm_epolls (k:={s.external with pipes:=s.external.pipes.insert l.ports.sink q})
        ⟨kernel.quiet.2.files,kernel.quiet.2.vms⟩ _
  · intro a h
    have hit := ch.handlerAt.mp h
    rcases store with rfl | ⟨q,rfl⟩ <;> exact kernel.noHandler a hit
  · change ∃ sp, (k.setTask l.tid {task with phase:=.user}).currentSpace?=some sp
    rw [space]; exact kernel.space
  · intro x p off hit
    change Memory.location (Memory.space (k.setTask l.tid {task with phase:=.user})) x = some (p,off) at hit
    rw [show Memory.space (k.setTask l.tid {task with phase:=.user}) = Memory.space s.external from ks] at hit
    change p < k.backing.nextPage
    rw [base]; exact kernel.allocated _ _ _ hit

/-- A positive flush is charged at its actual writev site. Vector import,
    allocator failure, and successful transfer are observed on the same reply. -/
theorem flushPacket {l : Launch} {used s e c sp bs} (device : PipeDevice l)
    (kernel : StreamKernel l used s) (safe : Safe l.initial s l.tid l.ports)
    (p : PendingPipe l s e) (buffers : Buffers c s.external sp bs)
    (nr : pipeNumber e=SYS_writev) (fd : (pipeArgs e).arg1=1) (vec : (pipeArgs e).arg2=iovAddr c)
    (arity : (pipeArgs e).arg3=iovCount c) (bounded : byteCount c ≤ 1024) (positive : 0 < byteCount c)
    (charge : used+stderrPending s+byteCount c ≤ Llama2c.outMax) :
    ∃ r : PipeRequest l s e, PipeTurn r ∧ ∀ as t, Engine.step P s (.reply as)=.next t [] →
      FlushReturned l s t e as (byteCount c) := by
  let paid : WriteCharge l s e (byteCount c) := ⟨byteCount c,0,Nat.add_zero _,by
    rw [fd,ite_eq_left rfl,kernel.sink,Nat.add_zero]; exact charge⟩
  obtain ⟨r,write,entries_,turn⟩ := stdoutTurn device p kernel.pipes safe kernel.quiet buffers nr fd vec arity
    (Nat.le_trans bounded (by decide)) paid
  obtain ⟨vector,count⟩ := writeVector buffers vec arity
  have equal := Option.some.inj (r.selected.symm.trans buffers.selected)
  have len : (r.buffers.map (·.length)).sum = byteCount c := by rw [entries_,requestSize]
  refine ⟨r,turn,fun as t go => len ▸ acceptedFlush p kernel.pipes safe kernel.quiet r nr fd count ?_ write ?_ go⟩
  · rw [equal,entries_]; exact vector
  · rw [len]; omega

end ProvableZdr.Llama2c.Main.Exit
