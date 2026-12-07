import ProvableZdr.Llama2c.RunState.Machine.MessageCall
import ProvableZdr.Llama2c.RunState.Machine.WriterGlobals
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Diagnostic

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Composition.Concrete Llama2c.Main Llama2c.Main.Exit Musl.Stdio WriteRequest Llama2c.Calls Mallocng

private theorem preparedLoad {l s J c core writer} (input : MessageInput l s J c)
    (reached : MessageWriterAt c core writer) (fp : Fwrite.fp c=stderr) (src : Fwrite.src c=0x413000) (len : Fwrite.total c=15)
    (a : Ptr) (bits : Nat) (small : a.toNat+bits/8≤0x419000) (fileOff : NumDisjoint (a,bits/8) (stderr,Musl.Stdio.fileBytes)) :
    memLoad (prepared writer) a bits=memLoad c.mem a bits := by
  have room := messageCallback input reached fp src len
  have bound := Nat.le_trans small (by decide : 0x419000≤Memory.userLimit)
  apply Eq.trans _ (reached.staticLoad input fp a bits small fileOff)
  exact room.stack.loadOut (frame writer) (slotsIn writer rfl (by decide) room.top _) ⟨bound,.inl (Nat.le_trans small room.floor)⟩

theorem preparedCharge {l s J c core writer} (input : MessageInput l s J c)
    (reached : MessageWriterAt c core writer) (fp : Fwrite.fp c=stderr) (src : Fwrite.src c=0x413000) (len : Fwrite.total c=15)
    {z : KernelState} (mem : z.external.currentSpace?=(prepared writer).currentSpace?) (backing : z.external.backing=(prepared writer).backing)
    (sink : (pipeBytes z l.ports.sink).length=0) : (pipeBytes z l.ports.sink).length+stdoutPending z+15≤Llama2c.outMax := by
  have atEntry := input.pristine.output
  have out : stdoutPending {s with external:=c.mem}=0 := by omega
  have equal : stdoutPending z=stdoutPending {s with external:=c.mem} := by
    unfold stdoutPending filePending
    rw [Musl.memLoad_of_memory mem backing,Musl.memLoad_of_memory mem backing,
      preparedLoad input reached fp src len _ _ (by decide) (.inr (by decide)),
      preparedLoad input reached fp src len _ _ (by decide) (.inr (by decide))]
  rw [sink,equal,out];decide

structure MessageFunds (l : Launch) (s : KernelState) (balance : Nat → Prop := (· = 0)) : Prop where
  kernel : KernelStore s
  sink : balance (pipeBytes s l.ports.sink).length

theorem MessageFunds.native {l s t balance} (old : MessageFunds l s balance) (edit : NativeStore s.external t.external) : MessageFunds l t balance := by
  have backing {a b : KernelData} (steps : NativeStore a b) :
      b={a with backing:=b.backing} ∧ b.backing.nextPage=a.backing.nextPage := by
    induction steps with
    | same => exact ⟨rfl,rfl⟩
    | @write m bits p v _ =>
      have e := KeptBytes.store m p v
      obtain ⟨_,eq⟩ := e.eq
      exact ⟨by rw [eq],e.nextPage⟩
    | trans _ _ one two => exact ⟨by rw [two.1,one.1],two.2.trans one.2⟩
  obtain ⟨eq,page⟩ := backing edit
  obtain ⟨⟨kvm,handler,space,proc,files,maps,apart⟩,paid⟩ := old
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [eq];exact ⟨kvm.files,kvm.vms⟩
  · rw [eq];exact handler
  · rw [eq];exact space
  · rw [eq];exact proc
  · rw [page,eq];exact files
  · rw [page,eq];exact maps
  · rw [eq];exact apart
  · unfold pipeBytes;rw [eq];exact paid

theorem MessageFunds.expired {l s f opened st dl balance} tm (old : MessageFunds l s balance)
    (_found : s.external.openFiles.openFiles.get? f=some opened) (_target : opened.target=.timerfd st) (_ : st.timer=.armed dl) :
    MessageFunds l {s with external:=expiredKernel s.external f st dl tm} balance := by
  obtain ⟨k,h⟩ := old
  exact ⟨⟨noKvm_expiredKernel k.noKvm f st dl tm,k.noHandler,k.space,k.process,k.allocatedFiles,k.allocatedMappings,k.filesApart⟩,h⟩

theorem MessageFunds.phase {l s t balance} (old : MessageFunds l s balance) (change : PhaseChanged s.external t.external l.tid)
    (current : s.external.current=some l.tid) : MessageFunds l t balance := by
  have mem := change.memory current
  have same : Memory.space t.external=Memory.space s.external := congrArg (·.getD {}) mem.1
  have phaseChange := change
  obtain ⟨task,phase,found,_,_,eq⟩ := phaseChange
  have hit : t.external.task? l.tid=some {task with phase} := by rw [eq,task?_setTask,ite_eq_left rfl]
  have proc : t.external.currentProcess?=s.external.currentProcess? := by
    have active := change.current.trans current
    simp only [KernelData.currentProcess?,KernelData.currentTask?,active,current,Option.bind_some,hit,found]
    change t.external.process? task.process=s.external.process? task.process
    rw [eq];rfl
  obtain ⟨k,z⟩ := old
  refine ⟨⟨change.noKvm k.noKvm,?_,?_,proc ▸ k.process,?_,?_,?_⟩,?_⟩
  · intro tid a h
    apply k.noHandler tid a
    apply (HandlerAt.congr (k:=t.external) (k₀:=s.external) ?_ change.processes).mp h
    by_cases issuing : tid=l.tid
    · subst tid;rw [hit,found];rfl
    · rw [eq,task?_setTask,ite_eq_right (Ne.symm issuing)]
  · rw [mem.1];exact k.space
  · rw [eq];exact k.allocatedFiles
  · rw [same,mem.2];exact k.allocatedMappings
  · rw [same,eq];exact k.filesApart
  · unfold pipeBytes;rw [eq];exact z

end ProvableZdr.Llama2c.RunState.Machine
