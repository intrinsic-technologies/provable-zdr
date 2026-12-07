import ProvableZdr.Llama2c.RunState.Machine.MessageTurns
import ProvableZdr.Llama2c.Main.Exit.Stage

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Llama2c.Main Llama2c.Main.Exit

private def tables (k : KernelData) := (k.pipes,k.fileTables,k.openFiles)

private theorem startData {k : KernelData} {tid : Tid} {task : Task}
    {proc : LinuxUser.Process} {status : ExitStatus} {entry : SyscallEntry}
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false) :
    tables (startGroupExit k tid task proc status) = tables k := by
  have noRetarget (u : KernelData) : u.retargetSignals tid task (~~~task.blockedSignals) = u := by
    unfold KernelData.retargetSignals
    simp [quiet]
  simp only [startGroupExit, startGroupExitMembers, List.foldl_cons, List.foldl_nil,
      Syscalls.Exit.beginThread, Task.exitWork, phase, noRetarget, Option.isSome_none,
      Bool.false_eq_true, ite_false, Task.heldWait, Id.run, pure]
  split <;> rfl

private theorem stagePipes {l s task proc status stage x} (old : PipeFrame l s)
    (h : StagedFrom (img:=image) x s.external l.tid task proc status stage) : PipeFrame l x.machine := by
  obtain ⟨entry, phase⟩ := h.pending
  have start := startData (k := s.external) (tid := l.tid) (proc := proc) (status := status) phase h.quiet
  have data : tables (stagedKernel s.external l.tid task proc status stage) =
      tables s.external := by
    rcases stage with _ | (_ | _ | _) <;> exact start
  have frame : tables x.machine.external = tables s.external := by
    rcases h.kernel with eq | eq <;> rw [eq] <;> exact data
  simp only [tables, Prod.mk.injEq] at frame
  obtain ⟨pipes,tableEq,files⟩ := frame
  have current := stagedKernel_task (proc := proc) (status := status) h.found phase h.quiet stage
  have selected : x.machine.external.task? l.tid =
      some {task with phase := .exiting (stagedWork proc status stage), pendingSignals := [], rseq := none, rseqNotify := false} := by
    rcases h.kernel with eq | eq <;> rw [eq] <;> exact current
  have descriptors (fd) : descriptorFile? x.machine l.tid fd=descriptorFile? s l.tid fd := by
    simp only [descriptorFile?,selected,h.found,KernelData.fileTable?,tableEq,files,Option.bind_eq_bind,Option.bind_some]
  have ids (fd) : descriptionId? x.machine l.tid fd=descriptionId? s l.tid fd := by
    simp only [descriptionId?,selected,h.found,KernelData.fileTable?,tableEq,Option.bind_eq_bind,Option.bind_some]
  refine ⟨(descriptors _).trans old.stdin,(descriptors _).trans old.stdout,(descriptors _).trans old.stderr,
    fun fd mem => (ids fd).trans (old.identities fd mem),?_,?_,?_,?_⟩
  · simpa only [KernelData.pipe?,pipes] using old.source
  · simpa only [KernelData.pipeHasWriter,files] using old.closed
  · simpa only [KernelData.pipe?,pipes] using old.sink
  · simpa only [KernelData.pipeHasReader,files,KernelData.pipe?,pipes] using old.reader

private def StageIO (l : Launch) (x : LinuxUserProofs.VM.State image) : Prop :=
  Agrees instrs.lifting x ∧ ∃ (s : KernelState) (task : Task) (proc : LinuxUser.Process) (status : ExitStatus) (stage : ExitStep),
    PipeFrame l s ∧ (∀ id, s.external.socket? id=none) ∧ proc.groupExit=none ∧
    StagedFrom x s.external l.tid task proc status stage

theorem stageTerminalHeld {l s x task proc status stage} (pipe : PipeFrame l s)
    (sockets : ∀ id, s.external.socket? id=none) (fresh : proc.groupExit=none)
    (h : StagedFrom (img:=image) x s.external l.tid task proc status stage) (ag : Agrees instrs.lifting x) :
    TerminalHeld l x := by
  refine ⟨StageIO l,⟨fun z => z.1,?_,?_,?_,?_,?_⟩,ag,s,task,proc,status,stage,pipe,sockets,fresh,h⟩
  · rintro _ ⟨_,s,task,proc,status,stage,pipe,_,_,from_⟩
    exact stagePipes pipe from_
  · rintro _ _ ⟨_,_,_,_,_,_,_,_,_,from_⟩ ⟨_,⟨_,found,sys⟩,_⟩
    obtain ⟨_,selected,phase,_⟩ := from_.staged.kernel.task
    cases Option.some.inj (found.symm.trans selected)
    rw [phase] at sys
    cases sys
  · rintro _ d ⟨_,_,_,_,_,_,_,absent,_,from_⟩ ext
    cases d <;> try contradiction
    case reapExternal pid => exact engine_reap_noExternalZombie pid from_.staged.kernel.zombies
    case network id event => exact engine_network_absent id event (by simpa only [KernelData.socket?,(kernelTables from_).2] using absent id)
  · rintro x d z es ⟨ax,_,_,_,_,_,_,absent,_,from_⟩ ordinary go
    rcases from_.every ax d with rej | ⟨rfl,y,move,files,_⟩ | ⟨rfl,_,_,y,move,files,_⟩ |
      ⟨rfl,_,y,move,_,files,_⟩ | ⟨f,a,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · rw [step_reject.mp rej] at go;cases go
    · rw [(step_next move).1] at go;cases go;simp only [armedCount,armedTimers,files,Nat.le_refl]
    · rw [(step_next move).1] at go;cases go;simp only [armedCount,armedTimers,files,Nat.le_refl]
    · rw [(step_next move).1] at go;cases go;simp only [armedCount,armedTimers,files,Nat.le_refl]
    · exact (ordinary _ _ rfl).elim
    · rw [engine_network_absent id ev (by simpa only [KernelData.socket?,(kernelTables from_).2] using absent id)] at go;cases go
    · exact (engine_externalPipeEnd_ne_next go).elim
  · rintro x d z es ⟨ax,s,task,proc,status,stage,pipe,absent,fresh,from_⟩ go cont
    rcases from_.every ax d with rej | ⟨rfl,y,move,_,later⟩ | ⟨rfl,_,_,y,move,_,later⟩ |
      ⟨rfl,_,y,move,_,_,_⟩ | ⟨f,a,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · rw [step_reject.mp rej] at go;cases go
    · rw [(step_next move).1] at go;cases go
      exact ⟨y,move,ax.schedule move,s,task,proc,status,_,pipe,absent,fresh,later⟩
    · rw [(step_next move).1] at go;cases go
      exact ⟨y,move,ax.reply move,s,task,proc,status,_,pipe,absent,fresh,later⟩
    · rw [fresh] at move
      rw [(step_next move).1] at go;cases go;cases cont
    · rcases ax.trigger_every f a with rej | ⟨opened,st,dl,tm,hit,target,_,move,_⟩
      · rw [step_reject.mp rej] at go;cases go
      · rw [(step_next move).1] at go;cases go
        have base := (kernelTables from_).1 ▸ hit
        exact ⟨_,move,ax.expired ..,{s with external:=expiredKernel s.external f st dl tm},task,proc,status,stage,
          BuildTokenizerSampler.pipeFrameAfterExpiry dl tm pipe base target,absent,fresh,expiryStage from_ ..⟩
    · rw [engine_network_absent id ev (by simpa only [KernelData.socket?,(kernelTables from_).2] using absent id)] at go;cases go
    · exact (engine_externalPipeEnd_ne_next go).elim

end ProvableZdr.Llama2c.RunState.Machine
