import ProvableZdr.Llama2c.RunState.Machine.MessageStaged
import ProvableZdr.Llama2c.RunState.Machine.MessageTravel

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Spec Spec.Llama2c
open Composition Composition.CallLegs Llama2c.Main Llama2c.Main.Exit

private structure GroupPending (l : Launch) (x : LinuxUserProofs.VM.State image) : Prop where
  live : ∃ f site back stack regs, PendingCall x l.tid f site back stack regs ∧
    callNumber regs=Syscalls.ExitGroup.number ∧ (callArguments regs).arg1=1
  agree : Agrees instrs.lifting x
  ready : TravelReady l x.machine
  pipes : PipeFrame l x.machine

theorem groupPendingGame {l x f site back stack regs} (p : PendingCall (img:=image) x l.tid f site back stack regs)
    (num : callNumber regs=Syscalls.ExitGroup.number) (status : (callArguments regs).arg1=1)
    (ag : Agrees instrs.lifting x) (ready : TravelReady l x.machine) (pipe : PipeFrame l x.machine) :
    TerminalGame l x (5+armedCount x.machine.external) := by
  refine ⟨exitGroupSitesOfStatus ag p num (.inr status) ready.exit ready.safe ready.only ready.owner ready.absent,?_⟩
  apply terminalExtend (GroupPending l) (fun h => h.agree) (fun h => h.pipes) _ (fun h => writerReject h.ready) _ _
    ⟨⟨f,site,back,stack,regs,p,num,status⟩,ag,ready,pipe⟩
  · rintro y e q ⟨_,⟨t,found,phase⟩,pipeCall⟩
    obtain ⟨_,_,_,_,r,call,num,_⟩ := q.live
    obtain ⟨_,e',hit,pending,number,_,_⟩ := call.entry
    cases Option.some.inj (found.symm.trans hit)
    cases phase.symm.trans pending
    have nr : pipeNumber e=231 := congrArg BitVec.toNat (number.trans num)
    simp only [PipeCall,nr] at pipeCall
    exfalso
    rcases pipeCall with ⟨h,_⟩|h|h <;> revert h <;> decide
  · rintro y d z es q ordinary go
    obtain ⟨_,_,_,_,_,p,num,_⟩ := q.live
    obtain ⟨task,proc,alone,_⟩ := q.ready.exit.alone
    obtain ⟨_,entry,found,phase,_⟩ := p.entry
    cases Option.some.inj (alone.found.symm.trans found)
    have quiet := (q.ready.exit.quiet.task p.current alone.found).signals
    have files {a b : KernelData} (same : a.openFiles=b.openFiles) : armedCount a≤armedCount b := by
      simp only [armedCount,armedTimers,same,Nat.le_refl]
    rcases p.every_of q.agree (p.reply_exitGroup_every q.agree q.ready.exit.quiet num alone.found alone.group
      alone.alone q.ready.exit.positive alone.robust alone.namespaceReady alone.children alone.modeled) d with rej | ⟨_,move⟩ |
      ⟨_,rfl,⟨_,_,move,_,_,kernel⟩ | ⟨_,_,move,_,_,kernel⟩⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · rw [step_reject.mp rej] at go;cases go
    · rw [(step_next move).1] at go;cases go;exact Nat.le_refl _
    · rw [(step_next move).1] at go;cases go;apply files;rw [kernel];exact startGroupExit_openFiles _ _ _ _ _ entry phase quiet
    · rw [(step_next move).1] at go;cases go;apply files;rw [kernel];exact (exitGroupKernel_facts _ _ _ _ _ entry alone.found phase quiet alone.alone).2.2
    · exact (ordinary _ _ rfl).elim
    · rw [engine_reap_noExternalZombie pid alone.zombies] at go;cases go
    · rw [engine_network_absent id ev (q.ready.absent id)] at go;cases go
    · exact (engine_externalPipeEnd_ne_next go).elim
  · rintro y d z es q go cont
    obtain ⟨f,b,k,rs,r,p,num,status⟩ := q.live
    obtain ⟨task,proc,alone,fresh⟩ := q.ready.exit.alone
    obtain ⟨_,entry,found,phase,_⟩ := p.entry
    cases Option.some.inj (alone.found.symm.trans found)
    have quiet := (q.ready.exit.quiet.task p.current alone.found).signals
    rcases p.every_of q.agree (p.reply_exitGroup_every q.agree q.ready.exit.quiet num alone.found alone.group
      alone.alone q.ready.exit.positive alone.robust alone.namespaceReady alone.children alone.modeled) d with rej | ⟨_,move⟩ |
      ⟨_,rfl,⟨_,z',move,az,positions,kernel⟩ | ⟨_,_,move,_,_,_⟩⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · rw [step_reject.mp rej] at go;cases go
    · rw [(step_next move).1] at go;cases go;exact ⟨_,move,.inl q⟩
    · rw [(step_next move).1] at go;cases go
      have stage := StagedFrom.start alone phase quiet kernel ⟨_,positions ▸ p.position⟩
      exact ⟨_,move,.inr (stageTerminalHeld q.pipes q.ready.absent fresh stage az)⟩
    · rw [fresh] at move
      rw [(step_next move).1] at go;cases go;cases cont
    · rcases q.agree.trigger_every f a with rej | ⟨opened,st,dl,tm,found,target,_,move,_⟩
      · rw [step_reject.mp rej] at go;cases go
      · rw [(step_next move).1] at go;cases go
        exact ⟨_,move,.inl ⟨⟨_,_,_,_,_,p.expired ..,num,status⟩,q.agree.expired ..,
          ⟨BuildTokenizerSampler.safeAfterExpiry dl tm q.ready.safe found target,q.ready.exit.expired,onlyTask_expiredKernel q.ready.only _ _ _ _,
            q.ready.owner,q.ready.absent,q.ready.files⟩,BuildTokenizerSampler.pipeFrameAfterExpiry dl tm q.pipes found target⟩⟩
    · rw [engine_reap_noExternalZombie pid alone.zombies] at go;cases go
    · rw [engine_network_absent id ev (q.ready.absent id)] at go;cases go
    · exact (engine_externalPipeEnd_ne_next go).elim

end ProvableZdr.Llama2c.RunState.Machine
