import ProvableZdr.Llama2c.MapWeights.KilledFrame
import ProvableZdr.Llama2c.Main.Exit.SiteTrace
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites

namespace ProvableZdr.Llama2c.MapWeights.FaultExit
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c
open Composition Concrete CallLegs Llama2c.Main.Exit

private theorem progress {x : State Img.image} {tid work} (ag : Agrees Img.instrs.lifting x)
    (staged : ExitStaged x tid work) : Composition.Advance x.machine := by
  have withCurrent {y : State Img.image} (agree : Agrees Img.instrs.lifting y)
      (hy : ExitStaged y tid work) (cur : y.machine.external.current = some tid) :
      ∃ z es, Engine.step P y.machine (.reply []) = .next z es ∧
        (es = [] ∨ ∃ pid status, es = [.exit pid status]) := by
    rcases hy.reply_nil agree cur with ⟨_, _, z, go, _⟩ | ⟨_, task, z, _, go, _⟩
    · exact ⟨_, _, (step_next go).1, .inl rfl⟩
    · exact ⟨_, _, (step_next go).1, .inr ⟨_, _, rfl⟩⟩
  rcases staged.kernel.current with off | cur
  · obtain ⟨y, go, _, kernel, selected⟩ := staged.schedule ag off
    obtain ⟨z, es, next, empty | ⟨_, _, ended⟩⟩ :=
      withCurrent (ag.schedule go) selected (kernel ▸ rfl)
    · subst es
      exact ⟨[.schedule tid, .reply []], .inr ⟨by simp [Ladder.trace, (step_next go).1, next, Ladder.exitStatus?], by change 0 < 1; decide⟩⟩
    · subst es
      exact ⟨[.schedule tid, .reply []], .inl (by simp [Ladder.trace, (step_next go).1, next, Ladder.exitStatus?])⟩
  · obtain ⟨z, es, next, empty | ⟨_, _, ended⟩⟩ := withCurrent ag staged cur
    · subst es
      exact advanceOfProductive next rfl
    · subst es
      exact ⟨[.reply []], .inl (by simp [Ladder.trace, next, Ladder.exitStatus?])⟩

private theorem noCall {x : State Img.image} {tid work} (h : ExitStaged x tid work)
    (answers : List Syscalls.Answer) : Composition.callAt x.machine (.reply answers) = [] := by
  obtain ⟨t,found,phase,_⟩ := h.kernel.task
  rcases h.kernel.current with idle | current
  · simp [Composition.callAt,Ladder.completedSyscall,idle]
  · simp [Composition.callAt,Ladder.completedSyscall,current,found,phase]

private theorem atNotify {l : Launch} {x y : State Img.image} {work pid status}
    (ag : Agrees Img.instrs.lifting x) (h : ExitStaged x l.tid work)
    (safe : Safe l.initial x.machine l.tid l.ports)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.reply []) = .next y [.exit pid status]) :
    Safe l.initial y.machine l.tid l.ports ∧ PendingCallAllowed y.machine l.tid := by
  rcases h.every ag (.reply []) with reject | ⟨no,_⟩ | ⟨no,_⟩ | ⟨_,_,_,_,_,empty,_⟩ |
    ⟨_,_,_,_,_,_,next,_,store⟩ | ⟨_,_,no,_⟩ | ⟨_,_,no,_⟩ | ⟨_,no,_⟩
  · rw [go] at reject; contradiction
  · cases no
  · cases no
  · rw [go] at empty; cases empty
  · rw [go] at next
    cases next
    exact ⟨safeAfterNotify safe (fun _ ne => h.kernel.gone ne) store,
      PendingCallAllowed.of_absent (goneAfterNotify (fun _ ne => h.kernel.gone ne) store l.tid)⟩
  · cases no
  · cases no
  · cases no

structure KillOrigin (l : Launch) (s : KernelState) (task : Task) (proc : LinuxUser.Process) : Prop where
  safe : Safe l.initial s l.tid l.ports
  alone : StagedKillAlone s.external l.tid task proc
  user : task.phase = .user
  quiet : task.signalPending = false
  absent : ∀ id, s.external.socket? id = none
  event : ExitedAmong l.initial l.tid [.exit task.process (.killed Signal.SIGSEGV true)]

def stageLive (l : Launch) (k : KernelState) (n : Nat) : Prop :=
  ∃ (x : State Img.image) (s : KernelState) (task : Task) (proc : LinuxUser.Process) (addr : BitVec 64) (stage : ExitStep),
    x.machine = k ∧ Agrees Img.instrs.lifting x ∧ KillOrigin l s task proc ∧
    KilledFrom x (pushTrappedAt s.external l.tid task addr) l.tid task proc stage ∧
    exitStagesLeft (stagedWork proc (.killed Signal.SIGSEGV true) stage) ≤ n

def stagedInvariant (l : Launch) (stop : KernelState → Prop) : ExpiryInvariant l stop where
  live := stageLive l
  facts := by
    rintro _ _ ⟨_,_,_,_,_,_,rfl,_,_,h,_⟩ _
    obtain ⟨_,found,phase,_⟩ := h.staged.kernel.task
    exact StateFacts.of_not_user (by rw [found]; simp [phase])
      (PendingReadOpen.of_not_syscall found (by simp [phase]))
      (PendingCallAllowed.of_not_syscall found (by simp [phase]))
  turn := by
    rintro _ n ⟨x,s,task,proc,addr,stage,rfl,ag,src,h,bound⟩
    have safe := stagedSafe src.safe src.alone src.user src.quiet h
    have sock (id) : x.machine.external.socket? id = none := by
      simpa only [KernelData.socket?,sockets src.user src.quiet h] using src.absent id
    refine .inr ⟨safe,progress ag h.staged,fun d ordinary passive => ?_⟩
    by_cases external : RejectExternal d = true
    · simp only [external,ite_true]
      cases d <;> try contradiction
      case reapExternal pid => exact engine_reap_noExternalZombie pid h.staged.kernel.zombies
      case network id event => exact engine_network_absent id event (sock id)
    simp only [external,Bool.false_eq_true,ite_false]
    rcases h.every ag d with reject | ⟨rfl,y,go,_,h'⟩ | ⟨rfl,stage',edge,y,go,_,h'⟩ |
      ⟨rfl,_,y,go,_⟩ | ⟨file,a,_,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · simp [Composition.Step,step_reject.mp reject]
    · simp only [Composition.Step,(step_next go).1,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,
        Bool.false_eq_true,ite_false]
      exact ⟨by simp [Composition.callAt],by simp [Composition.decodeAt],.inl trivial,n,
        ⟨y,s,task,proc,addr,stage,rfl,ag.schedule go,src,h',bound⟩,by simp [Ladder.productive]⟩
    · have spent := exitStagesLeft_nextStep (proc:=proc) (status:=.killed Signal.SIGSEGV true) edge
      simp only [Composition.Step,(step_next go).1,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,
        Bool.false_eq_true,ite_false]
      exact ⟨by simp [noCall h.staged],by simp [Composition.decodeAt],.inl trivial,_,
        ⟨y,s,task,proc,addr,stage',rfl,ag.reply go,src,h',Nat.le_refl _⟩,by change _ + 1 ≤ n; omega⟩
    · simp only [Composition.Step,(step_next go).1]
      exact ⟨by simp [noCall h.staged],by simp [Composition.decodeAt],src.event,atNotify ag h.staged safe go⟩
    · exact (ordinary file a rfl).elim
    · exact (external rfl).elim
    · exact passive.elim
  count := by
    rintro _ n d t es ⟨x,s,task,proc,addr,stage,rfl,ag,src,h,bound⟩ ordinary next
    rcases h.every ag d with reject | ⟨rfl,y,go,files,_⟩ | ⟨rfl,_,_,y,go,files,_⟩ |
      ⟨rfl,_,y,go,_,files,_⟩ | ⟨f,a,_,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · rw [step_reject.mp reject] at next; cases next
    · rw [(step_next go).1] at next; cases next; simp only [armedCount,armedTimers,files]; exact Nat.le_refl _
    · rw [(step_next go).1] at next; cases next; simp only [armedCount,armedTimers,files]; exact Nat.le_refl _
    · rw [(step_next go).1] at next; cases next; simp only [armedCount,armedTimers,files]; exact Nat.le_refl _
    · exact (ordinary f a rfl).elim
    · have reject := engine_network_absent (p:=P) (s:=x.machine) id ev
          (by simpa only [KernelData.socket?,sockets src.user src.quiet h] using src.absent id)
      rw [reject] at next; cases next
    · exact (engine_externalPipeEnd_ne_next next).elim
  expiry := by
    rintro _ n file answers t ⟨x,s,task,proc,addr,stage,rfl,ag,src,h,bound⟩ next
    rcases h.every ag (.trigger file answers) with rej | ⟨no,_⟩ | ⟨no,_⟩ | ⟨no,_⟩ |
      ⟨_,_,y,eq,go,ag',h',_⟩ | ⟨_,_,no,_⟩ | ⟨_,no,_⟩
    · rw [step_reject.mp rej] at next; cases next
    · cases no
    · cases no
    · cases no
    · cases eq; rw [(step_next go).1] at next; cases next
      exact ⟨y,s,task,proc,addr,stage,rfl,ag',src,h',bound⟩
    · cases no
    · cases no

theorem stageSite {l : Launch} {s n} (live : stageLive l s n) : SiteState l s := by
  obtain ⟨y,_,_,_,_,_,rfl,_,_,reached,_⟩ := live
  obtain ⟨t,found,phase,_⟩ := reached.staged.kernel.task
  exact SiteState.ofKernel found (by rw [phase]; intro bad; cases bad)

/-- The four native cleanup replies and all intervening schedules and timer
    decisions end the launched process with the default SIGSEGV status. -/
theorem finishStaged {l : Launch} {s : KernelState} {task proc addr stage} {x : State Img.image}
    (src : KillOrigin l s task proc) (ag : Agrees Img.instrs.lifting x)
    (h : KilledFrom x (pushTrappedAt s.external l.tid task addr) l.tid task proc stage)
    (stop : KernelState → Prop) :
    ToCut l stop x.machine (exitStagesLeft (stagedWork proc (.killed Signal.SIGSEGV true) stage) +
      armedCount x.machine.external) ∧ SiteTrace l x.machine := by
  have live : stageLive l x.machine (exitStagesLeft (stagedWork proc (.killed Signal.SIGSEGV true) stage)) :=
    ⟨x,s,task,proc,addr,stage,rfl,ag,src,h,Nat.le_refl _⟩
  refine ⟨ExpiryContinuation.toCut ⟨stagedInvariant l stop,_,live,Nat.le_refl _⟩,?_⟩
  exact SiteTrace.ofExpiryInvariant (stagedInvariant l (fun _ => False)) stageSite live

end ProvableZdr.Llama2c.MapWeights.FaultExit
