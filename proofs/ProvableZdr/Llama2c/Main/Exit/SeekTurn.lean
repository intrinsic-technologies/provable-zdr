import ProvableZdr.Llama2c.Main.Exit.StreamKernel
import ProvableZdr.Llama2c.Main.Exit.StdinBranches

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Musl.Stdio

theorem TravelReady.phase {l s t} (old : TravelReady l s) (ch : PhaseChanged s.external t.external l.tid)
    (cur : s.external.current = some l.tid) (safe : Safe l.initial t l.tid l.ports) : TravelReady l t := by
  obtain ⟨a,b,was,now,proc,_⟩ := ch.task?
  have space : Memory.space t.external = Memory.space s.external := congrArg (·.getD {}) (ch.memory cur).1
  have fs := congrArg KernelData.fileSystem ch.eq_tasks
  exact ⟨safe,old.exit.phaseChanged ch,ch.onlyTask old.only,
    fun u hit => (Option.some.inj (hit.symm.trans now)) ▸ proc.trans (old.owner a was),
    fun id => (congrArg (fun k : KernelData => k.socket? id) ch.eq_tasks).trans (old.absent id),
    fun x m pg hit w bk => by
      change pg ∉ t.external.fileSystem.pages
      have fileEq : t.external.fileSystem = s.external.fileSystem := fs
      rw [fileEq]; rw [space] at hit; exact old.files x m pg hit w bk⟩

theorem TravelReady.expired {l s file timer st} (h : TravelReady l s) (dl tm)
    (found : s.external.openFiles.openFiles.get? file = some timer) (target : timer.target = .timerfd st) :
    TravelReady l {s with external := expiredKernel s.external file st dl tm} :=
  ⟨BuildTokenizerSampler.safeAfterExpiry dl tm h.safe found target,h.exit.expired,onlyTask_expiredKernel h.only _ _ _ _,h.owner,h.absent,h.files⟩

/-- All decisions at the pending Llama2c.stdin seek. The continuation receives the
    actual ESPIPE return, with the same selected space and backing as the call. -/
theorem seekPending {l : Launch} {used : Nat} {inner : Call} {args regs : Regs} {suffix : Nat}
    (num : callNumber regs = SYS_lseek) (fd : (callArguments regs).arg1=0)
    (whence : (callArguments regs).arg3=SEEK_CUR) (capture : Keep args regs)
    (after_ : ∀ {x z scope}, PendingCall x l.tid "__lseek" 1 2 stdinFrames regs →
      x.machine.external.currentSpace? = (ExitFile.pushed inner).currentSpace? →
      x.machine.external.backing = (ExitFile.pushed inner).backing →
      Keep args regs → ReturnedRegs regs Errno.ESPIPE.result scope →
      CallReturns instrs.lifting x [] l.tid "__lseek" 2 stdinFrames (Fn.__lseek.b2 place___lseek)
        x.machine.external scope z →
      TravelReady l z.machine → StreamKernel l used z.machine →
      ExitPath l z.machine (suffix+armedCount z.machine.external))
    (budget : Nat) {x : State image} (ag : Agrees instrs.lifting x) (ready : TravelReady l x.machine)
    (kernel : StreamKernel l used x.machine) (pending : PendingCall x l.tid "__lseek" 1 2 stdinFrames regs)
    (space : x.machine.external.currentSpace? = (ExitFile.pushed inner).currentSpace?)
    (backing : x.machine.external.backing = (ExitFile.pushed inner).backing)
    (room : 1+suffix+armedCount x.machine.external ≤ budget) : ExitPath l x.machine budget := by
  induction budget generalizing x with
  | zero => omega
  | succ b ih =>
    obtain ⟨extras,scope,z,ret,call⟩ := seekReturns ag pending kernel.pipes ready.exit.quiet kernel.quiet.2
      num fd whence (kernel.noHandler _)
    obtain ⟨task,e,found,phase,number,arguments,_⟩ := pending.entry
    obtain ⟨go,safe,_,_,record,seen,allowed,_⟩ := Cleanup.stdinReply kernel.pipes ready.safe
      kernel.quiet.1 kernel.quiet.2 pending.current found phase (number.trans num) (arguments ▸ fd) (arguments ▸ whence)
    have equal := (LinuxUser.Step.Result.next.inj (go.symm.trans (step_next call.step).1)).1
    have nextSafe := equal ▸ safe
    have ok : Observed l x.machine (.reply []) := by
      refine ⟨?_,by simp [Composition.decodeAt]⟩
      intro q h
      obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
      cases Option.some.inj (hc.symm.trans seen)
      exact allowed
    have answers (as : List Answer) : (linuxUserVM image instrs.knows).step x (.reply as) = .reject ∨ as = [] := by
      by_cases h : as=[]; exact .inr h; exact .inl (extras as h)
    apply ExitPath.turn (SiteState.ofKernel found (by rw [phase]; intro h; cases h))
      (StateFacts.of_pendingCall_other pending (by rw [num]; decide)
        (CallArgsOk.of_argsOk (by
          rw [num, show (SYS_lseek : BitVec 64).toNat = Spec.Llama2c.SYS_lseek from rfl]
          exact Cleanup.stdinSeekAllowed _ fd whence) (by rw [num]; decide)))
      ready.safe (advanceOfProductive (step_next call.step).1 rfl)
    intro d passive
    rcases pending.every_of ag answers d with rej | ⟨rfl,sched⟩ | ⟨_,rfl,rfl⟩ | ⟨file,as,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl (.inl (step_reject.mp rej))
    · exact .inl (.inr ⟨_,rfl,(step_next sched).1⟩)
    · refine .inr ⟨_,(step_next call.step).1,ok,?_⟩
      apply (after_ pending space backing capture ret call (ready.phase call.store pending.current nextSafe) (kernel.phase call.store pending.current)).weaken
      rw [call.store.armedCount]; omega
    · rcases ag.trigger_every file as with rejected | ⟨_,st,dl,tm,found,target,_,go,spent⟩
      · exact .inl (.inl (step_reject.mp rejected))
      · exact .inr ⟨_,(step_next go).1,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,
          ih (ag.expired ..) (ready.expired dl tm found target) (kernel.expired dl tm found target)
            (pending.expired ..) space backing (by omega)⟩
    · obtain ⟨_,_,alone,_⟩ := ready.exit.alone
      exact .inl (.inl (engine_reap_noExternalZombie pid alone.zombies))
    · exact .inl (.inl (engine_network_absent id ev (ready.absent id)))
    · exact passive.elim

end ProvableZdr.Llama2c.Main.Exit
