import ProvableZdr.Llama2c.RunState.Machine.MessageTravel
import ProvableZdr.Llama2c.Main.Exit.CallFrame

namespace ProvableZdr.Llama2c.RunState.Machine
open LinuxUserPrelude X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Llama2c.Main Llama2c.Main.Exit

theorem messagePhasePipes {l s t} (old : PipeFrame l s) (ch : PhaseChanged s.external t.external l.tid) :
    PipeFrame l t := by
  obtain ⟨task,mode,was,_,_,eq⟩ := ch
  have now : t.external.task? l.tid = some {task with phase := mode} := by rw [eq]; simp [task?_setTask]
  have fds (fd) : descriptorFile? t l.tid fd = descriptorFile? s l.tid fd := by
    unfold descriptorFile?; rw [now,was,eq]; rfl
  have ids (fd) : descriptionId? t l.tid fd = descriptionId? s l.tid fd := by
    unfold descriptionId?; rw [now,was,eq]; rfl
  refine ⟨(fds 0).trans old.stdin,(fds 1).trans old.stdout,(fds 2).trans old.stderr,
    fun fd h => (ids fd).trans (old.identities fd h),?_,?_,?_,?_⟩
  all_goals rw [eq]
  · exact old.source
  · exact old.closed
  · exact old.sink
  · exact old.reader

theorem messagePhaseReady {l s t} (old : TravelReady l s) (ch : PhaseChanged s.external t.external l.tid)
    (cur : s.external.current=some l.tid) (safe : Safe l.initial t l.tid l.ports) : TravelReady l t := by
  obtain ⟨a,b,was,now,proc,_⟩ := ch.task?
  have space : Memory.space t.external=Memory.space s.external := congrArg (·.getD {}) (ch.memory cur).1
  have fs := congrArg KernelData.fileSystem ch.eq_tasks
  exact ⟨safe,old.exit.phaseChanged ch,ch.onlyTask old.only,
    fun u hit => (Option.some.inj (hit.symm.trans now)) ▸ proc.trans (old.owner a was),
    fun id => (congrArg (fun k : KernelData => k.socket? id) ch.eq_tasks).trans (old.absent id),
    fun x m pg hit w bk => by change pg ∉ t.external.fileSystem.pages;have eq : t.external.fileSystem=s.external.fileSystem := fs;rw [eq];rw [space] at hit;exact old.files x m pg hit w bk⟩

theorem messageExpiryReady {l s f opened st} (vr : TravelReady l s) (dl tm)
    (found : s.external.openFiles.openFiles.get? f=some opened) (target : opened.target=.timerfd st) :
    TravelReady l {s with external:=expiredKernel s.external f st dl tm} :=
  ⟨BuildTokenizerSampler.safeAfterExpiry dl tm vr.safe found target,vr.exit.expired,onlyTask_expiredKernel vr.only _ _ _ _,vr.owner,vr.absent,vr.files⟩

/-- Reflect the actual syscall instruction, passing its captured operands,
    phase change and complete pre-entry timer history to its reply handler. -/
theorem messageCallGameAlong {l : Launch} {u : Thread KernelData} {f F site cont stack args suffix}
    (R : KernelState → Prop)
    (keep : ∀ {s t : KernelState} {d}, R s → Engine.step P s d = .next t [] → R t)
    (sys : SysCall image f F site cont)
    (step : ∀ m, (u.withStore m).step image=.kernel args m (.block f site cont stack))
    (pc : ∀ m, OrdinaryPC (u.withStore m))
    (Q : KernelState → Prop)
    (expired : ∀ {s f opened st dl} tm, Q s → s.external.openFiles.openFiles.get? f=some opened →
      opened.target=.timerfd st → st.timer=.armed dl → Q {s with external:=expiredKernel s.external f st dl tm})
    (reply : ∀ {y : LinuxUserProofs.VM.State image} {regs : Regs} {prior : KernelState}, Agrees instrs.lifting y →
      TravelReady l y.machine → PipeFrame l y.machine → Q prior →
      TimersExpired u.cursor.store prior.external → PhaseChanged prior.external y.machine.external l.tid →
      PendingCall y l.tid f site cont stack regs → callNumber regs=callNumber args →
      (∀ i (hi : i<Reg.count), Live (F.live site) i → regs[i]=args[i]) → R y.machine → TerminalGame l y (suffix+armedCount y.machine.external))
    (budget : Nat) {x : LinuxUserProofs.VM.State image} (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (u.withStore x.machine.external)) (ready : TravelReady l x.machine)
    (pipe : PipeFrame l x.machine) (q : Q x.machine) (times : TimersExpired u.cursor.store x.machine.external)
    (r : R x.machine) (room : 1+suffix+armedCount x.machine.external≤budget) : TerminalGame l x budget := by
  induction budget generalizing x with
  | zero => omega
  | succ i ih =>
    obtain ⟨_,enabled,_⟩ := ag.run_call instrs run (step _) sys {}
    obtain ⟨addr,rip,lo,hi,decode,siteAt⟩ := pc x.machine.external
    have noPipe {e} (hp : PendingPipe l x.machine e) : False := by
      obtain ⟨t,found,h⟩ := run.user
      obtain ⟨_,⟨_,found',sys⟩,_⟩ := hp
      cases Option.some.inj (found.symm.trans found');rw [h] at sys;cases sys
    apply terminalGameTurn ag pipe (fun hp => (noPipe hp).elim) (SiteState.running ag run rip siteAt)
      (StateFacts.of_running ag run)
      ready.safe (advanceOfProductive (step_next enabled).1 rfl) (writerReject ready)
    intro d passive
    rcases ag.lone_call instrs run ready.only (step _) sys d with rej | ⟨rfl,sched⟩ |
      ⟨k,y,rfl,go,ay,_,ph,regs,pending,num,live⟩ | ⟨file,as,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
    · exact .inl rej
    · exact .inr (.inl ⟨_,rfl,sched⟩)
    · obtain ⟨_,_,found,phase,_⟩ := pending.entry
      have safe := pendingSafe (s:=x.machine) ph ready.safe found phase
      have later := reply ay (messagePhaseReady ready ph run.current (safeAtKernel (s:={x.machine with external:=y.machine.external}) rfl safe))
        (messagePhasePipes pipe ph) q times ph pending num live (keep r (step_next go).1)
      exact .inr (.inr ⟨_,go,shutdownObservedAt ag run rip lo hi decode k,Nat.le_of_eq ph.armedCount,
        later.weaken (by rw [ph.armedCount];omega)⟩)
    · rcases ag.trigger_every file as with rej | ⟨opened,st,dl,tm,hit,target,armed,go,spent⟩
      · exact .inl rej
      · exact .inr (.inr ⟨_,go,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,by omega,
          ih (ag.expired ..) (run.expired ..) (messageExpiryReady ready dl tm hit target)
            (BuildTokenizerSampler.pipeFrameAfterExpiry dl tm pipe hit target) (expired tm q hit target armed)
            (times.appendExpiry tm hit target armed) (keep r (step_next go).1) (by omega)⟩)
    · exact .inl (step_reject.mpr (writerReject ready (d:=.reapExternal pid) rfl))
    · exact .inl (step_reject.mpr (writerReject ready (d:=.network id ev) rfl))
    · exact passive.elim

theorem messageCallGame {l : Launch} {u : Thread KernelData} {f F site cont stack args suffix}
    (sys : SysCall image f F site cont)
    (step : ∀ m, (u.withStore m).step image=.kernel args m (.block f site cont stack))
    (pc : ∀ m, OrdinaryPC (u.withStore m))
    (Q : KernelState → Prop)
    (expired : ∀ {s f opened st dl} tm, Q s → s.external.openFiles.openFiles.get? f=some opened →
      opened.target=.timerfd st → st.timer=.armed dl → Q {s with external:=expiredKernel s.external f st dl tm})
    (reply : ∀ {y : LinuxUserProofs.VM.State image} {regs : Regs} {prior : KernelState}, Agrees instrs.lifting y →
      TravelReady l y.machine → PipeFrame l y.machine → Q prior →
      TimersExpired u.cursor.store prior.external → PhaseChanged prior.external y.machine.external l.tid →
      PendingCall y l.tid f site cont stack regs → callNumber regs=callNumber args →
      (∀ i (hi : i<Reg.count), Live (F.live site) i → regs[i]=args[i]) → TerminalGame l y (suffix+armedCount y.machine.external))
    (budget : Nat) {x : LinuxUserProofs.VM.State image} (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (u.withStore x.machine.external)) (ready : TravelReady l x.machine)
    (pipe : PipeFrame l x.machine) (q : Q x.machine) (times : TimersExpired u.cursor.store x.machine.external)
    (room : 1+suffix+armedCount x.machine.external≤budget) : TerminalGame l x budget :=
  messageCallGameAlong (fun _ => True) (fun _ _ => trivial) sys step pc Q expired
    (fun ag ready pipes q times phase pend number regs _ => reply ag ready pipes q times phase pend number regs)
    budget ag run ready pipe q times trivial room

end ProvableZdr.Llama2c.RunState.Machine
