import ProvableZdr.Llama2c.RunState.Machine.MessageTurns
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Llama2c.Main Llama2c.Main.Exit

theorem writerReject {l s} (ready : TravelReady l s) : ∀ {d}, RejectExternal d=true → Engine.step P s d=.reject := by
  intro d outside
  cases d <;> try contradiction
  case network id event => exact engine_network_absent id event (ready.absent id)
  case reapExternal pid =>
    obtain ⟨_,_,alone,_⟩ := ready.exit.alone
    exact engine_reap_noExternalZombie pid alone.zombies

theorem nativeTables {a b} (stores : NativeStore a b) : b.openFiles=a.openFiles := by
  induction stores with
  | same => rfl
  | write ptr val _ => obtain ⟨_,eq⟩ := (KeptBytes.store _ ptr val).eq;rw [eq]
  | trans _ _ one two => exact two.trans one

theorem nativePipe {l s t} (pipe : PipeFrame l s) (edits : NativeStore s.external t.external) : PipeFrame l t := by
  have moved {a b : KernelData} (steps : NativeStore a b) : b={a with backing:=b.backing} := by
    induction steps with
    | same => rfl
    | write ptr val _ =>
      obtain ⟨back,eq⟩ := (KeptBytes.store _ ptr val).eq
      rw [eq]
    | trans _ _ first second => rw [second,first]
  exact BuildTokenizerSampler.pipeFrameBacking pipe (moved edits)

private theorem fireWalk {endAt n u} (walk : ShutdownWalk endAt n u)
    (stable : ∀ v {f opened st dl} tm, endAt v → v.cursor.store.openFiles.openFiles.get? f=some opened →
      opened.target=.timerfd st → st.timer=.armed dl → endAt (v.withStore (expiredKernel v.cursor.store f st dl tm)))
    {f opened st dl} (tm) (found : u.cursor.store.openFiles.openFiles.get? f=some opened)
    (target : opened.target=.timerfd st) (armed : st.timer=.armed dl) :
    ShutdownWalk endAt n (u.withStore (expiredKernel u.cursor.store f st dl tm)) := by
  induction walk with
  | stop hit => exact .stop (stable _ tm hit found target armed)
  | move pc loc go edit _ ih =>
    exact .move (pc.expired ..) loc (BuildTokenizerSampler.stepExpiredOfLocal loc go f st dl tm) (edit.expire ..)
      (ih ((nativeTables edit) ▸ found))

/-- A bounded native span preserves the exact timer history to its endpoint.
    The row frame and the site trace follow the same productive successor. -/
theorem messageSpanGameAlong {l n t u suffix} (R : KernelState → Prop)
    (keep : ∀ {s t : KernelState} {d}, R s → Engine.step P s d = .next t [] → R t)
    (span : Span n t u) (Q : KernelState → Prop)
    (written : ∀ {s z}, Q s → NativeStore s.external z.external → Q z)
    (expired : ∀ {s f opened st dl} tm, Q s → s.external.openFiles.openFiles.get? f=some opened →
      opened.target=.timerfd st → st.timer=.armed dl → Q {s with external:=expiredKernel s.external f st dl tm})
    (resume : ∀ {y : LinuxUserProofs.VM.State image}, Agrees instrs.lifting y →
      Running y l.tid (u.withStore y.machine.external) → TravelReady l y.machine → PipeFrame l y.machine →
      Q y.machine → TimersExpired u.cursor.store y.machine.external → R y.machine → TerminalGame l y (suffix+armedCount y.machine.external))
    {x : LinuxUserProofs.VM.State image} (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (ready : TravelReady l x.machine) (pipe : PipeFrame l x.machine) (q : Q x.machine) (r : R x.machine) :
    TerminalGame l x (n+suffix+armedCount x.machine.external) := by
  let E := fun v : Thread KernelData => v=u.withStore v.cursor.store ∧ TimersExpired u.cursor.store v.cursor.store
  have stable {v : Thread KernelData} {f opened st dl} (tm) (h : E v)
      (found : v.cursor.store.openFiles.openFiles.get? f=some opened) (target : opened.target=.timerfd st) (armed : st.timer=.armed dl) :
      E (v.withStore (expiredKernel v.cursor.store f st dl tm)) := by
    refine ⟨?_,h.2.appendExpiry tm found target armed⟩
    have eq := congrArg (fun th : Thread KernelData => th.withStore (expiredKernel v.cursor.store f st dl tm)) h.1
    exact eq
  have path := span.withTail (ShutdownWalk.stop (endAt:=E) (u:=u) ⟨by cases u; rfl,.refl _⟩)
  obtain ⟨k,le,walk⟩ := path
  suffices all : ∀ b j v (x : LinuxUserProofs.VM.State image), ShutdownWalk E j v → Agrees instrs.lifting x →
      Running x l.tid v → TravelReady l x.machine → PipeFrame l x.machine → Q x.machine → R x.machine →
      j+suffix+armedCount x.machine.external≤b → TerminalGame l x b by
    exact all _ _ _ _ walk ag run ready pipe q r (by omega)
  intro b
  induction b with
  | zero =>
      rintro j v y walk ay running vr pp held known bound
      obtain ⟨task,found,phase⟩ := running.user
      have memory := ((ay.tasks l.tid _ running.position).user found phase).2.2.2.2.2
      cases walk with
      | stop hit =>
        obtain ⟨eq,times⟩ := hit
        rw [memory] at eq times
        exact (resume ay (eq ▸ running) vr pp held times known).weaken (by omega)
      | move => omega
  | succ b ih =>
      rintro j v y walk ay running vr pp held known bound
      obtain ⟨task,found,phase⟩ := running.user
      have memory := ((ay.tasks l.tid _ running.position).user found phase).2.2.2.2.2
      cases walk with
      | stop hit =>
        obtain ⟨eq,times⟩ := hit
        rw [memory] at eq times
        exact (resume ay (eq ▸ running) vr pp held times known).weaken (by omega)
      | @move rest _ next pc loc step edit tail =>
        obtain ⟨_,enabled,_⟩ := instrs.run_step step ay running {}
        obtain ⟨addr,rip,lo,hi,clean,site⟩ := pc
        have quietAt {e} (hp : PendingPipe l y.machine e) : False := by
          obtain ⟨_,⟨task',found',sys⟩,_⟩ := hp
          cases Option.some.inj (found'.symm.trans found)
          rw [phase] at sys
          cases sys
        apply terminalGameTurn ay pp (fun hp => (quietAt hp).elim)
          (SiteState.running ay running rip site) (StateFacts.of_running ay running)
          vr.safe (advanceOfProductive (step_next enabled).1 rfl) (writerReject vr)
        intro d passive
        rcases ay.lone_running instrs running vr.only step d with rej | ⟨rfl,sched⟩ |
          ⟨i,z,rfl,go,rz,az,one,_⟩ | ⟨file,ans,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ | ⟨_,rfl,_⟩
        · exact .inl rej
        · exact .inr (.inl ⟨_,rfl,sched⟩)
        · obtain ⟨_,was,user⟩ := rz.user
          have after := ((az.tasks l.tid _ rz.position).user was user).2.2.2.2.2
          have stores : NativeStore y.machine.external z.machine.external := memory ▸ after ▸ edit
          obtain ⟨nextReady,count⟩ := vr.after stores one
          exact .inr (.inr ⟨z,go,shutdownObservedAt ay running rip lo hi clean i,Nat.le_of_eq count,
            ih _ _ _ tail az rz nextReady (nativePipe pp stores) (written held stores) (keep known (step_next go).1) (by rw [count];omega)⟩)
        · rcases ay.trigger_every file ans with rej | ⟨opened,st,dl,tm,hit,target,armed,go,spent⟩
          · exact .inl rej
          · have path := fireWalk (ShutdownWalk.move ⟨addr,rip,lo,hi,clean,site⟩ loc step edit tail)
                (fun _ => stable) tm (memory ▸ hit) target armed
            rw [memory] at path
            have travel : TravelReady l (expiredState y file st dl tm).machine :=
              ⟨BuildTokenizerSampler.safeAfterExpiry dl tm vr.safe hit target,vr.exit.expired,
                onlyTask_expiredKernel vr.only file st dl tm,vr.owner,vr.absent,vr.files⟩
            exact .inr (.inr ⟨_,go,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,by omega,
              ih _ _ _ path (ay.expired ..) (running.expired ..) travel (BuildTokenizerSampler.pipeFrameAfterExpiry dl tm pp hit target)
                (expired tm held hit target armed) (keep known (step_next go).1) (by omega)⟩)
        · exact .inl (step_reject.mpr (writerReject vr (d:=.reapExternal pid) rfl))
        · exact .inl (step_reject.mpr (writerReject vr (d:=.network id ev) rfl))
        · exact passive.elim

theorem messageSpanGame {l n t u suffix} (span : Span n t u) (Q : KernelState → Prop)
    (written : ∀ {s z}, Q s → NativeStore s.external z.external → Q z)
    (expired : ∀ {s f opened st dl} tm, Q s → s.external.openFiles.openFiles.get? f=some opened →
      opened.target=.timerfd st → st.timer=.armed dl → Q {s with external:=expiredKernel s.external f st dl tm})
    (resume : ∀ {y : LinuxUserProofs.VM.State image}, Agrees instrs.lifting y →
      Running y l.tid (u.withStore y.machine.external) → TravelReady l y.machine → PipeFrame l y.machine →
      Q y.machine → TimersExpired u.cursor.store y.machine.external → TerminalGame l y (suffix+armedCount y.machine.external))
    {x : LinuxUserProofs.VM.State image} (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (ready : TravelReady l x.machine) (pipe : PipeFrame l x.machine) (q : Q x.machine) :
    TerminalGame l x (n+suffix+armedCount x.machine.external) :=
  messageSpanGameAlong (fun _ => True) (fun _ _ => trivial) span Q written expired
    (fun a run ready pipes q times _ => resume a run ready pipes q times) ag run ready pipe q trivial

end ProvableZdr.Llama2c.RunState.Machine
