import ProvableZdr.Llama2c.Main.Cleanup.CloseMove

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer.Descriptor
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior Llama2c.RunState

private theorem userCases {l : Launch} {x t d} (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t)
    (only : OnlyTask x.machine l.tid) (passive : NoOutsidePipeActions d) (normal : ¬External d) :
    Engine.step Spec.P x.machine d=.reject ∨
    (d=.schedule l.tid ∧ (linuxUserVM Img.image Img.instrs.knows).step x d=.next x []) ∨ ∃ i, d=.run i := by
  obtain ⟨task,found,user⟩ := run.user
  cases d with
  | run i => exact .inr (.inr ⟨i,rfl⟩)
  | schedule u =>
    by_cases same : u=l.tid
    · subst u; exact .inr (.inl ⟨rfl,ag.schedule_current run.current found (.inl user)⟩)
    · apply Or.inl; apply engine_schedule_absent
      cases lookup : x.machine.external.task? u with
      | none => rfl
      | some k => exact (same (only _ _ lookup)).elim
  | reply a => exact .inl (engine_reply_user a run.current found user)
  | resume u a =>
    apply Or.inl; apply engine_resume_notBlocked
    intro k lookup e wait blocked
    obtain rfl := only u k lookup
    rw [found] at lookup; cases lookup; rw [user] at blocked; contradiction
  | externalPipeEnd _ => exact passive.elim
  | _ => exact (normal trivial).elim

private theorem pendingCases {l c n x d} (game : Pending l c n x) (passive : NoOutsidePipeActions d)
    (normal : ¬External d) :
    Engine.step Spec.P x.machine d=.reject ∨
    (d=.schedule l.tid ∧ (linuxUserVM Img.image Img.instrs.knows).step x d=.next x []) ∨ ∃ a, d=.reply a := by
  cases game with
  | atCall _ _ call _ _ _ _ =>
    rcases call.pending.any call.agrees d with rej|sched|reply|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
    · exact .inl (step_reject.mp rej)
    · exact .inr (.inl sched)
    · exact .inr (.inr reply)
    all_goals first | exact (normal trivial).elim | exact passive.elim

/-- Replay close's native game on the physical VM until the RET to
    free_transformer. Each accepted timer keeps the same remaining rank. -/
theorem sectionSpan {l c from_ outer reserve} (input : Close.ModelCall l c) (link : c.ret=Free.Action.fd.pc)
    (finish : Finish l c from_ outer reserve) :
    ReleaseSpan l .freeTransformer outer reserve (Active l c from_) where
  state := fun h => h.1.state
  sites := fun h => (h.2.away.facts h.1.state).2
  facts := by
    rintro _ _ _ ⟨_,phase⟩
    cases phase with
    | user ag run _ _ _ _ => exact StateFacts.of_running ag run
    | pending _ p =>
      obtain ⟨_, sent, _⟩ := p.info input
      cases p with
      | atCall _ _ call _ _ _ _ =>
        obtain ⟨num, arg⟩ := Close.packetRegisters sent call.pending
        refine StateFacts.of_pendingCall_other call.pending (by rw [num]; decide)
          (CallArgsOk.of_argsOk ?_ (by rw [num]; decide))
        have fd : (Musl.closeArguments c.args).arg1 = 3 := by
          change BitVec.signExtend 64 ((word c.args 7).setWidth 32) = 3
          rw [input.fd]; decide
        rw [num, arg, show Syscalls.Files.Close.number.toNat = 3 from rfl]
        simp [Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open,
          Spec.Llama2c.SYS_close, Spec.Llama2c.fdIn, fd]
  safe := fun h => h.1.memory.safe
  pipe := fun h => h.1.memory.pipe
  quiet := fun h => h.2.quiet input
  advance := by
    rintro now x n ⟨span,phase⟩
    cases phase with
    | user ag run one shift member native =>
      obtain ⟨_,go,_⟩ := userMove link finish span ag run one shift member native {}
      exact advanceOfProductive (step_next go).1 rfl
    | pending _ game =>
      obtain ⟨_,_,_,go⟩ := game.info input
      exact advanceOfProductive go rfl
  ordinary := by
    rintro now x n ⟨span,phase⟩ d passive normal
    have sched {k} (h : Phase l c x k) (go : (linuxUserVM Img.image Img.instrs.knows).step x (.schedule l.tid)=.next x []) :
        Active l c from_ (now++[.schedule l.tid]) x k :=
      ⟨span.append (h.away.facts span.state).1 go span.memory span.sockets span.zombies (Nat.le_refl _),h⟩
    cases phase with
    | user ag run one shift member native =>
      rcases userCases ag run one passive normal with rejected|⟨rfl,go⟩|⟨i,rfl⟩
      · exact .inl rejected
      · exact .inr ⟨x,go,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,Nat.le_refl _,
          .inl ⟨_,sched (.user ag run one shift member native) go,by simp [Ladder.productive]⟩⟩
      obtain ⟨y,go,obs,count,more⟩ := userMove link finish span ag run one shift member native i
      refine .inr ⟨y,go,obs,count,?_⟩
      rcases more with ⟨j,h,small⟩|done_
      · exact .inl ⟨j,h,by simpa only [show Ladder.productive [.run i]=1 from rfl] using Nat.add_le_add_right small 1⟩
      · exact .inr ⟨done_,by simp [Ladder.productive]⟩
    | pending pc game =>
      rcases pendingCases game passive normal with rejected|⟨rfl,go⟩|⟨a,rfl⟩
      · exact .inl rejected
      · exact .inr ⟨x,go,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,Nat.le_refl _,
          .inl ⟨_,sched (.pending pc game) go,by simp [Ladder.productive]⟩⟩
      rcases game.reply input span (Phase.away (.pending pc game)) a with rejected|⟨y,t,acc,go,obs,count,h,agree,r,one,member,native⟩
      · exact .inl rejected
      · exact .inr ⟨y,go,obs,count,.inl ⟨_,⟨h,.user agree r one (.start t) member native⟩,Nat.le_refl _⟩⟩
  environment := by
    rintro now x n d ⟨span,phase⟩ ext
    cases d with
    | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid span.zombies)
    | network id ev => exact .inl (engine_network_absent id ev (span.sockets id))
    | trigger file answers =>
      rcases phase.agree.trigger_every file answers with reject|⟨timer,st,dl,tm,found,kind,armed,go,spent⟩
      · exact .inl (step_reject.mp reject)
      let z := expiredState x file st dl tm
      have physical : Calls.AllocatorReplies.PhysicalFacts l z.machine :=
        ⟨BuildTokenizerSampler.safeAfterExpiry dl tm span.memory.safe found kind,BuildTokenizerSampler.pipeFrameAfterExpiry dl tm span.memory.pipe found kind,
         ⟨span.memory.space.regions,span.memory.space.ordered,⟨span.memory.space.allocated.files,span.memory.space.allocated.mapped⟩⟩,
         span.memory.apart⟩
      have smaller : armedCount z.machine.external<armedCount x.machine.external := Nat.le_of_eq spent
      have h := span.append (phase.away.facts span.state).1 go physical span.sockets span.zombies (Nat.le_of_lt smaller)
      exact .inr ⟨file,answers,z,rfl,go,⟨h,phase.expire found kind armed⟩,smaller⟩
    | _ => contradiction

end ProvableZdr.Llama2c.Main.Cleanup.Transformer.Descriptor
