import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatWalk
import ProvableZdr.Llama2c.MapWeights.ImmediateStore
import ProvableZdr.Llama2c.MapWeights.KilledGame

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

open Spec.Llama2c Llama2c.Main.Exit ProvableZdr.Llama2c.MapWeights.FaultExit

private theorem killedChatEvent {l : Launch} {pid : ProcessId} (owner : pid = l.tid.toProcessId) :
    ExitedAmong l.initial l.tid [.exit pid (.killed Signal.SIGSEGV true)] := by
  obtain ⟨program, choice, _, _, loaded⟩ := l.ok.loaded
  obtain ⟨interpreter, built⟩ := load_eq_build program input l.launch choice l.tid loaded
  obtain ⟨task, found, _, _, group, _⟩ := build_task program input l.launch choice l.tid interpreter
  rw [← built] at found
  refine ⟨task, _, [], found, .inr (.inr ⟨Signal.SIGSEGV, by decide, true, rfl⟩), by simp, ?_⟩
  simp only [List.nil_append, owner, group]

-- A trap-only step can start staged cleanup on an exhausted trace.
private theorem chatFaultRun {l : Launch} {x : State Img.image} {u}
    (phys : Parts.Chat.ChatPhysInv l x.machine) (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid u) (f : StoreFaultThread Img.instrs.knows Img.image l.tid u)
    {t es i} (accepted : Engine.step P x.machine (.run i) = .next t es)
    (valid : (Ladder.exitStatus? es).isSome = false) : SiteTrace l t := by
  have single := (ag.running run).1 ▸ f.alone
  obtain ⟨task, found, user⟩ := run.user
  obtain rfl := Option.some.inj (found.symm.trans single.found)
  have quiet := (phys.kernel.quiet _ _ single.found).signals
  by_cases clear : f.task.clearChildTid = 0
  · obtain ⟨_, go, _, _⟩ := immediateStore ag run f phys.safe user quiet clear i
    rw [(step_next go).1] at accepted
    cases accepted
    contradiction
  · obtain ⟨y, go, _, _, _, _, agree, _, staged⟩ := f.staged ag run clear i
    rw [(step_next go).1] at accepted
    cases accepted
    have origin : KillOrigin l x.machine f.task f.proc :=
      ⟨phys.safe, single, user, quiet, phys.kernel.socketAbsent,
        killedChatEvent (phys.kernel.taskProcess _ single.found)⟩
    exact (finishStaged origin agree staged (fun _ => False)).2

private theorem prefixStateAfter {s t : KernelState} {ds : List Decision} {d es}
    (ex : (Ladder.trace P s ds).ending = .exhausted)
    (go : Engine.step P (Ladder.trace P s ds).state d = .next t es)
    (valid : (Ladder.exitStatus? es).isSome = false) :
    (Ladder.trace P s (ds ++ [d])).state = t := by
  induction ds generalizing s with
  | nil => simp_all [Ladder.trace]
  | cons a ds ih =>
    simp only [List.cons_append, Ladder.trace] at *
    split at ex <;> try contradiction
    rename_i next events eqn
    split at ex <;> try contradiction
    rename_i h
    simp only [eqn, h] at *
    exact ih ex go

private theorem chatMove {l ds H p x d t es}
    (cut : CutState l .chat ds H) (here : Here Concrete.carry l .chat (atPrefix l ds))
    (walk : RowWalk l .chat (atPrefix l ds) Img.instrs (Parts.Chat.ChatWalkReach l ds))
    (inv : Parts.Chat.ChatWalkInv l ds H p x)
    (before : ¬ RowStop l .chat (atPrefix l ds) x.machine)
    (accepted : Engine.step P x.machine d = .next t es)
    (valid : (Ladder.exitStatus? es).isSome = false) :
    (∃ y, (linuxUserVM Img.image Img.instrs.knows).step x d = .next y []) ∨ SiteTrace l t := by
  have rej (h : Engine.step P x.machine d = .reject) : False := by
    rw [h] at accepted
    cases accepted
  by_cases ext : External d
  · rcases walk.externalStep inv.reach ext with bad | ⟨_, _, y, _, go, _⟩
    · exact (rej bad).elim
    · exact .inl ⟨y, go⟩
  obtain stop | ⟨_, _, _, _, rank⟩ := inv.progress
  · exact (before stop).elim
  cases rank with
  | pending _ call answers _ =>
    rcases call.pending.any call.agrees d with bad | ⟨rfl, go⟩ | ⟨a, rfl⟩ |
      ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact (rej (step_reject.mp bad)).elim
    · exact .inl ⟨_, go⟩
    · rcases (answers _ _ _ call).every a with bad | ⟨y, _, go, _⟩
      · exact (rej (step_reject.mp bad)).elim
      · exact .inl ⟨y, go⟩
    all_goals first | exact (ext trivial).elim | exact (engine_externalPipeEnd_ne_next accepted).elim
  | running ag run only suffix =>

    cases suffix with
    | step inst _ =>
      rcases ag.lone_running Img.instrs run only inst d with bad | ⟨rfl, go⟩ | ⟨_, y, rfl, go, _⟩ |
        ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact (rej (step_reject.mp bad)).elim
      · exact .inl ⟨_, go⟩
      · exact .inl ⟨y, go⟩
      all_goals first | exact (ext trivial).elim | exact (engine_externalPipeEnd_ne_next accepted).elim
    | call _ _ inst sys _ _ _ =>
      rcases ag.lone_call Img.instrs run only inst sys d with bad | ⟨rfl, go⟩ | ⟨_, y, rfl, go, _⟩ |
        ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact (rej (step_reject.mp bad)).elim
      · exact .inl ⟨_, go⟩
      · exact .inl ⟨y, go⟩
      all_goals first | exact (ext trivial).elim | exact (engine_externalPipeEnd_ne_next accepted).elim
    | stop endpoint =>
      rcases endpoint with (⟨f, out, rs, hf, last, st, fin, post, _⟩ | ⟨_, _, impossible, _⟩) |
        ⟨_, rs, fault, _⟩
      · have tag : out.tag = some ⟨64, Llama2c.Main.LegPlans.Site.chat.pc⟩ :=
          post.returned.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64, pc⟩ : Value))
            (chatEntryReturnWord cut here))
        have ret : ReturnThread Img.image mainCaller out _ := ⟨f, hf, last, st, fin⟩
        rcases ag.lone_running Img.instrs run only (ret.step.trans (Llama2c.Main.LegPlans.Site.chat.ret (outer := []) tag)) d with
          bad | ⟨rfl, go⟩ | ⟨_, y, rfl, go, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact (rej (step_reject.mp bad)).elim
        · exact .inl ⟨_, go⟩
        · exact .inl ⟨y, go⟩
        all_goals first | exact (ext trivial).elim | exact (engine_externalPipeEnd_ne_next accepted).elim
      · exact impossible.elim
      · obtain ⟨f⟩ := fault.2.1
        obtain ⟨task, found, user⟩ := run.user
        cases d with
        | run i => exact .inr (chatFaultRun inv.phys ag run f accepted valid)
        | reply a => exact (rej (engine_reply_user a run.current found user)).elim
        | schedule id =>
          by_cases same : id = l.tid
          · subst id
            exact .inl ⟨_, ag.schedule_current run.current found (.inl user)⟩
          · apply False.elim (rej (engine_schedule_absent ?_))
            cases h : x.machine.external.task? id with
            | none => rfl
            | some task => exact (same (only id task h)).elim
        | resume id a =>
          apply False.elim (rej (engine_resume_notBlocked id a ?_))
          intro u h _ _ blocked
          obtain rfl := only id u h
          cases Option.some.inj (found.symm.trans h)
          rw [user] at blocked
          cases blocked
        | _ => first | exact (ext trivial).elim | exact (engine_externalPipeEnd_ne_next accepted).elim

/-- The chat entry prefix is covered through chatBack. -/
theorem chatEntrySites :
  ∀ (l : Launch)
    (device : PipeDevice l)
    (ds : List Decision)
    (H : HeapState)
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (exhausted : (Ladder.trace Spec.P l.initial ds).ending = .exhausted)
    (calls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H)),
  (∀ {p x}, Parts.Chat.ChatWalkReach l ds p x → Parts.Chat.ChatWalkInv l ds H p x) →
  RowWalk l .chat (atPrefix l ds) Img.instrs (Parts.Chat.ChatWalkReach l ds) →
  SitesFrom l .chatBack ds := by
  intro l device ds H cut here exhausted calls strengthen walk
  have cover {p x} (reach : Parts.Chat.ChatWalkReach l ds p x) :
      SitesFrom l .chatBack (ds ++ p) := by
    intro tail
    induction tail generalizing p x with
    | nil =>
      intro _
      exact .inl (by simpa only [List.append_nil] using (strengthen reach).ledger.site)
    | cons d tail ih =>
      intro ex
      have inv := strengthen reach
      by_cases stop : RowStop l .chat (atPrefix l ds) x.machine
      · exact SitesFrom.boundary (inv.boundary stop) _ ex
      obtain ⟨t, es, go, valid⟩ := prefixSuccessor ex
      have afterEx : (Ladder.trace P l.initial (((ds ++ p) ++ [d]) ++ tail)).ending = .exhausted := by
        simpa only [List.append_assoc, List.singleton_append] using ex
      rcases chatMove cut here walk inv stop (inv.machine ▸ go) valid with ⟨y, moved⟩ | sites
      · have held : (rowFrame ds device walk).holds x := ⟨p, inv.exhausted, inv.machine, reach⟩
        have eff := ((rowFrame ds device walk).pipes held stop).effects (step_next moved).1
        have next := walk.step reach stop moved eff
        rcases ih next (by simpa only [List.append_assoc] using afterEx) with seen | ⟨front, rest, rfl, bd⟩
        · exact .inl (by simpa only [List.append_assoc, List.singleton_append] using seen)
        · exact .inr ⟨d :: front, rest, rfl, by simpa only [List.append_assoc, List.singleton_append] using bd⟩
      · have eqn : atPrefix l ((ds ++ p) ++ [d]) = t := prefixStateAfter inv.exhausted go valid
        exact .inl (by simpa only [List.append_assoc, List.singleton_append] using
          (eqn ▸ sites : SiteTrace l (atPrefix l ((ds ++ p) ++ [d]))).factAfter afterEx)
  obtain ⟨t, entered, _⟩ := enterChat here
  simpa only [List.append_nil] using cover (.start entered)

end ProvableZdr.Llama2c.Parts.Chat
