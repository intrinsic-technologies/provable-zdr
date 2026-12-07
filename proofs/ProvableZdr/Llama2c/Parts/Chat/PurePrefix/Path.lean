import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.Timer

namespace ProvableZdr.Llama2c.Parts.Chat
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt ScratchDepth.Interior

namespace PurePrefix

abbrev PureDecode := ∀ {l : Launch} {x : State Img.image} {u v : Thread KernelData},
  Agrees Img.instrs.lifting x → Running x l.tid u → LaunchState.Staged x.machine.external l.tid →
  Certificates.ChatCode.RegisteredExt.chatAllocMember u.fn → u.step Img.image = .next v → ChatDecode l x

/-- Record both ends of the current untimed instruction. The physical cursor
    runs the same instruction with the timer changes accumulated so far. -/
private structure Position (l : Launch) (ds : List Decision) (J : HeapState) (visits : Nat)
    (a b : Thread KernelData) (count : Nat) (q : List Decision) (z : State Img.image) : Prop where
  cursor : Cursor l ds J visits q z
  path : ∃ i left u v, i + (left + 1) = count ∧ StepsN Img.image i a u ∧
    u.step Img.image = .next v ∧ StepsN Img.image left v b ∧
    Running z l.tid (u.withStore z.machine.external) ∧ TimersExpired u.cursor.store z.machine.external

private theorem inspection (decode : PureDecode) {l : Launch} {z : State Img.image} {u v : Thread KernelData}
    (phys : Llama2c.ChatLoop.ChatPhysInv l z.machine)
    (ag : Agrees Img.instrs.lifting z)
    (run : Running z l.tid (u.withStore z.machine.external))
    (member : Certificates.ChatCode.RegisteredExt.chatAllocMember u.fn)
    (reach : Certificates.ChatCode.ReachExt.chatReach u.fn u.label)
    (stack : ChatStack u.stack) (ne : u.fn ≠ "main")
    (pc : ∀ {base s}, ThreadAt Img.instrs base u s → Llama2c.Main.BuildTokenizerSampler.MallocReach.ordinaryPC s.RIP = true)
    (fs : Ladder.FileSystemUnchanged {l.initial with external := u.cursor.store}
      {l.initial with external := v.cursor.store})
    (time : TimersExpired u.cursor.store z.machine.external)
    {m} (time' : TimersExpired v.cursor.store m)
    (step : (u.withStore z.machine.external).step Img.image = .next (v.withStore m)) :
    Inspection .pure l z := by
  have rel := running_relation ag run
  refine ⟨⟨fun {_} other => (run.thread_eq other) ▸ ⟨member, reach, stack⟩,
    pc ((ThreadAt.withStore _).mp rel.boundary), ?_⟩, ?_, ?_,
    decode ag run phys.kernel.staged member step, ?_, .inl ⟨_, run⟩, ?_⟩
  · intro out back
    exact ne (congrArg Thread.fn (run.thread_eq back))
  · intro e hp
    obtain ⟨_, ⟨t, found, phase⟩, _⟩ := hp
    obtain ⟨tk, hit, user⟩ := run.user
    cases Option.some.inj (hit.symm.trans found)
    rw [user] at phase
    cases phase
  · rintro e ⟨_, _, _, _, _, pending⟩
    cases run.position.symm.trans pending.position
  · intro y i w w' other moved go
    cases other.thread_eq run
    cases step.symm.trans moved
    obtain ⟨_, actual, after, agrees⟩ := Img.instrs.run_step step ag run i
    rw [go] at actual
    cases actual
    have eqm : m = y.machine.external := (running_relation agrees after).store
    exact fsUnchangedOfTimers time (eqm ▸ time') fs
  · intro th i y other _
    cases other.thread_eq run
    exact .next step

/-- Follow the counted untimed path through each physical decision. -/
theorem walk (decode : PureDecode) {l ds}
    (advance : Advance l ds)
    (pureLocal : ChatPureLocal) :
    PureTransport l ds := by
  intro J visits p x a b n cur run path annotations
  refine ⟨Position l ds J visits a b (n+1), ?_, ?_⟩
  · cases path with
    | succ first tail =>
      have mem := (running_relation cur.agrees run).store
      exact ⟨cur, 0, n, _, _, by omega, .zero _, first, tail,
        (LinuxUserProofs.VM.Thread.withStore_eq_self mem).symm ▸ run, mem ▸ .refl _⟩
  rintro q z ⟨cursor, i, left, u, v, lengthEq, before, first, rest, running, time⟩
  obtain ⟨member, reach, stack, ne, pc, fs⟩ := annotations (by omega : i < n+1) before first
  have boundary := (running_relation cursor.agrees running).boundary
  have pos := (ThreadAt.withStore _).mp boundary
  obtain ⟨frames, eqStack, callers⟩ := stack
  have loc : ExpiryLocal Img.code u.cursor.body := pureLocal (v := u.withStack frames) pos member reach eqStack callers
    (show StepsLe Img.image 0 (u.withStack frames) (u.withStack frames) from ⟨0, by omega, .zero _⟩)
  obtain ⟨m, timed, afterTime⟩ := stepTimers loc first time
  have label := inspection decode cursor.phys cursor.agrees running member reach
    ⟨frames, eqStack, callers⟩ ne pc fs time afterTime timed
  refine ⟨⟨cursor, label⟩, ?_⟩
  intro d y away go eff
  have next := advance cursor (label.source cursor.phys) away go eff
  rcases cursor.agrees.lone_running Img.instrs running cursor.phys.only timed d with
    reject | ⟨rfl, idle⟩ | ⟨inputs, z', rfl, actual, after, agrees, _⟩ |
    ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ | ⟨_, rfl, _⟩
  · rw [reject] at go
    contradiction
  · rw [idle] at go
    cases go
    exact .inl ⟨next, i, left, u, v, lengthEq, before, first, rest, running, time⟩
  · rw [go] at actual
    cases actual
    have eqm : m = y.machine.external := (running_relation agrees after).store
    subst m
    cases rest with
    | zero => exact .inr ⟨next, after, afterTime⟩
    | succ second tail =>
      exact .inl ⟨next, i+1, _, _, _, by omega, before.trans (.succ first (.zero _)),
        second, tail, after, afterTime⟩
  · rcases cursor.agrees.trigger_every file answers with rejected |
      ⟨opened, st, dl, tm, found, target, armed, fired, _⟩
    · rw [rejected] at go
      contradiction
    rw [fired] at go
    cases go
    exact .inl ⟨next, i, left, u, v, lengthEq, before, first, rest,
      running.expired file st dl tm, time.appendExpiry tm found target armed⟩
  · have bad := engine_reap_noExternalZombie (p := P) pid cursor.phys.noExternalZombie
    rw [(step_next go).1] at bad
    contradiction
  · have bad := engine_network_absent (p := P) id event (cursor.phys.kernel.socketAbsent id)
    rw [(step_next go).1] at bad
    contradiction
  · exact (externalPipeEnd_ne_next go).elim

end PurePrefix
end ProvableZdr.Llama2c.Parts.Chat
