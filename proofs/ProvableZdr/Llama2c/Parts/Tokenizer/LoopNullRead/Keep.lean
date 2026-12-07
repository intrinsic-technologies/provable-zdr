import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Facts

/-! Every accepted decision from a walk state off its endpoint keeps
    `PhysicalFacts` and `KernelFacts`. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine

set_option maxRecDepth 16000

theorem NState.keepFacts {l : Launch} {c outer sp t₀ n acc x d y}
    (st : NState l.tid c outer sp t₀ n acc x) (notEnd : ¬ NAtEnd l.tid c outer sp t₀ acc x)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine) (kern : KernelFacts l x.machine)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    Calls.AllocatorReplies.PhysicalFacts l y.machine ∧ KernelFacts l y.machine ∧
      Memory.space y.machine.external = Memory.space x.machine.external := by
  cases d with
  | run input =>
    cases st with
    | @user x src t m acc ag run only facts shift tail active callers path =>
      have hend : ¬ NEnd l.tid c acc src :=
        fun e => notEnd ⟨src, t, ag, run, only, facts, shift, e, active, callers, path⟩
      have rel := running_relation ag run
      have locFull := cursor_local_for rel.boundary active.member active.reach
      have loc : ExpiryLocal code src.cursor.body := by obtain ⟨_, _, rfl⟩ := shift; exact locFull
      rcases fullStep ag run loc shift tail hend with ⟨v, nextFull⟩ |
          ⟨_, _, _, _, _, _, _, physical, siteOk⟩
      · obtain ⟨z', fired, run', ag'⟩ := instrs.run_step nextFull ag run input
        rw [go] at fired; cases fired
        have forms := freadWrites.cursor rel.boundary (freadClosure.certificateMember _ active.member)
        have physY := phys.instruction forms ag run ag' run' nextFull
        have storeEq := thread_step_store nextFull
        have pagesEq := threadNextPage nextFull
        rw [rel.store, (running_relation ag' run').store] at storeEq pagesEq
        exact ⟨physY, kernelFacts_backing kern storeEq pagesEq physY.apart, by rw [storeEq]; rfl⟩
      · obtain ⟨z', fired, _, phase, _, pend', _, _⟩ := ag.run_call instrs run physical siteOk input
        rw [go] at fired; cases fired
        obtain ⟨t', e', ft', pe', _⟩ := pend'.entry
        exact ⟨phys.phase run.current phase ⟨t', ft', .inr ⟨e', pe'⟩⟩,
          kernelFacts_phase kern run.current phase,
          congrArg (fun a : Option AddressSpace => a.getD {}) (phase.memory run.current).1⟩
    | pending _ _ call =>
      rcases call.pending.any call.agrees (.run input) with rej | ⟨bad, _⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
        first | contradiction | (rw [go] at rej; contradiction)
  | reply answers =>
    cases st with
    | user _ run =>
      obtain ⟨task, found, user⟩ := run.user
      rw [vm_reject (engine_reply_user answers run.current found user)] at go; contradiction
    | pending facts keeps call every tail held callers pc =>
      obtain ⟨z, machine, short⟩ := shortCall call
      rcases (every _ _ _ short).every answers with reject | ⟨back, tb, accepted, runs, only', _, _⟩
      · have bad := step_reject.mp reject
        rw [machine] at bad
        rw [vm_reject bad] at go; contradiction
      have more := tail _ _ _ _ _ _ short accepted runs
      have factsZ : CallFacts z.machine.external := machine ▸ facts
      have physZ : Calls.AllocatorReplies.PhysicalFacts l z.machine := by rw [machine]; exact phys
      have kernZ : KernelFacts l z.machine := by rw [machine]; exact kern
      obtain ⟨physB, kernB, spB⟩ :=
        nullReplyFacts short.agrees short.pending factsZ accepted runs only' more physZ kernZ
      have e1 := (step_next go).1
      have e2 := (step_next accepted).1
      rw [machine] at e2
      have same : y.machine = back.machine := (Step.Result.next.inj (e1.symm.trans e2)).1
      rw [same]; exact ⟨physB, kernB, by rw [spB, machine]⟩
  | trigger file answers =>
    rcases st.agrees.trigger_every file answers with rej | ⟨opened, state, dl, tm, found, target, armed, fired, _⟩
    · rw [rej] at go; contradiction
    rw [fired] at go; cases go
    let e : Expiration := ⟨file, state, dl, tm⟩
    have arm : e.armed x.machine.external := ⟨opened, found, target, armed⟩
    exact ⟨⟨e.safe phys.safe arm, pipeFrameAfterExpiry dl tm phys.pipe found target,
      ⟨phys.space.regions, phys.space.ordered,
        ⟨phys.space.allocated.files, phys.space.allocated.mapped⟩⟩, phys.apart⟩,
      e.kernel kern phys.safe arm,
      by have h := congrArg Memory.space (timers_rest (.expire tm found target armed (.refl _))); exact h⟩
  | schedule tid =>
    cases st with
    | user agX runX soloX =>
      obtain ⟨task, found, user⟩ := runX.user
      by_cases htid : tid = l.tid
      · subst htid
        have hsch : (linuxUserVM image instrs.knows).step x (.schedule l.tid) = .next x [] :=
          agX.schedule_current runX.current found (.inl user)
        rw [hsch] at go; cases go; exact ⟨phys, kern, rfl⟩
      · have absent : x.machine.external.task? tid = none := by
          cases hl : x.machine.external.task? tid with
          | none => rfl
          | some other => exact (htid (soloX _ _ hl)).elim
        rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | pending _ _ call =>
      rcases call.pending.any call.agrees (.schedule tid) with rej | ⟨_, same⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
        first | contradiction | (rw [rej] at go; contradiction) | (rw [go] at rej; contradiction) |
          (rw [same] at go; cases go; exact ⟨phys, kern, rfl⟩)
  | externalPipeEnd _ => exact (engine_externalPipeEnd_ne_next (step_next go).1).elim
  | network id ev =>
    rw [vm_reject (engine_network_absent id ev (st.facts.socketAbsent id))] at go; contradiction
  | reapExternal pid =>
    rw [vm_reject (engine_reap_noExternalZombie pid st.facts.zombies)] at go; contradiction
  | resume tid ans =>
    cases st with
    | user _ runX soloX =>
      obtain ⟨task, found, user⟩ := runX.user
      have rej := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) tid ans (by
        intro other got e wait blocked
        obtain rfl := soloX tid other got
        rw [found] at got; cases got; rw [user] at blocked; contradiction)
      rw [vm_reject rej] at go; contradiction
    | pending _ _ call =>
      rcases call.pending.any call.agrees (.resume tid ans) with rej | ⟨bad, _⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
        first | contradiction | (rw [rej] at go; contradiction) | (rw [go] at rej; contradiction)

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
