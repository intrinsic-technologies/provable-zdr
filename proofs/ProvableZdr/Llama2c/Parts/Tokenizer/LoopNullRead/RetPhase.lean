import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Keep

/-! The call's RET as a timer-aware game.

At the walk's returning endpoint the physical thread is a timer shift of one
thread `R` whose next instruction is the RET. Expiries keep it there; the RET
itself hands over to the caller's continuation with the shifted successor. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine

set_option maxRecDepth 16000

/-- A state at a timer shift of `R`, inside the closure. -/
structure RetAt (l : Launch) (dsY : List Decision) (R : Thread KernelData) (q : List Decision)
    (x : State image) (u : Thread KernelData) : Prop where
  ag : Agrees instrs.lifting x
  run : Running x l.tid u
  only : OnlyTask x.machine l.tid
  phys : Calls.AllocatorReplies.PhysicalFacts l x.machine
  kern : KernelFacts l x.machine
  shift : Shifted R u
  mem : FL.member u.fn
  reach : FL.reach u.fn u.label
  pre : dsY <+: q
  noEntry : OrdinaryTravel.NoEntry l dsY q
  ex : (Ladder.trace P l.initial q).ending = .exhausted
  at_ : atPrefix l q = x.machine

namespace RetAt
variable {l : Launch} {dsY : List Decision} {R : Thread KernelData} {q : List Decision}
  {x : State image} {u : Thread KernelData}

theorem sites (h : RetAt l dsY R q x u) : SiteFacts l q := by
  apply MallocReach.ordinarySites
  rw [h.at_]
  exact freadCert.runningPC h.ag h.run (freadClosure.certificateMember _ h.mem)

theorem notEntry (h : RetAt l dsY R q x u) : ¬ OrdinaryTravel.HeapEntry l q := by
  rintro ⟨pc, n', atPc, req⟩
  have ripEq : (Machine.ThreadContext.capture (atPrefix l q)).RIP = pc := atPc.rip
  have pcOk := freadCert.runningPC h.ag h.run (freadClosure.certificateMember _ h.mem)
  rw [← h.at_, ripEq] at pcOk
  have hne := freadClosure_excludesHeap _ pc pcOk
  unfold publicRequest at req
  simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte] at req
  exact nomatch req

theorem extend (h : RetAt l dsY R q x u) {d : Decision} (same : Engine.step P x.machine d = .next x.machine []) :
    RetAt l dsY R (q ++ [d]) x u := by
  have same' : Engine.step P (atPrefix l q) d = .next x.machine [] := by rw [h.at_]; exact same
  have path := rowPrefixNext h.ex same'
  exact ⟨h.ag, h.run, h.only, h.phys, h.kern, h.shift, h.mem, h.reach, h.pre.trans ⟨_, rfl⟩,
    noEntry_snoc h.noEntry h.notEntry, path.1, path.2⟩

theorem trigger (h : RetAt l dsY R q x u) {file answers y}
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) :
    ∃ u', RetAt l dsY R (q ++ [.trigger file answers]) y u' ∧
      armedCount y.machine.external < armedCount x.machine.external := by
  have path := rowPrefixNext h.ex (h.at_.symm ▸ (step_next go).1)
  rcases h.ag.trigger_every file answers with reject | ⟨opened, st, dl, tm, found, target, armed, next, spent⟩
  · rw [reject] at go; contradiction
  rw [next] at go; cases go
  have store : u.cursor.store = x.machine.external := (running_relation h.ag h.run).store
  have run' := h.run.expired file st dl tm
  rw [← store] at run'
  let e : Expiration := ⟨file, st, dl, tm⟩
  have arm : e.armed x.machine.external := ⟨opened, found, target, armed⟩
  refine ⟨_, ⟨h.ag.expired file st dl tm, run', onlyTask_expiredKernel h.only file st dl tm,
    ⟨e.safe h.phys.safe arm, pipeFrameAfterExpiry dl tm h.phys.pipe found target,
      ⟨h.phys.space.regions, h.phys.space.ordered,
        ⟨h.phys.space.allocated.files, h.phys.space.allocated.mapped⟩⟩, h.phys.apart⟩,
    e.kernel h.kern h.phys.safe arm,
    h.shift.afterTimer tm (store.symm ▸ found) target armed, h.mem, h.reach,
    h.pre.trans ⟨_, rfl⟩, noEntry_snoc h.noEntry h.notEntry, path.1, path.2⟩, ?_⟩
  omega

end RetAt

/-- What the caller does after the RET. -/
def RetCont (l : Launch) (dest : Cut) (stop : KernelState → Prop) (b : Nat) (dsY : List Decision)
    (R w : Thread KernelData) : Prop :=
  ∀ {q y z u v i}, RetAt l dsY R q y u → u.step image = .next v → Shifted w v →
    (linuxUserVM image instrs.knows).step y (.run i) = .next z [] →
    Agrees instrs.lifting z → Running z l.tid v → OnlyTask z.machine l.tid →
    Calls.AllocatorReplies.PhysicalFacts l z.machine → KernelFacts l z.machine →
    (Ladder.trace P l.initial (q ++ [.run i])).ending = .exhausted →
    atPrefix l (q ++ [.run i]) = z.machine → dsY <+: q ++ [.run i] →
    OrdinaryTravel.NoEntry l dsY (q ++ [.run i]) →
    IndexedToCut l dest stop (q ++ [.run i]) z.machine b

private theorem retRun {l : Launch} {dsY R w q x u i z}
    (Rnext : R.step image = .next w) (locR : ExpiryLocal code R.cursor.body)
    (h : RetAt l dsY R q x u)
    (go : (linuxUserVM image instrs.knows).step x (.run i) = .next z []) :
    ∃ v, u.step image = .next v ∧ Shifted w v ∧ Agrees instrs.lifting z ∧ Running z l.tid v ∧
      OnlyTask z.machine l.tid ∧ Calls.AllocatorReplies.PhysicalFacts l z.machine ∧ KernelFacts l z.machine := by
  obtain ⟨v, step, shift'⟩ := h.shift.next locR Rnext
  obtain ⟨z', fired, run', ag'⟩ := instrs.run_step step h.ag h.run i
  rw [go] at fired; cases fired
  have rel := running_relation h.ag h.run
  have forms := freadWrites.cursor rel.boundary (freadClosure.certificateMember _ h.mem)
  have physZ := h.phys.instruction forms h.ag h.run ag' run' step
  have storeEq := thread_step_store step
  have pagesEq := threadNextPage step
  rw [rel.store, (running_relation ag' run').store] at storeEq pagesEq
  have alone : OnlyTask z.machine l.tid := by
    rcases h.ag.lone_running instrs h.run h.only step (.run i) with reject | ⟨bad, _⟩ |
      ⟨_, z'', eqn, step', _, _, solo, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
    · rw [go] at reject; contradiction
    · cases bad
    · cases eqn; rw [go] at step'; cases step'; exact solo
    all_goals cases bad
  exact ⟨v, step, shift', ag', run', alone, physZ, kernelFacts_backing h.kern storeEq pagesEq physZ.apart⟩

private theorem retGame {l : Launch} {dest : Cut} {stop : KernelState → Prop} {b : Nat} {dsY R w}
    (Rnext : R.step image = .next w) (locR : ExpiryLocal code R.cursor.body)
    (cont : RetCont l dest stop b dsY R w)
    {cost q x u} (h : RetAt l dsY R q x u) (eqn : cost = armedCount x.machine.external) :
    ToCut l stop x.machine (b + 1 + cost) := by
  induction cost using Nat.strongRecOn generalizing q x u with
  | ind cost ih =>
    obtain ⟨v, step, shift'⟩ := h.shift.next locR Rnext
    obtain ⟨_, enabled, _⟩ := instrs.run_step step h.ag h.run {}
    have advance : Advance x.machine := advanceOfProductive (step_next enabled).1 rfl
    rw [show b + 1 + cost = (b + cost) + 1 by omega]
    apply ToCut.turn h.phys.safe advance (facts := StateFacts.of_running h.ag h.run)
    intro d passive
    rcases h.ag.lone_running instrs h.run h.only step d with reject | ⟨rfl, sched⟩ |
      ⟨i, z, rfl, go, _, _, _, _⟩ | ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ |
      ⟨_, rfl, _⟩
    · exact .inl (.inl (step_reject.mp reject))
    · exact .inl (.inr ⟨_, rfl, (step_next sched).1⟩)
    · obtain ⟨v', step', shiftV, agZ, runZ, onlyZ, physZ, kernZ⟩ := retRun Rnext locR h go
      have path := rowPrefixNext h.ex (h.at_.symm ▸ (step_next go).1)
      refine .inr ⟨_, (step_next go).1,
        stepObserved h.ag h.run h.mem h.reach (by rw [step']; intro bad; cases bad), ?_⟩
      exact (cont h step' shiftV go agZ runZ onlyZ physZ kernZ path.1 path.2 (h.pre.trans ⟨_, rfl⟩)
        (noEntry_snoc h.noEntry h.notEntry)).game.weaken (by omega)
    · rcases h.ag.trigger_every file answers with bad | ⟨_, _, _, _, _, _, _, go, _⟩
      · exact .inl (.inl (step_reject.mp bad))
      obtain ⟨u', h', less⟩ := h.trigger go
      exact .inr ⟨_, (step_next go).1, ⟨by simp [Composition.callAt], by simp [Composition.decodeAt]⟩,
        (ih _ (by omega) h' rfl).weaken (by omega)⟩
    · obtain ⟨_, _, one, _, _⟩ := h.kern.staged
      exact .inl (.inl (engine_reap_noExternalZombie pid one.zombies))
    · exact .inl (.inl (engine_network_absent id event (h.kern.socketAbsent id)))
    · exact passive.elim

private theorem retCover {l : Launch} {dest : Cut} {stop : KernelState → Prop} {b : Nat} {dsY R w}
    (Rnext : R.step image = .next w) (locR : ExpiryLocal code R.cursor.body)
    (cont : RetCont l dest stop b dsY R w)
    {q x u} (h : RetAt l dsY R q x u) : SitesFrom l dest q := by
  intro tail
  induction tail generalizing q x u with
  | nil => intro _; exact .inl (by simpa only [List.append_nil] using h.sites)
  | cons d tail ih =>
    intro exhausted
    have rest : (Ladder.trace P l.initial ((q ++ [d]) ++ tail)).ending = .exhausted := by
      simpa only [List.append_assoc, List.singleton_append] using exhausted
    have rejected (rej : Engine.step P x.machine d = .reject) : False := by
      obtain ⟨_, _, accepted, _⟩ := prefixSuccessor exhausted
      rw [h.at_, rej] at accepted
      cases accepted
    obtain ⟨v, step, _⟩ := h.shift.next locR Rnext
    have covered : SiteFacts l ((q ++ [d]) ++ tail) ∨ ∃ front more, tail = front ++ more ∧
        SiteBoundary l dest ((q ++ [d]) ++ front) := by
      rcases h.ag.lone_running instrs h.run h.only step d with reject | ⟨rfl, sched⟩ |
        ⟨i, z, rfl, go, _, _, _, _⟩ | ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ |
        ⟨_, rfl, _⟩
      · exact (rejected (step_reject.mp reject)).elim
      · exact ih (h.extend (step_next sched).1) rest
      · obtain ⟨v', step', shiftV, agZ, runZ, onlyZ, physZ, kernZ⟩ := retRun Rnext locR h go
        have path := rowPrefixNext h.ex (h.at_.symm ▸ (step_next go).1)
        exact (cont h step' shiftV go agZ runZ onlyZ physZ kernZ path.1 path.2 (h.pre.trans ⟨_, rfl⟩)
          (noEntry_snoc h.noEntry h.notEntry)).sites tail rest
      · rcases h.ag.trigger_every file answers with bad | ⟨_, _, _, _, _, _, _, go, _⟩
        · exact (rejected (step_reject.mp bad)).elim
        obtain ⟨u', h', _⟩ := h.trigger go
        exact ih h' rest
      · obtain ⟨_, _, one, _, _⟩ := h.kern.staged
        exact (rejected (engine_reap_noExternalZombie pid one.zombies)).elim
      · exact (rejected (engine_network_absent id event (h.kern.socketAbsent id))).elim
      · -- An outside pipe-end action never goes on, so it ends no exhausted trace.
        obtain ⟨_, _, accepted, _⟩ := prefixSuccessor exhausted
        rw [h.at_] at accepted
        exact (engine_externalPipeEnd_ne_next accepted).elim
    rcases covered with facts | ⟨front, more, rfl, boundary⟩
    · exact .inl (by simpa only [List.append_assoc, List.singleton_append] using facts)
    · exact .inr ⟨d :: front, more, rfl, by simpa only [List.append_assoc, List.singleton_append] using boundary⟩

/-- The RET's indexed continuation. -/
theorem retToCut {l : Launch} {dest : Cut} {stop : KernelState → Prop} {b : Nat} {dsY R w}
    (Rnext : R.step image = .next w) (locR : ExpiryLocal code R.cursor.body)
    (cont : RetCont l dest stop b dsY R w)
    {q x u} (h : RetAt l dsY R q x u) :
    IndexedToCut l dest stop q x.machine (b + 1 + armedCount x.machine.external) :=
  ⟨retGame Rnext locR cont h rfl, retCover Rnext locR cont h⟩

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
