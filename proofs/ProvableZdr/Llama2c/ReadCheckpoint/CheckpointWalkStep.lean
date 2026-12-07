import ProvableZdr.Llama2c.Musl.Stdio.Interior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeNextPage
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety
import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry
import ProvableZdr.Llama2c.Main.StartupLegs.TaskKernel

/-! # Non-reply steps inside a ranked library call

Every decision other than a reply, taken inside a library call tracked by
`ScopedRank` over a registered closure whose blocks keep the file-page frame
(`BuildTokenizerSampler.ClosureWrites`), keeps `Safe`, `PipeFrame` and `KernelFacts`. Replies are
classified per call from the contract's trace (`CheckpointCallTrace`).
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointWalkStep

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Mallocng.ScratchDepth.Interior

/-- The three facts the checkpoint chain threads between calls. -/
def Facts (l : Launch) (s : KernelState) : Prop :=
  Spec.Llama2c.Safe l.initial s l.tid l.ports ∧ PipeFrame l s ∧ KernelFacts l s

private theorem kernelFactsBacking {l : Launch} {x y : KernelState}
    (before : KernelFacts l x)
    (store : y.external = { x.external with backing := y.external.backing })
    (nextPage : x.external.backing.nextPage ≤ y.external.backing.nextPage) :
    KernelFacts l y := by
  generalize y.external.backing = b at store nextPage
  cases y; dsimp only at store nextPage; subst store
  obtain ⟨t, p, hs, hge, hsig⟩ := before.staged
  exact ⟨⟨⟨before.noKvm.files, before.noKvm.vms⟩, before.noHandler, before.space, before.process,
     fun p hp => Nat.lt_of_lt_of_le (before.allocatedFiles p hp) nextPage,
     fun a p off loc => Nat.lt_of_lt_of_le (before.allocatedMappings a p off loc) nextPage,
     before.filesApart⟩,
    before.armedBound, before.timers, before.taskProcess, before.dataLimit,
    before.nofileLimit, before.fsContext, before.fileSystem, before.idsMapped,
    before.socketAbsent,
    ⟨t, p, ⟨hs.found, hs.group, hs.alone, hs.robust, hs.outsideInit, hs.children,
      hs.modeled, hs.external, hs.notifying, hs.zombies⟩, hge, hsig⟩,
    before.low, before.quiet⟩

private theorem zombies {l : Launch} {s : KernelState} (kf : KernelFacts l s) :
    NoExternalZombie s.external := by
  obtain ⟨_, _, hs, _, _⟩ := kf.staged
  exact hs.zombies

/-- A timer expiry keeps the facts. -/
theorem afterTrigger {l : Launch} {y z : State image} {f : OpenFileId} {a : List Syscalls.Answer}
    (ag : Agrees instrs.lifting y) (facts : Facts l y.machine)
    (go : (linuxUserVM image instrs.knows).step y (.trigger f a) = .next z []) :
    Facts l z.machine := by
  obtain ⟨safe, pipe, kf⟩ := facts
  rcases ag.trigger_every f a with rej | ⟨_, st, dl, tm, found, kind, armed, step, _⟩
  · rw [rej] at go; cases go
  rw [go] at step; cases step
  exact ⟨Llama2c.Main.BuildTokenizerSampler.safeAfterExpiry dl tm safe found kind,
    Llama2c.Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl tm pipe found kind,
    kernelAfterExpiry dl tm kf safe found kind armed⟩

/-- An ordinary instruction (including the final `RET`) of a closure member
    changes only the backing store, and keeps every file page. -/
theorem instructionStep {C : Closure} (writes : Llama2c.Main.BuildTokenizerSampler.ClosureWrites C.certificate)
    {l : Launch} {outer : List (Frame KernelData)} {y z : State image} {t u : Thread KernelData}
    {d : Decision}
    (loc : C.certificate.Location l.tid outer y)
    (ag : Agrees instrs.lifting y) (run : Running y l.tid t) (alone : OnlyTask y.machine l.tid)
    (inst : t.step image = .next u) (facts : Facts l y.machine)
    (go : (linuxUserVM image instrs.knows).step y d = .next z []) :
    Facts l z.machine := by
  obtain ⟨safe, pipe, kf⟩ := facts
  rcases ag.lone_running instrs run alone inst d with rej | ⟨rfl, sched⟩ |
    ⟨i, y', rfl, go', hr, ha, _, _⟩ | ⟨f, a, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨id, rfl, h⟩
  · rw [rej] at go; cases go
  · rw [sched] at go; cases go; exact ⟨safe, pipe, kf⟩
  · rw [go'] at go; cases go
    have store := thread_step_store inst
    have pages := Llama2c.Main.BuildTokenizerSampler.threadNextPage inst
    rw [(running_relation ag run).store, (running_relation ha hr).store] at store pages
    have kept := writes.run loc ag run ha hr inst kf.filesApart
    exact ⟨Llama2c.Main.BuildTokenizerSampler.safeBacking safe store kept.2.2,
      Llama2c.Main.BuildTokenizerSampler.pipeFrameBacking pipe store,
      kernelFactsBacking kf store (Nat.le_of_eq pages.symm)⟩
  · exact afterTrigger ag ⟨safe, pipe, kf⟩ go
  · rw [vm_reject (engine_reap_noExternalZombie pid (zombies kf))] at go; cases go
  · rw [vm_reject (engine_network_absent id ev (kf.socketAbsent id))] at go; cases go
  · exact (h z [] go).elim

/-- The `syscall` instruction parks the thread: only the task's phase changes. -/
theorem syscallStep {l : Launch} {y z : State image} {t : Thread KernelData} {d : Decision}
    {args : Values Value Reg.count} {mem : KernelData} {f : Sym} {F : Func KernelData}
    {site cont : Nat} {s : List (Frame KernelData)}
    (ag : Agrees instrs.lifting y) (run : Running y l.tid t) (alone : OnlyTask y.machine l.tid)
    (inst : t.step image = .kernel args mem (.block f site cont s))
    (sys : SysCall image f F site cont) (facts : Facts l y.machine)
    (go : (linuxUserVM image instrs.knows).step y d = .next z []) :
    Facts l z.machine := by
  obtain ⟨safe, pipe, kf⟩ := facts
  rcases ag.lone_call instrs run alone inst sys d with rej | ⟨rfl, sched⟩ |
    ⟨i, y', rfl, go', _, _, phase, regs, pending, _⟩ | ⟨f, a, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨id, rfl, h⟩
  · rw [rej] at go; cases go
  · rw [sched] at go; cases go; exact ⟨safe, pipe, kf⟩
  · rw [go'] at go; cases go
    have cur : y.machine.external.current = some l.tid := run.current
    have src := Calls.AllocatorReplies.PhysicalFacts.entry safe pipe kf.toKernelStore cur
    obtain ⟨task, e, found, ph, _⟩ := pending.entry
    have after_ := src.phase cur phase ⟨task, found, .inr ⟨e, ph⟩⟩
    exact ⟨after_.safe, after_.pipe, KernelFacts.phase kf cur phase⟩
  · exact afterTrigger ag ⟨safe, pipe, kf⟩ go
  · rw [vm_reject (engine_reap_noExternalZombie pid (zombies kf))] at go; cases go
  · rw [vm_reject (engine_network_absent id ev (kf.socketAbsent id))] at go; cases go
  · exact (h z [] go).elim

/-- Every non-reply decision accepted inside a ranked call over a closure with
    the file-page frame keeps the facts. At the final `RET` the return into
    `outer` must succeed, which the caller knows from its own resume. -/
theorem rankStep {C : Closure} (writes : Llama2c.Main.BuildTokenizerSampler.ClosureWrites C.certificate)
    {l : Launch} {ds : List Decision} {x : State image} {outer : List (Frame KernelData)}
    {S : CallsSpec false} {c : S.Ctx} {p : List Decision} {y z : State image} {d : Decision}
    {k : Nat} {acc : List (KernelState × Decision)}
    (walk : Walked C l ds x outer)
    (inside : AllocatorInterior l instrs ds x outer (ds ++ p) y)
    (rank : ScopedRank l S c outer k acc y)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (facts : Facts l y.machine)
    (retOk : ∀ {t out}, Running y l.tid t → ReturnThread image outer out t →
      ∃ v, Thread.ret image outer out = .next v)
    (notReply : ∀ a, d ≠ .reply a)
    (go : (linuxUserVM image instrs.knows).step y d = .next z []) :
    Facts l z.machine := by
  have loc : C.certificate.Location l.tid outer y := by
    obtain ⟨_, i, tid, outerEq, _, states⟩ := walk
    have h := WalkedState.location C (states inside).1
    rw [tid, outerEq] at h
    exact h
  cases rank with
  | running ag run alone suffix =>
    cases suffix with
    | stop endAt =>
      rcases endAt.returnOrStop with ⟨o, _, ret, _⟩ | ⟨_, rs, exit, _⟩
      · obtain ⟨v, pop⟩ := retOk run ret
        exact instructionStep writes loc ag run alone (ret.step.trans pop) facts go
      · exact (noExit _ rs exit).elim
    | step inst _ => exact instructionStep writes loc ag run alone inst facts go
    | call _ _ inst sys _ _ _ => exact syscallStep ag run alone inst sys facts go
  | pending _ call _ _ =>
    obtain ⟨safe, pipe, kf⟩ := facts
    rcases call.pending.any call.agrees d with rej | ⟨rfl, sched⟩ | ⟨a, rfl⟩ |
      ⟨f, a, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨id, rfl, h⟩
    · rw [rej] at go; cases go
    · rw [sched] at go; cases go; exact ⟨safe, pipe, kf⟩
    · exact (notReply a rfl).elim
    · exact afterTrigger call.agrees ⟨safe, pipe, kf⟩ go
    · rw [vm_reject (engine_reap_noExternalZombie pid (zombies kf))] at go; cases go
    · rw [vm_reject (engine_network_absent id ev (kf.socketAbsent id))] at go; cases go
    · exact (h z [] go).elim

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointWalkStep
