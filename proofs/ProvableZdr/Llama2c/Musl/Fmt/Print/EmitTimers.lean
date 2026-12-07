import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitContract
import ProvableZdr.Llama2c.Musl.Stdio.TimerFrame

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

/-- The linked emitting core at its physical RET. The functional formatter
    evidence names the store produced by its final native instructions.
    The finite timer history connects that store to the actual return. -/
def emitSpecWithTimers (state : KernelState) (owner : Tid) (s : FileSink) (writer : CallsSpec true)
    (t : PrintTemplate) : CallsSpec true :=
  { emitSpec s writer t with
    pre := fun a v m => a.caller.Holds v m ∧ EmitEntry t a ∧
      (∀ k, a.result k → ReachableTimersQuiet {state with external:=k} owner)
    post := fun a out rs => ∃ k, TimersExpired k out.store ∧ EmitEnd a.caller (a.bytes t).length out ∧
      a.result k ∧ ReachableTimersQuiet {state with external:=out.store} owner ∧
      (clearFile a.file k → FileFormatResult s t a.values a.file a.caller {out with store:=k}) ∧
      ReturnTrace s writer a.file (a.items.flatMap Item.chunks) {out with store:=k} rs }

/-- Explicit-budget version of `emitContractWithTimers`: given a concrete
    `__fwritex` budget `direct` at `limit`, exports the closed-form
    `replayCost limit (max direct (49 + (direct + 8))) limit` without
    existential `Classical.choose`. -/
theorem emitBudgetWithTimers (state : KernelState) (owner : Tid) (aligned : AlignedRead) (s : FileSink)
    (t : PrintTemplate) {writer : CallsSpec true} {limit direct : Nat}
    (wd : CallsBudgetAt image "__fwritex" writer limit direct) :
    CallsBudgetAt image "printf_core" (emitSpecWithTimers state owner s writer t) limit
      (replayCost limit (max direct (49+(direct+(7+1)))) limit) := by
  have wp := padBudget s wd
  let pad := 49+(direct+(7+1))
  intro a v m size pre stack
  change EmitContext s writer at a
  obtain ⟨⟨rfl,rfl⟩,entry,quiet⟩ := pre
  change a.writes.limit+(24+itemCost a.items)+(a.items.flatMap Item.chunks).length≤limit at size
  have writers : ∀ k : WriteAction, CallsBudgetAt image k.name (k.spec s writer) a.writes.limit (max direct pad) := by
    intro k
    cases k with
    | direct => exact budgetAdjust wd (by omega) (Nat.le_max_left ..)
    | padZero => exact budgetAdjust wp (by omega) (Nat.le_max_right ..)
  have ent : Thread.enterFn image "printf_core" a.caller.args a.caller.mem stack =
      some (coreAt 0 Fn.printf_core.b0 a.caller.args a.caller.mem stack) := by
    rw [Thread.enterFn_of_func lookupCore]; rfl
  refine ⟨_,ent,?_⟩
  intro K L tid current only α obs acc
  have program := emitProgram aligned entry
  apply CallsSegment.mono (n:=replayCost (24+itemCost a.items) (max direct pad) (a.items.flatMap Item.chunks).length) _
    (replayBound (by omega) (by omega))
  apply program.replayAtReturn writers (show CallsTaskEntry a.caller.mem tid from ⟨current,only⟩) stack
  · intro o log done_ effect trace u m elapsed ret
    apply CallsEnd.of_returnThread ret _ rfl
    refine ⟨o.store,elapsed,done_.1,done_.2,?_,fun clear => ⟨done_.1.1,?_,done_.1.2.1⟩,trace⟩
    · exact Stdio.expiredReachableTimers (s:={state with external:=o.store}) elapsed (quiet o.store done_.2)
    · change s.Emits a.file (a.bytes t) a.caller.mem o.store
      rw [←entry.output]; exact (effect clear).2
  · intro kind ctx d bs prior u log trail carries admitted stopped past
    exact .inl (.inr ⟨stopped,prior++log,⟨kind,ctx,d,bs,prior,log,trail,carries,admitted,past,rfl⟩,rfl⟩)
  · intro kind ctx d bs prior u log trail carries admitted broken past
    exact .inr ⟨by cases kind <;> exact broken,prior++log,⟨kind,ctx,d,bs,prior,log,trail,carries,admitted,past,rfl⟩,rfl⟩

theorem emitContractWithTimers (state : KernelState) (owner : Tid) (aligned : AlignedRead) (s : FileSink) (t : PrintTemplate) {writer : CallsSpec true}
    (run : SatisfiesCalls image "__fwritex" writer) : SatisfiesCalls image "printf_core" (emitSpecWithTimers state owner s writer t) := by
  intro limit
  obtain ⟨direct,wd⟩ := run limit
  exact ⟨_, emitBudgetWithTimers state owner aligned s t wd⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
