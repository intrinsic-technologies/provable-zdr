import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitTimers
import ProvableZdr.Llama2c.Musl.Fmt.Print.Suppressed

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio Stdio.Formats

structure SuppressedReturn (state : KernelState) (owner : Tid) (t : StdoutFormat)
    (c : Call) (o : Output) (rs : Transcript) : Prop where
  returned : c.Returns o
  direction : o.values[22]=c.args[22]
  value : word o.values 0=(match t with | .assistant => 11 | .piece .. => 0xffffffff)
  empty : rs=[]
  writes : ∃ m, SuppressedFrame c m ∧ TimersExpired m o.store
  quiet : ReachableTimersQuiet {state with external:=o.store} owner

private theorem quietOfWrites {state : KernelState} {owner k m W} (frame : KeptBytes k m W)
    (before : ReachableTimersQuiet {state with external:=k} owner) :
    ReachableTimersQuiet {state with external:=m} owner := by
  obtain ⟨_,eq⟩ := frame.eq
  rw [eq]; exact before

/-- Both native stdout paths for the assistant label and the sole %s
    conversion. A sticky FILE error skips the writer and preserves its footprint. -/
def stdoutSpecWithTimers (state : KernelState) (owner : Tid) (s : FileSink) (writer : CallsSpec true)
    (t : StdoutFormat) : CallsSpec true :=
  { emitSpecWithTimers state owner s writer t.template with
    pre := fun a v m => a.caller.Holds v m ∧ a.file=stdout ∧ a.operands=t.operands ∧
      ((EmitEntry t.template a ∧ ∀ k, a.result k → ReachableTimersQuiet {state with external:=k} owner) ∨
        (SuppressedEntry t a.caller ∧ ReachableTimersQuiet {state with external:=m} owner))
    post := fun a o rs => (emitSpecWithTimers state owner s writer t.template).post a o rs ∨
      SuppressedEntry t a.caller ∧ SuppressedReturn state owner t a.caller o rs }

/-- Explicit-budget version of `stdoutContractWithTimers`, returning the closed-form
    `max (replayCost limit (max direct (49 + (direct + 8))) limit) 900` bound. -/
theorem stdoutBudgetWithTimers (state : KernelState) (owner : Tid) (aligned : AlignedRead)
    (s : FileSink) {writer : CallsSpec true} {limit direct : Nat}
    (wd : CallsBudgetAt image "__fwritex" writer limit direct) (t : StdoutFormat) :
    CallsBudgetAt image "printf_core" (stdoutSpecWithTimers state owner s writer t) limit
      (max (replayCost limit (max direct (49+(direct+(7+1)))) limit) 900) := by
  let b := replayCost limit (max direct (49+(direct+(7+1)))) limit
  have core := emitBudgetWithTimers state owner aligned s t.template wd
  intro a v m size pre stack
  obtain ⟨⟨rfl,rfl⟩,_,_,ordinary|sticky⟩ := pre
  · obtain ⟨u,entered,segment⟩ := core a _ _ size ⟨⟨rfl,rfl⟩,ordinary⟩ stack
    refine ⟨u,entered,?_⟩
    intro K L tid current only α obs acc
    apply CallsSegment.mono _ (Nat.le_max_left b 900)
    apply Calls.mapEnd (segment K L tid current only α obs acc)
    intro accumulated z endpoint
    rcases endpoint with ((⟨F,o,rs,found,last,frames,out,post,log⟩|⟨stopped,rs,exit_,log⟩)|⟨fault,rs,fault_,log⟩)
    · exact CallsEnd.of_returnThread ⟨F,found,last,frames,out⟩ (.inl post) log
    · exact .inl (.inr ⟨stopped,rs,exit_,log⟩)
    · exact .inr ⟨fault,rs,fault_,log⟩
  · obtain ⟨bad,quiet⟩ := sticky
    obtain ⟨o,path,ret,df,foot,value⟩ := suppressedFrame bad
    have atEnd : ReachableTimersQuiet {state with external:=o.store} owner := by
      obtain ⟨k,first,eq|last⟩ := foot
      · rw [eq]; exact quietOfWrites first quiet
      · exact quietOfWrites last (quietOfWrites first quiet)
    have ent : Thread.enterFn image "printf_core" a.caller.args a.caller.mem stack =
        some (coreAt 0 Fn.printf_core.b0 a.caller.args a.caller.mem stack) := by
      rw [Thread.enterFn_of_func lookupCore]; rfl
    refine ⟨_,ent,?_⟩
    intro K L tid current only α obs acc
    apply CallsSegment.mono _ (Nat.le_max_right b 900)
    apply CallReturn.segmentReturning path rfl stack (fun loc => loc "printf_core" _ 0 _ lookupCore rfl)
    intro u m elapsed actual
    exact CallsEnd.of_returnThread (rs:=[]) actual (.inr ⟨bad,ret,df,(by cases t <;> exact value),rfl,⟨_,foot,elapsed⟩,
      expiredReachableTimers (s:={state with external:=o.store}) elapsed atEnd⟩) (by simp [callsObserved])

theorem stdoutContractWithTimers (state : KernelState) (owner : Tid) (aligned : AlignedRead)
    (s : FileSink) {writer : CallsSpec true} (run : SatisfiesCalls image "__fwritex" writer)
    (t : StdoutFormat) : SatisfiesCalls image "printf_core" (stdoutSpecWithTimers state owner s writer t) := by
  intro limit
  obtain ⟨direct,wd⟩ := run limit
  exact ⟨_, stdoutBudgetWithTimers state owner aligned s wd t⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
