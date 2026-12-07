import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Stages
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

namespace InvokeEncodeHeap

open ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

/-- Join the history at the row entry to the history local to the allocator.
Each constructor of the second log still observes its own physical source. -/
private theorem appendReplies {l row entry now prior localLog}
    (front : NativeReplies l row entry prior)
    (tail : NativeReplies l entry now localLog) :
    NativeReplies l row now (prior ++ localLog) := by
  induction tail with
  | start => simpa only [List.append_nil] using front
  | step _ d ih =>
    have next := ih.step d
    cases d <;> simpa only [replyAfter, List.append_assoc] using next

/-- The history after the RET includes both parts. A run decision contributes
no syscall reply. -/
private theorem returnedHistory {l ds entry now r o rs J i}
    (prior : ∃ pre, NativeReplies l ds entry pre ∧ Public.history.holds pre)
    (localLog : NativeReplies l entry now rs)
    (closed : ChatClosed l ds (now ++ [.run i]) r o rs J) :
    ∃ all, NativeReplies l ds (now ++ [.run i]) all ∧ Public.history.holds all := by
  obtain ⟨pre, log, allowed⟩ := prior
  refine ⟨pre ++ rs, ?_, Public.history.append allowed closed.trace.allowed⟩
  exact (appendReplies log localLog).step (.run i)

/-- Both public preconditions locate the call's input memory at the root
and assert well-formedness for the selected input heap. -/
private theorem rootHeap {l ds r} (admits : ChatRoot.Admitted l ds r) :
    r.call.call.mem = r.invocation.start.machine.external ∧ HeapWF r.call.E r.call.H := by
  have pre := admits.pre
  cases h : r.site <;> rw [h] at pre <;>
    exact ⟨pre.1.holds.2.symm, pre.1.inv.1⟩

/-- Executing the residual body of a RET determines the output memory
before the semantics consult the caller's continuation label. -/
private theorem returnedStore {stack u o}
    (ret : ReturnThread Img.image stack o u) :
    o.store = {u.cursor.store with backing := o.store.backing} := by
  obtain ⟨_, _, _, _, finish⟩ := ret
  apply body_eval_store Img.image.code u.cursor.body u.cursor.scope u.cursor.store
  exact congrArg transferStore finish

/-- Facts derived from the return instruction itself. Its store is observable
even before choosing a resumed thread, while the running witness uses the
actual caller label selected by the return. -/
private structure ReturnStep
    (l : Launch) (q : List Decision) (r : ChatRoot)
    (x y : State Img.image) (o : Public.Out) (i : StepInputs) : Prop where
  exhausted : (Ladder.trace P l.initial (q ++ [.run i])).ending = .exhausted
  machine : atPrefix l (q ++ [.run i]) = y.machine
  agrees : Agrees Img.instrs.lifting y
  store : o.store = {x.machine.external with backing := o.store.backing}
  running : ∀ v, Thread.ret Img.image r.invocation.stack o = .next v →
    Running y l.tid v

/-- The physical endpoint of a native run decision at the recorded RET. -/
private theorem finishPrefix {l row q r active x y u i o}
    (body : ChatBody l row q x r active)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [])
    (run : Running x l.tid u)
    (ret : ReturnThread Img.image r.invocation.stack o u) :
    ReturnStep l q r x y o i := by
  obtain ⟨_, _, _, _, walk⟩ := body.walked
  have agrees := (walk body.inside).1.environment.1
  have path := body.inside.physical
  have endpoint := rowPrefixNext path.1 (path.2.symm ▸ (step_next go).1)
  refine {
    exhausted := endpoint.1
    machine := endpoint.2
    agrees := agrees.of_step Img.instrs.runRule go
    store := ?_
    running := ?_
  }
  · rw [← (running_relation agrees run).store]
    exact returnedStore ret
  · intro v pop
    have step := ret.step.trans pop
    obtain ⟨z, actual, resumed, _⟩ := Img.instrs.run_step step agrees run i
    rw [go] at actual
    cases actual
    exact resumed

/-- The heap post preserves file contents from entry to return. Both physical
safety witnesses compare file pages to the same launch image, which permits
the last instruction's file bytes to be compared directly to its source. -/
private theorem retSafe {l : Launch} {entry x y : KernelState}
    (initial : Llama2c.ChatLoop.ChatPhysInv l entry)
    (before : Calls.AllocatorReplies.PhysicalFacts l x)
    (same : y.external = {x.external with backing := y.external.backing})
    (files : Ladder.FileSystemUnchanged entry y) :
    Spec.Llama2c.Safe l.initial y l.tid l.ports := by
  apply safeBacking before.safe same
  intro page member offset bound
  have launchPage := before.safe.files.1 ▸ member
  have entryPage := initial.safe.files.1 ▸ launchPage
  have kept := files.2 page entryPage offset bound
  have atEntry := initial.safe.files.2 page launchPage offset bound
  have atSource := before.safe.files.2 page launchPage offset bound
  exact kept.trans (atEntry.trans atSource.symm)

/-- Reconstruct the physical invariant using the post for the very heap that
was charged. The allocator walk supplies the last instruction's pipe frame. -/
private theorem retPhysical
    {l : Launch}
    {ds q finish : List Decision}
    {x y : State Img.image}
    {r : ChatRoot}
    {active : List HeapInvocation}
    {o : Public.Out}
    {rs : Public.Replies}
    {J : HeapState}
    (body : ChatBody l ds q x r active)
    (closed : ChatClosed l ds finish r o rs J)
    (machine : atPrefix l finish = y.machine)
    (last : o.store = {x.machine.external with backing := o.store.backing}) :
    Llama2c.ChatLoop.ChatPhysInv l y.machine := by
  have admits := body.admitted
  obtain ⟨_, _, entered⟩ := admits.entered
  obtain ⟨oldStore, wf⟩ := rootHeap admits
  have phys := admits.phys
  have before := body.physical (phys.toPhysicalFacts entered.current) body.inside
  have store : o.store = y.machine.external := by
    rw [← machine]
    exact closed.store
  have same : y.machine.external =
      {x.machine.external with backing := y.machine.external.backing} := by
    rw [←store]
    exact last
  have files : Ladder.FileSystemUnchanged r.invocation.start.machine y.machine := by
    unfold Ladder.FileSystemUnchanged
    rw [←store, ←oldStore]
    exact closed.post.frame.files
  have kernel := Llama2c.Main.Cleanup.kernelAfterHeap
    (z := y.machine) phys.kernel entered.current wf admits.env oldStore store.symm closed.post
  have alone : TaskAlone r.call.call.mem l.tid := oldStore ▸ phys.only
  refine {
    safe := retSafe phys before same files
    pipe := pipeFrameBacking before.pipe same
    kernel := kernel
    only := ?_
  }
  change TaskAlone y.machine.external l.tid
  rw [←store]
  exact closed.post.frame.kernel.taskAlone alone

/-- No earlier return can be strictly inside the empty interval following
the paid endpoint. -/
private theorem emptyGap (l : Launch) (after : List Decision) :
    NoReturn l after [] := by
  intro entry stop rest path strict
  have lengthEq := congrArg List.length path
  simp only [List.length_append, List.length_nil, Nat.add_zero] at lengthEq
  omega

/-- With the matching RET charged at this prefix, the account can use the
endpoint itself as its most recent anchor. -/
private theorem atPaid {l ds J fixed visits p x}
    (physical : Prefix l ds p x)
    (paid : ChatPaid l ds (ds ++ p) J fixed visits) :
    Account l ds J fixed visits p x := by
  refine {
    toPrefix := physical
    anchor := ?_
    pages := paid.pages
    closed := paid.closed
  }
  exact ⟨p, [], (List.append_nil p).symm, paid, emptyGap l (ds ++ p)⟩

/-- Collect the physical and history evidence exactly at the end of the
decision that pops the root, retaining the native output in the result. -/
private theorem resume
    {l : Launch}
    {ds p now : List Decision}
    {r : ChatRoot}
    {start x y : State Img.image}
    {active : List HeapInvocation}
    {u : Thread KernelData}
    {o : Public.Out}
    {i : StepInputs}
    {rs : Public.Replies}
    {J : HeapState}
    (root : RootAt l ds r p start)
    (body : ChatBody l ds (ds ++ now) x r active)
    (run : Running x l.tid u)
    (ret : ReturnThread Img.image r.invocation.stack o u)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [])
    (localLog : NativeReplies l r.invocation.key.entry (ds ++ now) rs)
    (closed : ChatClosed l ds ((ds ++ now) ++ [.run i]) r o rs J) :
    Back l ds r (now ++ [.run i]) y := by
  have step := finishPrefix body go run ret
  have physical := retPhysical body closed step.machine step.store
  have initial : ∃ pre, NativeReplies l ds r.invocation.key.entry pre ∧
      Public.history.holds pre := by
    rw [root.entry]
    exact root.history
  have history := returnedHistory initial localLog closed
  have row : Prefix l ds (now ++ [.run i]) y := {
    exhausted := by simpa only [List.append_assoc] using step.exhausted
    machine := by simpa only [List.append_assoc] using step.machine
    agrees := step.agrees
    phys := physical
    history := by simpa only [List.append_assoc] using history
  }
  have sealed : ChatClosed l ds (ds ++ (now ++ [.run i])) r o rs J := by
    simpa only [List.append_assoc] using closed
  exact ⟨o, rs, J, sealed, atPaid row sealed.paid, step.running⟩

end InvokeEncodeHeap

-- The admitted root carries the physical facts required from the cut.
set_option linter.unusedVariables false in
/-- Resume at the matching allocator RET with the physical prefix, closed log and selected heap. -/
theorem invokeEncodeHeap {l ds H} (cut : CutState l .chat ds H) (alloc : AllocSlice l ds H) : Invoke l ds H := by
  intro r p x root
  apply alloc (Back l ds r) root.admitted root.entry root.start
  intro now z active u out i y rs J body run ret go replies closed
  exact InvokeEncodeHeap.resume root body run ret go replies closed

end ProvableZdr.Llama2c.Parts.Encode
