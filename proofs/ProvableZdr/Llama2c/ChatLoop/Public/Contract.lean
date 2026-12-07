import ProvableZdr.Llama2c.ChatLoop.Public.First
import ProvableZdr.Llama2c.ChatLoop.Public.Again
import ProvableZdr.Llama2c.ChatLoop.Public.PipePaths

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Loop Musl.Stdio Mallocng

namespace Unconstrained

noncomputable def outcomes : CallsSpec true :=
  {Public.outcomes with post := fun a o rs => Normal a o rs (outputUsed a.session) (fun _ _ => True)}

/-- The two prompt prefixes end at the count load. Neither prefix contains
    a model position. The first uses the token pointer returned by this malloc
    reply, including the null case. Model, formatter and FILE admissions
    receive the exact reached state and the accumulated reply prefix. -/
structure Paths (cost : Costs) (a : Activation) {K : Knows} (L : Lifting Img.image K) (st : Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) : Prop where
  first : ∀ o H' rs v, Alloc.AtGuide a.caller a.env a.initialHeap a.tp a.checkpoint a.allocationKeep a.tid o H' rs v replyRule →
    let c := a.loop (word o.values 0)
    let Q := (CallsEnd Img.image outcomes a st a.tid obs base · · K)
    ∀ b, (∀ acc w k H phase, CountEntry c false 0 w k → MemoryAt c k H phase → a.persistent k → Logged obs base acc →
      outputUsed a.session k≤outputUsed a.session a.caller.mem+guideBytes 0 true →
      CallsSegment L a.tid obs Q b acc (Assistant.count false w k st)) →
    CallsSegment L a.tid obs Q (cost.initialPrompt+b) (base++callsObserved obs rs) (Alloc.guide v (Alloc.bufferSaved a.caller o) st)
  position : ∀ tokens s pos fresh acc v m H phase, pos<512 → Selected (a.loop tokens) s pos fresh v m →
    MemoryAt (a.loop tokens) m H phase → a.persistent m → Logged obs base acc → outputUsed a.session m≤prefixLimit pos+guideBytes pos fresh →
    Admitted (K:=K) obs (CallsEnd Img.image outcomes a st a.tid obs base · · K) acc (a.loop tokens) s v m H phase
      a.persistent history cost.scanner cost.scan cost.print cost.flush
  again : ∀ tokens pos acc v m, 0<pos → pos<512 → State (a.loop tokens) pos v m → a.persistent m →
    Logged obs base acc → (word v 5).setWidth 32=BitVec.ofNat 32 pos →
    let Q := (CallsEnd Img.image outcomes a st a.tid obs base · · K)
    ∀ b, (∀ a' w k H phase, CountEntry (a.loop tokens) true pos w k → MemoryAt (a.loop tokens) k H phase →
      a.persistent k → Logged obs base a' → outputUsed a.session k≤outputUsed a.session m+guideBytes pos true →
      CallsSegment L a.tid obs Q b a' (Assistant.count true w k st)) →
    CallsSegment L a.tid obs Q (cost.laterPrompt+b) acc (Guide.start .again v m st)

/-- Release admissions for the concrete calls in chat. The two prompt paths
    below are proved using these layouts and callee contracts. -/
structure CallSites (cost : Costs) (a : Activation) (d : PromptCalls a.session) : Prop where
  systemFit : a.session.systemLine.length≤510
  userFit : a.session.userLine.length≤510
  initialPrice : d.firstCost≤cost.initialPrompt
  laterPrice : d.againCost≤cost.laterPrompt
  initial : ∀ {K : Knows} (_L : Lifting Img.image K) st {α : Type} (obs : KernelState → Decision → List α) base,
    FirstLayout (K:=K) a d obs (CallsEnd Img.image outcomes a st a.tid obs base · · K) base
  repeated : ∀ {K : Knows} (_L : Lifting Img.image K) st {α : Type} (obs : KernelState → Decision → List α) base,
    AgainLayout (K:=K) a d obs (CallsEnd Img.image outcomes a st a.tid obs base · · K) base
  position : ∀ {K : Knows} (_L : Lifting Img.image K) st {α : Type} (obs : KernelState → Decision → List α) base
    tokens s pos fresh acc v m H phase, pos<512 → Selected (a.loop tokens) s pos fresh v m →
    MemoryAt (a.loop tokens) m H phase → a.persistent m → Logged obs base acc → outputUsed a.session m≤prefixLimit pos+guideBytes pos fresh →
    Admitted (K:=K) obs (CallsEnd Img.image outcomes a st a.tid obs base · · K) acc (a.loop tokens) s v m H phase
      a.persistent history cost.scanner cost.scan cost.print cost.flush

structure Ready (cost : Costs) (a : Activation) : Prop extends Entry a where
  calls : ∃ d : PromptCalls a.session, CallSites cost a d
  last : ∀ tokens v m, State (a.loop tokens) 512 v m → a.persistent m → Last a tokens v m

theorem Ready.paths {cost a} (ready : Ready cost a) {K : Knows} (L : Lifting Img.image K) (st : Frames)
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) (task : CallsTaskEntry a.caller.mem a.tid) :
    Paths cost a L st obs base := by
  obtain ⟨d,admits⟩ := ready.calls
  refine ⟨?_,admits.position L st obs base,?_⟩
  · intro o H' rs v arrived
    dsimp only
    intro b next
    exact ((admits.initial L st obs base).count task ready.user admits.systemFit arrived st b next).mono
      (Nat.add_le_add_right admits.initialPrice _)
  · intro tokens pos acc v m later bound state live log atPos
    dsimp only
    intro b next
    exact ((admits.repeated L st obs base).count later bound state live log atPos admits.systemFit admits.userFit st b next).mono
      (Nat.add_le_add_right admits.laterPrice _)

noncomputable def spec (cost : Costs) : CallsSpec true :=
  {outcomes with pre := fun a v m => a.caller.Holds v m ∧ Ready cost a}

private theorem finish {K : Knows} {L : Lifting Img.image K} {α : Type} {obs : KernelState → Decision → List α}
    {base acc : List α} {cost a tokens v m} (A : HeapContracts Img.image replyRule) (e : Ready cost a)
    (st : Frames) (state : State (a.loop tokens) 512 v m) (alive : a.persistent m) (log : Logged obs base acc) :
    CallsSegment L a.tid obs (CallsEnd Img.image outcomes a st a.tid obs base · · K) finishCost acc (Limit.finalLine v m st) := by
  have last := e.last tokens v m state alive
  apply finishGame A (Llama2c.heapReplyRule _) st state e.keepStreams last.apart last.layout last.admission
  intro H phase mem p printed io c o rs u args line _ _ tail ret abi post cap _drained
  obtain ⟨xs,good,rfl⟩ := log
  have hist : history.holds ((xs++io)++rs) := history.append (history.append good (last.newlineHistory p printed io args line)) post.1.allowed
  apply CallsEnd.of_returnThread (rs:=(xs++io)++rs) ret
  · obtain ⟨J,hp,allocs,kept⟩ := post.2
    obtain ⟨t,sorted,frame⟩ := last.frameAfterFree H phase mem p printed io c o J args line tail hp (by simpa only [tail.arg,Activation.loop] using allocs) kept
    have rem := last.remainingAtFree H phase mem p printed io c args line tail
    have entryFS : word a.caller.args 53 = a.tp := e.heap.fs
    have returnedFS := (congrArg Prod.fst abi.2.2.2.2.2.2.2.2).trans entryFS
    exact ⟨abi,hist,cap,rem.afterFree hp (e.keepStreams stdin (by simp)),c,H,tokens,xs++io,rs,J,t,sorted,rfl,mem.allocated,tail.arg,post.1,hp,allocs,kept,⟨frame,hp.errno,returnedFS⟩,trivial⟩
  · simp only [callsObserved,List.flatMap_append,List.append_assoc]

/-- Run from the public chat entry, through both hardware return paths of the
    initial malloc, the 512-position induction and the final tail free. -/
theorem contract {cost : Costs} (A : HeapContracts Img.image replyRule)
    (scanner : ∀ x, Decode.Scan.Checked x → Decode.Scan.Runs x (cost.scanner x)) :
    SatisfiesCalls Img.image "chat" (spec cost) := by
  intro _
  refine ⟨cost.total,?_⟩
  rintro a _ _ _ ⟨⟨rfl,rfl⟩,e⟩ st
  refine ⟨_,Alloc.startEntry a.caller st,?_⟩
  intro K L tid current alone α obs base
  have eq := Option.some.inj (current.symm.trans e.current)
  subst tid
  let Q := (CallsEnd Img.image outcomes a st a.tid obs base · · K)
  have paths := e.paths L st obs base ⟨current,alone⟩
  change CallsSegment L a.tid obs Q cost.total base (Alloc.start a.caller st)
  apply Alloc.toSystemGuide A (Llama2c.heapReplyRule _) e.room e.code e.steps e.system e.heap e.high e.apart e.pushApart ⟨current,alone⟩ st
  intro o H' rs v arrived
  apply paths.first o H' rs v arrived cost.loop
  intro acc w k H phase first mem alive logged fee
  let c := a.loop (word o.values 0)
  exact fromFirstCount c st a.persistent (Logged obs base) history (fun _ _ => Logged.append)
    scanner cost.scan cost.print cost.flush cost.laterPrompt finishCost (paths.position _) (paths.again _)
    (fun _ _ _ h keep log => finish A e st h keep log) first mem alive logged e.emptyOutput fee

end Unconstrained

/-- Admissions for the reached pipe stores, including failed reads which
    leave bytes in stdin or an earlier string in the user buffer. -/
structure PipeCalls (cost : Costs) (a : Activation) : Prop where
  paths : (∀ x, Decode.Scan.Checked x → Decode.Scan.Runs x (cost.scanner x)) →
    ∀ {K : Knows} (L : Lifting Img.image K) st {α : Type} (obs : KernelState → Decision → List α) base,
      CallsTaskEntry a.caller.mem a.tid → PipePaths cost a L st obs base

structure Ready (cost : Costs) (a : Activation) : Prop extends Entry a (pipeSpent a.launch), PipeCalls cost a

noncomputable def spec (cost : Costs) : CallsSpec true :=
  {outcomes with pre := fun a v m => a.caller.Holds v m ∧ Ready cost a}

/-- Explicit-budget version of `Public.contract`, exporting `cost.total` directly. -/
theorem budget {cost : Costs} (A : HeapContracts Img.image replyRule)
    (scanner : ∀ x, Decode.Scan.Checked x → Decode.Scan.Runs x (cost.scanner x)) (limit : Nat) :
    CallsBudgetAt Img.image "chat" (spec cost) limit cost.total := by
  rintro a _ _ _ ⟨⟨rfl,rfl⟩,e⟩ st
  refine ⟨_,Alloc.startEntry a.caller st,?_⟩
  intro K L tid current alone α obs base
  have eq := Option.some.inj (current.symm.trans e.current)
  subst tid
  let Q := (CallsEnd Img.image outcomes a st a.tid obs base · · K)
  change CallsSegment L a.tid obs Q cost.total base (Alloc.start a.caller st)
  apply Alloc.toSystemGuide A (Llama2c.heapReplyRule _) e.room e.code e.steps e.system e.heap e.high e.apart e.pushApart ⟨current,alone⟩ st
  intro o H' rs v arrived
  exact (e.paths scanner L st obs base ⟨current,alone⟩).run e.emptyOutput arrived

theorem contract {cost : Costs} (A : HeapContracts Img.image replyRule)
    (scanner : ∀ x, Decode.Scan.Checked x → Decode.Scan.Runs x (cost.scanner x)) :
    SatisfiesCalls Img.image "chat" (spec cost) :=
  fun limit => ⟨cost.total, budget A scanner limit⟩

end ProvableZdr.Llama2c.ChatLoop.Public
