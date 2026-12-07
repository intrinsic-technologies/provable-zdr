import ProvableZdr.Llama2c.ChatLoop.Output.PrintReady
import ProvableZdr.Llama2c.ChatLoop.Assistant.Game

namespace ProvableZdr.Llama2c.ChatLoop.Output.GuideCost
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Vfprintf

/-- Preconditions at the public printf and its actual vfprintf child.
    The emitting core retains the writer history and its metered result. -/
structure Layout {dry : FnSpec KernelData} {B : dry.Ctx → Nat} (first : Bool)
    (session : Session) (H : Mallocng.HeapState) (files : List OpenFileSlot) (phase : InputPhase)
    (p inner : Call) (t : Musl.Fmt.Print.StdoutFormat) (a : FormatContext dry (StdoutCore.spec session t))
    (keep : KernelData → Prop) (history : HistoryRule) (limit : Nat) : Prop where
  bound : (bufferedSpec B (StdoutCore.spec session t) first).size a≤limit
  pre : (bufferedSpec B (StdoutCore.spec session t) first).pre a inner.args inner.mem
  caller : a.caller=inner
  stack : StackApart p.mem files (Print.writes p false)
  geo : FormatInv a first session H files phase
  dryFrame : ∀ d checked, CoreChild a.caller d 0 → d.mem=Vfprintf.dryMem a.caller → Arrived a.caller d 2 dryPC →
    dry.post (a.inspect d) checked → ∃ W, KeptBytes d.mem checked.store W ∧ StackApart d.mem files W
  returned : ∀ o rs, (bufferedSpec B (StdoutCore.spec session t) first).post a o rs → Print.Boundary p inner o ∧
    field o.store stdin 8 64=field o.store stdin 16 64 ∧ keep o.store ∧ history.holds rs

/-- Run the directed public printf once from its actual guide activation.
    Use the restored FILE even when printf returns EOF to the prompt code. -/
theorem run {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {dry : FnSpec KernelData} {B : dry.Ctx → Nat}
    (scan : SatisfiesWithin Img.image "printf_core" dry B)
    {limit : Nat}
    {p inner first session H files phase} {t : Musl.Fmt.Print.StdoutFormat}
    {a : FormatContext dry (StdoutCore.spec session t)} {keep history st u} (ready : Print.Entry p) (arrival : Print.Arrived p false inner)
    (geo : Layout (B:=B) first session H files phase p inner t a keep history limit)
    (win : InputWindow session H files phase p.mem) (task : CallsTaskEntry p.mem tid)
    (start : Thread.enterFn Img.image "printf" p.args p.mem st=some u)
    (b : Nat) (ret : ∀ o rs, p.Returns o → o.values[22]=p.args[22] → InputWindow session H files phase o.store →
      keep o.store → history.holds rs → outputUsed session o.store≤outputUsed session p.mem+(Musl.Fmt.renderTemplate t.template t.values).length →
      CallsTaskEntry o.store tid → ∃ w, Thread.ret Img.image st o=.next w ∧ CallsSegment L tid obs Q b (acc++callsObserved obs rs) w)
    (stop : ∀ u rs, Calls.Stopped Img.image tid u → (bufferedSpec B (StdoutCore.spec session t) first).exit a tid u rs → Q (acc++callsObserved obs rs) u)
    (fault : ∀ u rs, Nonempty (StoreFaultThread K Img.image tid u) → (bufferedSpec B (StdoutCore.spec session t) first).fault K a tid u rs →
      Q (acc++callsObserved obs rs) u) :
    CallsSegment L tid obs Q ((limit+StdoutCore.budget session t limit+(if first then 107 else 71)+21)+(b+1)) acc u := by
  let key : Print.Context (bufferedSpec B (StdoutCore.spec session t) first) := ⟨p,inner,a⟩
  obtain ⟨entry,entered,execute⟩ := Formatter.directedPrintf first scan StdoutCore.direction (Calls.budget (StdoutCore.contract _ _) limit) key _ _ geo.bound
    ⟨⟨rfl,rfl⟩,ready,arrival,geo.pre,fun o rs h => (geo.returned o rs h).1⟩ st
  obtain rfl := Option.some.inj (entered.symm.trans start)
  apply Calls.resumeOrStop (b:=b) (execute K L tid task.current task.alone α obs acc)
    (enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered) ▸ task) _ stop fault
  rintro o rs ⟨post,df⟩ current
  have state := Print.preserve (a:=key) post win.1 geo.stack
    (fun inv mid h => bufferedPreserves h (geo.caller ▸ inv) geo.geo)
  have cost := publicPrintCost (a:=key) post win.1 geo.stack geo.caller (geo.caller ▸ arrival.child.file) geo.geo geo.dryFrame geo.pre.2
  obtain ⟨abi,mid,_,out,_,mem⟩ := post
  obtain ⟨_,drained,live,logged⟩ := geo.returned mid rs out
  exact ret o rs abi df ⟨state,mem ▸ drained⟩ (mem ▸ live) logged cost current

end ProvableZdr.Llama2c.ChatLoop.Output.GuideCost
