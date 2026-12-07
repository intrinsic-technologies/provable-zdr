import ProvableZdr.Llama2c.ChatLoop.Output.Game
import ProvableZdr.Llama2c.ChatLoop.Output.PrintCost
import ProvableZdr.Llama2c.ChatLoop.Output.PrintDirection

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)
open Musl.Stdio Vfprintf

/-- The public printf budget when only B3's metered result is required.
    Call sites that also retain the writer trace use StdoutCore.spec. -/
theorem meteredPrintf {dry B} (scan : SatisfiesWithin Img.image "printf_core" dry B)
    (s : Session) (t : Musl.Fmt.Print.StdoutFormat) (first : Bool) : SatisfiesCalls Img.image "printf"
      (Calls.FileDirection.spec true (Print.wrap false (bufferedSpec B (Musl.Fmt.Print.stdoutBoundSpec s t) first)) Print.Context.caller) :=
  Formatter.publicContract first scan
    (body:=Musl.Fmt.Print.stdoutBoundSpec s t)
    (fun _ _ _ _ _ pre post => pre.1.1 ▸ post.2.1)
    (Musl.Fmt.Print.fixedBufferedBound s t)

/-- The caller memory facts used once the public print has returned. -/
structure Retained (s : Site) (c : Call) (n : KernelData) : Prop where
  space : Memory.space n=Memory.space c.mem
  input : field c.mem stdin 8 64=field c.mem stdin 16 64 → field n stdin 8 64=field n stdin 16 64
  sample : s=.subsequent → Readable n (c.rsp+72) 4 ∧ memLoad n (c.rsp+72) 32=memLoad c.mem (c.rsp+72) 32

set_option maxHeartbeats 1200000 in
/-- Instantiate the safe_printf game with the two public wrapper contracts.
    B3 supplies one cost bound at the reached emitting child, including a
    negative return. The dry pass and wrapper stores are accounted locally. -/
theorem printReady {K : Knows} {α : Type} {tid : Tid} {obs : KernelState → Decision → List α}
    {Q : List α → Thread KernelData → Prop} {acc : List α} {s v m session H files phase}
    (keep : KernelData → Prop) (history : HistoryRule) (text : List UInt8) (room : Decode.Scan.Room v m)
    {dry : FnSpec KernelData} {B : dry.Ctx → Nat} (first : Bool) (limit : Nat)
    (scan : SatisfiesWithin Img.image "printf_core" dry B)
    (layout : let core := StdoutCore.spec session (.piece (Decode.Filter.pointer s v) text)
      ∀ c, CallArgs s .print v m c → InputWindow session H files phase c.mem → ∀ inner, Print.Arrived c false inner →
      ∃ a : FormatContext dry core, a.caller=inner ∧ (bufferedSpec B core first).size a≤limit ∧
        (bufferedSpec B core first).pre a inner.args inner.mem ∧
        (∀ o rs, (bufferedSpec B core first).post a o rs → Print.Boundary c inner o ∧ Retained s c o.store ∧ keep o.store ∧ history.holds rs) ∧
        StackApart c.mem files (Print.writes c false) ∧ FormatInv a first session H files phase ∧
        (∀ d checked, CoreChild a.caller d 0 → d.mem=dryMem a.caller → Arrived a.caller d 2 dryPC →
          dry.post (a.inspect d) checked → ∃ W, KeptBytes d.mem checked.store W ∧ StackApart d.mem files W) ∧
        (∀ u rs, Calls.Stopped Img.image tid u → (bufferedSpec B core first).exit a tid u rs → Q (acc++callsObserved obs rs) u) ∧
        (∀ u rs, Nonempty (StoreFaultThread K Img.image tid u) → (bufferedSpec B core first).fault K a tid u rs →
          Q (acc++callsObserved obs rs) u)) :
    FileReady (K:=K) tid obs Q acc s .print v m session H files phase text.length (limit+StdoutCore.budget session (.piece (Decode.Filter.pointer s v) text) limit+(if first then 107 else 71)+21) keep history := by
  let core := StdoutCore.spec session (.piece (Decode.Filter.pointer s v) text)
  intro c args win
  have entry := printEntry args room
  obtain ⟨inner,arrived⟩ := Print.arrival entry false
  obtain ⟨a,bind,small,pre,back,apart,geo,inspect,stops,faults⟩ := layout c args win inner arrived
  let activation : Print.Context (bufferedSpec B core first) := ⟨c,inner,a⟩
  refine ⟨Musl.Stdio.withDirection (Print.wrap false (bufferedSpec B core first)) Print.Context.caller,activation,limit,_,small,Nat.le_refl _,
    Formatter.directedPrintf first scan StdoutCore.direction (Calls.budget (StdoutCore.contract _ _) limit),
    ⟨⟨rfl,rfl⟩,entry,arrived,pre,fun o rs h => (back o rs h).1⟩,?_,stops,faults⟩
  intro o rs result
  obtain ⟨post,df⟩ := result
  have which : stream a.caller=stdout := bind ▸ arrived.child.file
  have cost := publicPrintCost (a:=activation) post win.1 apart bind which geo inspect pre.2
  have state := Print.preserve (a:=activation) post win.1 apart (fun i mid h => bufferedPreserves h (bind ▸ i) geo)
  obtain ⟨abi,mid,_,bodyPost,_,store⟩ := post
  obtain ⟨saved,live,logged⟩ := (back mid rs bodyPost).2
  exact ⟨⟨abi,store ▸ saved.space,df,⟨state,store ▸ saved.input win.2⟩,cost,store ▸ live,store ▸ saved.sample⟩,logged⟩

end ProvableZdr.Llama2c.ChatLoop.Output
