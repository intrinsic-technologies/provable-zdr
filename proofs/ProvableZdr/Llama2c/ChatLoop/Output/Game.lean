import ProvableZdr.Llama2c.ChatLoop.Output.Resume
import ProvableZdr.Llama2c.ChatLoop.Output.Balance
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)

/-- A property of the observed FILE replies that survives concatenating
    the formatter and flush histories, e.g. CallOk for every completion. -/
structure HistoryRule where
  holds : List (KernelState × Decision) → Prop
  empty : holds []
  append : ∀ {a b}, holds a → holds b → holds (a++b)

structure FileReturn (s : Site) (c : Call) (o : CFG.Output Value KernelData Reg.count)
    (session : Musl.Stdio.Session) (H : Mallocng.HeapState) (files : List Musl.Stdio.OpenFileSlot) (phase : Musl.Stdio.InputPhase)
    (allowance : Nat) (keep : KernelData → Prop) : Prop where
  abi : c.Returns o
  space : Memory.space o.store=Memory.space c.mem
  df : o.values[22]=c.args[22]
  window : InputWindow session H files phase o.store
  cost : Musl.Stdio.outputUsed session o.store ≤ Musl.Stdio.outputUsed session c.mem + allowance
  live : keep o.store
  spill : s=.subsequent → Readable o.store (c.rsp+72) 4 ∧ memLoad o.store (c.rsp+72) 32=memLoad c.mem (c.rsp+72) 32

/-- The stdio contract is instantiated at the hardware entry reached by
    this CALL, including its actual frame and input phase. -/
def FileReady {K : Knows} {α : Type} (tid : Tid) (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (acc : List α) (s : Site) (op : Operation)
    (v : Regs) (m : KernelData) (session : Musl.Stdio.Session) (H : Mallocng.HeapState)
    (files : List Musl.Stdio.OpenFileSlot) (phase : Musl.Stdio.InputPhase) (allowance limit : Nat) (keep : KernelData → Prop) (history : HistoryRule) : Prop :=
  ∀ c, CallArgs s op v m c → InputWindow session H files phase c.mem →
      ∃ (S : CallsSpec true) (key : S.Ctx) (inputLimit n : Nat), S.size key≤inputLimit ∧ n≤limit ∧
        CallsBudgetAt Img.image op.fn S inputLimit n ∧
        S.pre key c.args c.mem ∧
        (∀ o rs, S.post key o rs → FileReturn s c o session H files phase allowance keep ∧ history.holds rs) ∧
        (∀ u rs, Calls.Stopped Img.image tid u → S.exit key tid u rs → Q (acc++callsObserved obs rs) u) ∧
        (∀ u rs, S.StoreFaultEvidence K Img.image tid u → S.fault K key tid u rs → Q (acc++callsObserved obs rs) u)

/-- From either inlined output CALL, consume every reply, validate the
    hardware return, reload the sampled token and enter the following chat
    block. Only the reached FILE activation needs a contract and budget.
    A printf return continues at fflush even if EAX contains EOF. -/
theorem callGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {s v m session H files phase} (op : Operation) (st : List (Frame KernelData))
    (room : Decode.Scan.Room v m) (window : InputWindow session H files phase m)
    (away : Musl.Stdio.StackApart m files (callWrites s (word v 4))) (task : CallsTaskEntry m tid)
    (keep : KernelData → Prop) (history : HistoryRule) (allowance limit b : Nat)
    (callee : FileReady (K:=K) tid obs Q acc s op v m session H files phase allowance limit keep history)
    (next : ∀ c o rs w, history.holds rs → CallArgs s op v m c → FileReturn s c o session H files phase allowance keep →
      Reloaded s op o.values w ((word v 1).setWidth 32) → word w 4=word v 4 → w[22]=v[22] →
      Musl.Stdio.outputUsed session o.store ≤ Musl.Stdio.outputUsed session m + allowance → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (acc++callsObserved obs rs) (continuation s op w o.store st)) :
    CallsSegment L tid obs Q (limit+8+b) acc ((Decode.Filter.block s op.phase v m).withStack st) := by
  obtain ⟨c,⟨j,hj,front⟩,args⟩ := toCall s op st room window.1
  have atFile := window.afterWrites args.frame away
  have prefixCost := costOfRoom window.1.budget (fun _ => away.outputRoom args.frame window.1)
  obtain ⟨spec,key,inputLimit,n,size,cost,budget,pre,post,exit_,fault⟩ := callee c args atFile
  obtain ⟨u,start,run⟩ := budget key c.args c.mem size pre (frames s op st)
  obtain rfl := Option.some.inj (start.symm.trans (entered s op c st))
  obtain ⟨_,eq⟩ := args.frame.eq
  have current : CallsTaskEntry c.mem tid := task.of_tasks (by rw [eq]) (by rw [eq])
  have game := run K L tid current.current current.alone α obs acc
  have tail_ := Calls.resumeOrStop (Q:=Q) (b:=2+b) game current (fun o rs result after_ => by
    obtain ⟨out,logged⟩ := post o rs result
    have sp : word o.values 4=word v 4 := by rw [out.abi.2.1,args.rsp]; bv_omega
    have slot : c.rsp+72=word v 4+64 := by rw [args.rsp]; bv_omega
    have saved (later : s=.subsequent) : Readable o.store (word o.values 4+64) 4 ∧
        memLoad o.store (word o.values 4+64) 32=(word v 1).setWidth 32 := by
      obtain ⟨read,value⟩ := out.spill later
      rw [slot] at read value
      rw [sp]; exact ⟨read,value.trans (args.token later)⟩
    obtain ⟨w,⟨k,hk,path⟩,back⟩ := afterReturn s op o.values o.store st _ saved
    have continuation_ := next c o rs w logged args out back ((congrArg (Value.get 64) back.loop.stack).trans sp)
      (back.loop.df.trans (out.df.trans args.df)) (Nat.le_trans out.cost (Nat.add_le_add_right prefixCost allowance)) after_
    exact ⟨_,resume args out.abi st,(CallsInvariant.steps (fun loc => loc "chat" _ (returnLabel s op) _
      ForwardSite.lookup (by cases s <;> cases op <;> rfl)) path continuation_).mono (by omega)⟩) exit_ fault
  apply (CallsInvariant.steps (fun loc => ?_) front tail_).mono (by omega)
  exact loc "chat" _ (Decode.Filter.label s op.phase) _ ForwardSite.lookup (by cases s <;> cases op <;> rfl)

end ProvableZdr.Llama2c.ChatLoop.Output
