import ProvableZdr.Llama2c.ChatLoop.Prompt.Encode
import ProvableZdr.Llama2c.ChatLoop.Loop.Model
import ProvableZdr.Llama2c.ChatLoop.Loop.Select
import ProvableZdr.Llama2c.ChatLoop.Output.GuideSites

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Musl.Stdio
set_option maxRecDepth 12000

/-- A normal encode return restores the chat registers needed by the next
    selection. The encoder supplies the two-token minimum and its returned DF.
    The token pointer and cleared index come from the actual CALL instructions. -/
theorem countFromHandoff {c : Context} {site v m bytes} {call : Call} {o pos}
    (passed : Prompt.Encode.Handoff site v m call.args call.mem bytes)
    (position : (if Prompt.Encode.repeated site then ((word v 5).setWidth 32).toNat else 0) = pos)
    (stack : word v 4 = Alloc.sp c.caller) (sampler : word v 13 = word c.caller.args 2)
    (controls : savedControls v = savedControls c.caller.args)
    (array : memLoad m (word v 4+8) 64 = c.tokens) (abi : call.Returns o) (df : o.values[22].get 1=0)
    (two : 2 ≤ (memLoad o.store (Alloc.sp c.caller+92) 32).toNat) :
    CountEntry c (Prompt.Encode.repeated site) pos o.values o.store := by
  obtain ⟨bx,bp,_,sam,turn,_,ctrl⟩ := abi.2.2
  refine ⟨?_,two,?_,sam.trans (passed.r13.trans sampler),ctrl.trans (passed.controls.trans controls),df,?_,?_⟩
  · rw [bp,passed.bp]; exact position
  · rw [abi.2.1,show call.rsp=word v 4-8 from passed.rsp,BitVec.sub_add_cancel]; exact stack
  · intro first
    rw [turn,passed.r14,first]; exact array
  · intro _
    unfold Assistant.index
    rw [bx,passed.bx]; rfl

private theorem countAfterPrint {c again pos v m p o} (before : CountEntry c again pos v m)
    (args : Assistant.Passed again v m p) (abi : p.Returns o) (df : o.values[22]=v[22])
    (count : memLoad o.store (Alloc.sp c.caller+92) 32 = memLoad m (Alloc.sp c.caller+92) 32) :
    CountEntry c again pos o.values o.store := by
  obtain ⟨bx,bp,_,sam,turn,_,ctrl⟩ := args.saved.trans abi.2.2
  refine ⟨?_,by rw [count]; exact before.two,?_,sam.trans before.sampler,ctrl.trans before.controls,df ▸ before.df,
    fun first => turn.trans (before.first first), fun yes => (congrArg (BitVec.setWidth 32) bx).trans (before.reset yes)⟩
  · rw [bp]; exact before.position
  · rw [abi.2.1,args.rsp,BitVec.sub_add_cancel]; exact before.stack

/-- From the actual encode activation to the matching loop count load. The
    returned heap and the encoded count belong to this particular reply.
    The assistant printf may fail or write partially. Its budget is charged
    against the store at encode entry, including bytes then Output.pending. -/
theorem encodeToCount {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {spec : CallsSpec true} {encodeLimit encodeCost} (encode : CallsBudgetAt Img.image "encode" spec encodeLimit encodeCost)
    {dry : FnSpec KernelData} {B : dry.Ctx → Nat} {printLimit : Nat}
    (scan : SatisfiesWithin Img.image "printf_core" dry B)
    (c : Context) (call : Call) (x : spec.Ctx) (again : Bool) (pos : Nat) (st : List (Frame KernelData))
    (size : spec.size x ≤ encodeLimit) (pre : spec.pre x call.args call.mem) (pc : call.ret=Prompt.Encode.retPC again)
    (current : CallsTaskEntry call.mem c.tid)
    (persistent : KernelData → Prop) (history : HistoryRule)
    (normal : ∀ o rs, spec.post x o rs → call.Returns o ∧ history.holds rs ∧
      outputUsed c.session o.store ≤ outputUsed c.session call.mem ∧ CountEntry c again pos o.values o.store ∧
      Musl.Fmt.Region o.store (word o.values 4-232) 232 ∧ StackApart o.store c.files [(word o.values 4-8,8)] ∧
      ∃ H phase, MemoryAt c o.store H phase ∧ persistent o.store)
    (layout : ∀ o rs, spec.post x o rs → ∀ H phase, MemoryAt c o.store H phase → persistent o.store →
      ∀ p, Assistant.Passed again o.values o.store p → InputWindow c.session H c.files phase p.mem →
      GuideCost.Ready (K:=K) c.tid obs Q (acc++callsObserved obs rs) B p c.session H c.files phase .assistant
        (fun k => storedCount c H (memLoad o.store (Alloc.sp c.caller+92) 32) k ∧ persistent k) history printLimit)
    (stop : ∀ u rs, Calls.Stopped Img.image c.tid u → spec.exit x c.tid u rs → Q (acc++callsObserved obs rs) u)
    (fault : ∀ u rs, spec.StoreFaultEvidence K Img.image c.tid u → spec.fault K x c.tid u rs → Q (acc++callsObserved obs rs) u)
    (b : Nat)
    (next : ∀ v m H phase rs, CountEntry c again pos v m → MemoryAt c m H phase → persistent m → history.holds rs →
      outputUsed c.session m ≤ outputUsed c.session call.mem + 11 →
      CallsSegment L c.tid obs Q b (acc++callsObserved obs rs) (Assistant.count again v m st)) :
    let t := Prompt.Encode.called again call.args call.mem
    CallsSegment L c.tid obs Q (encodeCost+printLimit+StdoutCore.budget c.session .assistant printLimit+133+b) acc (t.withStack (t.stack++st)) := by
  let t := Prompt.Encode.called again call.args call.mem
  obtain ⟨u,entered,run⟩ := encode x _ _ size pre (t.stack++st)
  obtain rfl := Option.some.inj (entered.symm.trans (Assistant.encodeEntry again call st))
  apply (Calls.resumeOrStop (Q:=Q) (b:=printLimit+StdoutCore.budget c.session .assistant printLimit+132+b) (run K L c.tid current.current current.alone α obs acc)
    current ?_ stop fault).mono (by omega)
  intro o rs post task
  obtain ⟨abi,logged,fee,entry,room,apart,H,phase,held,alive⟩ := normal o rs post
  refine ⟨_,Assistant.afterEncode abi pc st,?_⟩
  apply GuideCost.assistant scan again st held.input room apart task
    (fun k => storedCount c H (memLoad o.store (Alloc.sp c.caller+92) 32) k ∧ persistent k)
    history (layout o rs post H phase held alive) b
  intro p out io args returns df input kept printed price task'
  have launch := countAfterPrint entry args returns df kept.1.2
  have mem : MemoryAt c out.store H phase := ⟨kept.1.1,input,held.phaseAfterPrompt,task'⟩
  have cap : outputUsed c.session out.store ≤ outputUsed c.session call.mem+11 := by
    rw [show assistantGuide.length = 11 from by decide +kernel] at price
    omega
  have tail_ := next _ _ H phase (rs++io) launch mem kept.2 (history.append logged printed) cap
  simpa only [callsObserved,List.flatMap_append,List.append_assoc] using tail_

end ProvableZdr.Llama2c.ChatLoop.Loop
