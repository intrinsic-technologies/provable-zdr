import ProvableZdr.Llama2c.ChatLoop.Assistant.Print
import ProvableZdr.Llama2c.Calls.FileDirection
import ProvableZdr.Llama2c.Musl.Stdio.PrintPublic

namespace ProvableZdr.Llama2c.ChatLoop.Assistant
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Run B's actual encode contract on the guarded stack provided by
    readToEncode. Every normal return enters the matching assistant printf;
    exits and store faults retain their original observations. -/
theorem encodeToPrint {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {base : List α}
    {spec : CallsSpec true} {limit cost b : Nat} (budget : CallsBudgetAt Img.image "encode" spec limit cost)
    (c : Call) (a : spec.Ctx) (again : Bool) (st : List (Frame KernelData)) (task : CallsTaskEntry c.mem tid)
    (size : spec.size a≤limit) (pre : spec.pre a c.args c.mem) (ret : c.ret=Prompt.Encode.retPC again)
    (normal : ∀ o rs, spec.post a o rs → c.Returns o ∧ Musl.Fmt.Region o.store (word o.values 4-232) 232)
    (next : ∀ o rs, spec.post a o rs → c.Returns o → ∀ p, Passed again o.values o.store p → CallsTaskEntry p.mem tid →
      CallsSegment L tid obs Q b (base++callsObserved obs rs) (printing again p st))
    (stop : ∀ u rs, Calls.Stopped Img.image tid u → spec.exit a tid u rs → Q (base++callsObserved obs rs) u)
    (fault : ∀ u rs, spec.StoreFaultEvidence K Img.image tid u → spec.fault K a tid u rs → Q (base++callsObserved obs rs) u) :
    let t := Prompt.Encode.called again c.args c.mem
    CallsSegment L tid obs Q (cost+4+b) base (t.withStack (t.stack++st)) := by
  let t := Prompt.Encode.called again c.args c.mem
  obtain ⟨u,entered,run⟩ := budget a c.args c.mem size pre (t.stack++st)
  obtain rfl := Option.some.inj (entered.symm.trans (encodeEntry again c st))
  have body := run K L tid task.current task.alone α obs base
  have game := Calls.resumeOrStop (Q:=Q) (b:=3+b) body task (fun o rs post current => by
    obtain ⟨returns,room⟩ := normal o rs post
    obtain ⟨p,⟨j,cost,hops⟩,passed⟩ := toPrint again o.values o.store st room
    obtain ⟨back,mem⟩ := (KeptBytes.store o.store (word o.values 4-8) (pc again)).eq
    have now : CallsTaskEntry p.mem tid := current.of_tasks (by rw [passed.mem,mem]) (by rw [passed.mem,mem])
    have after_ := next o rs post returns p passed now
    have loc : ExpiryLocalImage Img.image → ExpiryLocal Img.code (guide again o.values o.store st).cursor.body :=
      fun site => site "chat" _ (printLabel again) _ ForwardSite.lookup (by cases again <;> rfl)
    exact ⟨_,afterEncode returns ret st,(CallsInvariant.steps loc hops after_).mono (by omega)⟩) stop fault
  exact game.mono (by omega)

/-- Run the assistant literal's public printf, resuming at the correct count
    load. Its formatter's return, terminal outcomes, observations and optional
    direction flag are available to the next token decision. -/
theorem printToCount {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {base : List α}
    {keepDF : Bool} {body : CallsSpec true} (printf : SatisfiesCalls Img.image "printf"
      (Calls.FileDirection.spec keepDF (Musl.Stdio.Print.wrap false body) Musl.Stdio.Print.Context.caller))
    {again v m p} (passed : Passed again v m p) (st : List (Frame KernelData)) (limit b : Nat)
    (task : CallsTaskEntry p.mem tid)
    (format : ∀ inner, Musl.Stdio.Print.Arrived p false inner → ∃ f : body.Ctx,
      body.size f≤limit ∧ body.pre f inner.args inner.mem ∧ (∀ o rs, body.post f o rs → Musl.Stdio.Print.Boundary p inner o) ∧
      (∀ u rs, Calls.Stopped Img.image tid u → body.exit f tid u rs → Q (base++callsObserved obs rs) u) ∧
      (∀ u rs, body.StoreFaultEvidence K Img.image tid u → body.fault K f tid u rs → Q (base++callsObserved obs rs) u))
    (next : ∀ inner, Musl.Stdio.Print.Arrived p false inner → ∀ f mid o rs,
      body.pre f inner.args inner.mem → body.post f mid rs → p.Returns o → word o.values 0=word mid.values 0 →
      o.store=mid.store → (keepDF=true → o.values[22]=v[22]) → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (base++callsObserved obs rs) (count again o.values o.store st)) :
    CallsSegment L tid obs Q (callsBudget Img.image "printf"
      (Calls.FileDirection.spec keepDF (Musl.Stdio.Print.wrap false body) Musl.Stdio.Print.Context.caller) limit+1+b) base (printing again p st) := by
  obtain ⟨inner,arrival⟩ := Musl.Stdio.Print.arrival passed.ready false
  obtain ⟨f,size,input,back,stop,fault⟩ := format inner arrival
  let a : Musl.Stdio.Print.Context body := ⟨p,inner,f⟩
  have pre : (Musl.Stdio.Print.wrap false body).pre a p.args p.mem := ⟨⟨rfl,rfl⟩,passed.ready,arrival,input,back⟩
  obtain ⟨u,start,run⟩ := Calls.budget printf limit a p.args p.mem size pre (frames again st)
  obtain rfl := Option.some.inj (start.symm.trans (printfEntry again p st))
  have game := Calls.resumeOrStop (Q:=Q) (b:=b) (run K L tid task.current task.alone α obs base) task (fun o rs reply current => by
    obtain ⟨post,flags⟩ := Calls.FileDirection.post reply
    obtain ⟨returns,mid,_,result,value,mem⟩ := post
    exact ⟨_,afterPrint passed returns st,
      next inner arrival f mid o rs input result returns value mem (fun h => (flags h).trans passed.df) current⟩) stop fault
  exact game.mono (by omega)

end ProvableZdr.Llama2c.ChatLoop.Assistant
