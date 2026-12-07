import ProvableZdr.Llama2c.ChatLoop.Prompt.GuideEntry
import ProvableZdr.Llama2c.ChatLoop.Loop.PipeState
import ProvableZdr.Llama2c.Musl.Stdio.PrintPublicTimers

namespace ProvableZdr.Llama2c.ChatLoop.Guide

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Musl.Stdio

theorem windowAfterTimers {l k j remaining} (elapsed : TimersExpired k j)
    (before : PipeInputWindow l {l.initial with external:=k} remaining) :
    PipeInputWindow l {l.initial with external:=j} remaining := by
  induction elapsed with
  | refl => exact before
  | expire _ _ _ _ _ ih =>
    obtain ⟨xs,b,queue⟩ := before
    exact ih ⟨xs,⟨b.extent,b.readable,b.bytes⟩,queue⟩

theorem spentAfterTimers (l : Launch) {k j} (elapsed : TimersExpired k j) :
    Loop.pipeSpent l j = Loop.pipeSpent l k := by
  induction elapsed with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

/-- All three guide sites return to their actual chat block with the same
    unread suffix and the guide's write charge, including final-RET expiries. -/
theorem printToAfterWithPost {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {base : List α}
    {l : Launch} {remaining : List UInt8} {body : CallsSpec true}
    (formatter : SatisfiesCalls Img.image "vfprintf" body)
    (s : Site) (v : Regs) (m : KernelData) (stack : List (Frame KernelData)) (limit b : Nat)
    (task : CallsTaskEntry m l.tid) (room : Musl.Fmt.Region m (word v 4-232) 232)
    (carry : Call → Call → body.Ctx → Print.Out → List (KernelState × Decision) → Prop)
    (site : ∀ p, PrintArgs s v m p → ∀ inner, Print.Arrived p false inner →
      ∃ f : body.Ctx, body.size f ≤ limit ∧ body.pre f inner.args inner.mem ∧
        (∀ o rs, body.post f o rs → Print.ReturnBoundary p inner o ∧
          PipeInputWindow l {l.initial with external:=o.store} remaining ∧
          Loop.pipeSpent l o.store ≤ Loop.pipeSpent l m+s.bytes.length ∧ carry p inner f o rs) ∧
        (∀ u rs, Calls.Stopped Img.image l.tid u → body.exit f l.tid u rs → Q (base++callsObserved obs rs) u) ∧
        (∀ u rs, body.StoreFaultEvidence K Img.image l.tid u → body.fault K f l.tid u rs →
          Q (base++callsObserved obs rs) u))
    (next : ∀ p, PrintArgs s v m p → ∀ inner, Print.Arrived p false inner → ∀ f mid o rs,
      body.pre f inner.args inner.mem → body.post f mid rs → carry p inner f mid rs →
      p.Returns o → word o.values 0=word mid.values 0 → TimersExpired mid.store o.store →
      CallsTaskEntry o.store l.tid →
      PipeInputWindow l {l.initial with external:=o.store} remaining →
      Loop.pipeSpent l o.store ≤ Loop.pipeSpent l m+s.bytes.length →
      CallsSegment L l.tid obs Q b (base++callsObserved obs rs) (after s o.values o.store stack)) :
    CallsSegment L l.tid obs Q
      (callsBudget Img.image "printf" (Print.wrapWithTimers false body) limit+b+5)
      base (start s v m stack) := by
  have addr : word v 4-232+BitVec.ofNat 64 224=word v 4-8 := by bv_omega
  obtain ⟨p,front,args⟩ := toPrint s v m stack (addr ▸ room.sub 224 8 (by decide) (by decide))
  have ready := printReady args room
  obtain ⟨inner,arrived⟩ := Print.arrival ready false
  obtain ⟨f,size,pre,post,stop,fault⟩ := site p args inner arrived
  let a : Print.Context body := ⟨p,inner,f⟩
  have admitted : (Print.wrapWithTimers false body).pre a p.args p.mem :=
    ⟨⟨rfl,rfl⟩,ready,arrived,pre,fun o rs result => (post o rs result).1⟩
  obtain ⟨t,ent,run⟩ := Calls.budget (Print.contractWithTimers false formatter) limit a p.args p.mem size admitted (frames s stack)
  obtain rfl := Option.some.inj (ent.symm.trans (entry s p stack))
  obtain ⟨back,stored⟩ := (KeptBytes.store m (word v 4-8) s.pc).eq
  have current : CallsTaskEntry p.mem l.tid := task.of_tasks (by rw [args.mem,pushed,stored]) (by rw [args.mem,pushed,stored])
  have segment := Calls.resumeOrStop (Q:=Q) (b:=b) (run K L l.tid current.current current.alone α obs base) current
    (fun o rs result atReturn => by
      obtain ⟨abi,mid,_,innerPost,rax,elapsed⟩ := result
      obtain ⟨_,window,charge,facts⟩ := post mid rs innerPost
      exact ⟨_,resume args abi stack,next p args inner arrived f mid o rs pre innerPost facts abi rax elapsed atReturn (windowAfterTimers elapsed window)
        (by rw [spentAfterTimers l elapsed]; exact charge)⟩) stop fault
  obtain ⟨j,cost,hops⟩ := front
  apply (CallsInvariant.steps (fun localAt => ?_) hops segment).mono (by change j+(_+(b+1)) ≤ _; change j+(callsBudget Img.image "printf" (Print.wrapWithTimers false body) limit+(b+1)) ≤ _; omega)
  exact localAt "chat" _ s.label _ ForwardSite.lookup (by cases s <;> rfl)

/-- All three guide sites return to their actual chat block with the same
    unread suffix and the guide's write charge, including final-RET expiries. -/
theorem printToAfter {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {base : List α}
    {l : Launch} {remaining : List UInt8} {body : CallsSpec true}
    (formatter : SatisfiesCalls Img.image "vfprintf" body)
    (s : Site) (v : Regs) (m : KernelData) (stack : List (Frame KernelData)) (limit b : Nat)
    (task : CallsTaskEntry m l.tid) (room : Musl.Fmt.Region m (word v 4-232) 232)
    (site : ∀ p, PrintArgs s v m p → ∀ inner, Print.Arrived p false inner →
      ∃ f : body.Ctx, body.size f ≤ limit ∧ body.pre f inner.args inner.mem ∧
        (∀ o rs, body.post f o rs → Print.ReturnBoundary p inner o ∧
          PipeInputWindow l {l.initial with external:=o.store} remaining ∧
          Loop.pipeSpent l o.store ≤ Loop.pipeSpent l m+s.bytes.length) ∧
        (∀ u rs, Calls.Stopped Img.image l.tid u → body.exit f l.tid u rs → Q (base++callsObserved obs rs) u) ∧
        (∀ u rs, body.StoreFaultEvidence K Img.image l.tid u → body.fault K f l.tid u rs →
          Q (base++callsObserved obs rs) u))
    (next : ∀ p, PrintArgs s v m p → ∀ o rs, p.Returns o → CallsTaskEntry o.store l.tid →
      PipeInputWindow l {l.initial with external:=o.store} remaining →
      Loop.pipeSpent l o.store ≤ Loop.pipeSpent l m+s.bytes.length →
      CallsSegment L l.tid obs Q b (base++callsObserved obs rs) (after s o.values o.store stack)) :
    CallsSegment L l.tid obs Q
      (callsBudget Img.image "printf" (Print.wrapWithTimers false body) limit+b+5)
      base (start s v m stack) := by
  apply printToAfterWithPost formatter s v m stack limit b task room (fun _ _ _ _ _ => True)
  · intro p args inner arrived
    obtain ⟨f,size,pre,post,stop,fault⟩ := site p args inner arrived
    refine ⟨f,size,pre,?_,stop,fault⟩
    intro o rs result
    obtain ⟨boundary,input,charge⟩ := post o rs result
    exact ⟨boundary,input,charge,trivial⟩
  · intro p args inner arrived f mid o rs pre post facts abi rax elapsed current input charge
    exact next p args o rs abi current input charge

end ProvableZdr.Llama2c.ChatLoop.Guide
