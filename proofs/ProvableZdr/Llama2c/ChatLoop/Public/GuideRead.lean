import ProvableZdr.Llama2c.ChatLoop.Output.GuideReturn
import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadStack

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Musl.Stdio

/-- Stack geometry and stdio at the actual printf return. The input window
    and sink charge are transported separately by the timer-aware writer. -/
structure ReadLoopLayout (l : Launch) (owns : KernelData → Ptr → Nat → Prop)
    (site : Site) (v : Regs) (m : KernelData) : Prop where
  stdio : PipeStdioInv l owns [] {l.initial with external := m}
  slot : Musl.Fmt.Region m (word v 4-8) 8
  userSlot : Musl.Fmt.Region m (word v 4+16) 8
  separate : StackApart m [] (readWrites site v)
  buffer : ∀ i, (field m stdin 8 64).toNat+i < (field m stdin 16 64).toNat →
    ∀ w ∈ readWrites site v, Apart m (field m stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2
  frame : ∀ c, ReadArgs site v m c → AllInjective c.mem ∧ FgetsSticky.Room c ∧
    Apart c.mem stdin fileBytes (FgetsSticky.scratch c) 128 ∧
    ∀ i, (field c.mem stdin 8 64).toNat+i < (field c.mem stdin 16 64).toNat →
      Apart c.mem (field c.mem stdin 8 64 + BitVec.ofNat 64 i) 1 (FgetsSticky.scratch c) 128

/-- Compose the variadic printf call, its expiry-adjusted RET and the
    actual six fgets pushes before continuing at read-loop block 17. -/
theorem printToReadLoop {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {base : List α}
    {l : Launch} {owns : KernelData → Ptr → Nat → Prop} {remaining : List UInt8} {body : CallsSpec true}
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
    (layout : ∀ p, PrintArgs s v m p → ∀ inner, Print.Arrived p false inner → ∀ f mid o rs,
      body.pre f inner.args inner.mem → body.post f mid rs → carry p inner f mid rs →
      p.Returns o → word o.values 0 = word mid.values 0 → TimersExpired mid.store o.store →
      ReadLoopLayout l owns s o.values o.store)
    (next : ∀ p, PrintArgs s v m p → ∀ inner, Print.Arrived p false inner → ∀ f mid o rs,
      body.pre f inner.args inner.mem → body.post f mid rs → carry p inner f mid rs →
      p.Returns o → word o.values 0 = word mid.values 0 → TimersExpired mid.store o.store →
      CallsTaskEntry o.store l.tid → Loop.pipeSpent l o.store ≤ Loop.pipeSpent l m+s.bytes.length →
      ∀ c u, PipeGateway l owns remaining s {l.initial with external := o.store} o.values stack c u →
      CallsSegment L l.tid obs Q b (base++callsObserved obs rs)
        (Fgets.block 17 Img.Fn.fgets.b17 u (Fgets.pushed c) (readFrames s stack))) :
    CallsSegment L l.tid obs Q
      (callsBudget Img.image "printf" (Print.wrapWithTimers false body) limit+(25+b)+5)
      base (start s v m stack) := by
  apply printToAfterWithPost formatter s v m stack limit (25+b) task room carry site
  intro p args inner arrived f mid o rs pre post kept abi rax times current window charge
  have atRead := layout p args inner arrived f mid o rs pre post kept abi rax times
  obtain ⟨c,u,g⟩ := enterReadLoop s {l.initial with external := o.store} o.values stack atRead.stdio window
    atRead.slot atRead.userSlot atRead.separate atRead.buffer (readStack atRead.frame)
  obtain ⟨j,bound,path⟩ := g.path
  have rest := next p args inner arrived f mid o rs pre post kept abi rax times current charge c u g
  exact (CallsInvariant.steps (fun h => h "chat" _ s.back _ ForwardSite.lookup (by cases s <;> rfl)) path rest).mono (by omega)

end ProvableZdr.Llama2c.ChatLoop.Guide
