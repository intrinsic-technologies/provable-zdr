import ProvableZdr.Llama2c.ChatLoop.Prompt.PipeGuide
import ProvableZdr.Llama2c.ChatLoop.Prompt.PipeReturn
import LinuxUserProofs.VM.CallCompose

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Musl.Stdio

/-- Native read-loop admission for one visit, beginning at the block reached
    by the concrete guide. The continuation sees the actual fgets return and
    suffix, including a NULL before either initial prompt or on a later turn. -/
def ReadAtGatewayPost {K : Knows} (L : Lifting Img.image K) {α : Type}
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    {l owns input site s v st c u} (_gateway : Guide.PipeGateway l owns input site s v st c u)
    (allowed : List (KernelState × Decision) → KernelState → X86Proofs.CFG.Output Value KernelData Reg.count → ChatInputPhase → Prop) (cost : Nat) (acc : List α) : Prop :=
  ∀ b, (∀ replies (after : KernelState) (out : X86Proofs.CFG.Output Value KernelData Reg.count) phase, allowed replies after out phase → c.Returns out → out.store = after.external →
    Guide.PipeReadResult l {s with external := c.mem} after (Fgets.dest c) (word out.values 0) input phase →
    CallsSegment L l.tid obs Q b (acc++callsObserved obs replies) (Guide.LineCall.result site out.values out.store st)) →
  CallsSegment L l.tid obs Q (cost+b) acc (Fgets.block 17 Img.Fn.fgets.b17 u (Fgets.pushed c) (Guide.readFrames site st))

theorem ReadAtGatewayPost.fromGuide {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {l owns input site s v st c u allowed cost acc} {gateway : Guide.PipeGateway l owns input site s v st c u}
    (read : ReadAtGatewayPost L obs Q gateway allowed cost acc) (b : Nat)
    (next : ∀ replies (after : KernelState) (out : X86Proofs.CFG.Output Value KernelData Reg.count) phase, allowed replies after out phase → c.Returns out → out.store = after.external →
      Guide.PipeReadResult l {s with external := c.mem} after (Fgets.dest c) (word out.values 0) input phase →
      CallsSegment L l.tid obs Q b (acc++callsObserved obs replies) (Guide.LineCall.result site out.values out.store st)) :
    CallsSegment L l.tid obs Q (25+cost+b) acc (Guide.after site v s.external st) := by
  obtain ⟨j,bound,path⟩ := gateway.path
  apply (CallsInvariant.steps (fun loc => ?_) path (read b next)).mono (by omega)
  exact loc "chat" _ site.back _ ForwardSite.lookup (by cases site <;> rfl)

abbrev ReadAtGateway {K : Knows} (L : Lifting Img.image K) {α : Type}
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    {l owns input site s v st c u} (_gateway : Guide.PipeGateway l owns input site s v st c u)
    (allowed : List (KernelState × Decision) → Prop) (cost : Nat) (acc : List α) : Prop :=
  ReadAtGatewayPost L obs Q _gateway (fun rs _ _ _ => allowed rs) cost acc

theorem ReadAtGateway.fromGuide {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {l owns input site s v st c u allowed cost acc} {gateway : Guide.PipeGateway l owns input site s v st c u}
    (read : ReadAtGateway L obs Q gateway allowed cost acc) (b : Nat)
    (next : ∀ replies (after : KernelState) (out : X86Proofs.CFG.Output Value KernelData Reg.count) phase, allowed replies → c.Returns out → out.store = after.external →
      Guide.PipeReadResult l {s with external := c.mem} after (Fgets.dest c) (word out.values 0) input phase →
      CallsSegment L l.tid obs Q b (acc++callsObserved obs replies) (Guide.LineCall.result site out.values out.store st)) :
    CallsSegment L l.tid obs Q (25+cost+b) acc (Guide.after site v s.external st) :=
  ReadAtGatewayPost.fromGuide read b next

end ProvableZdr.Llama2c.ChatLoop.Public

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Musl.Stdio

structure TrimLayout (site : Guide.Site) (v : Regs) (m : KernelData) (p : Ptr) : Prop where
  nonzero : p ≠ 0
  pointer : Guide.LineCall.pointer site v m = p
  slot : Musl.Fmt.Region m (word v 4-8) 8
  localWord : Readable m (word v 4+16) 8
  apart : Apart m p 512 (word v 4-8) 8
  fileApart : ∀ j < 512, ∀ off ∈ ([8,16] : List Nat),
    ∀ w ∈ ([(word v 4-8,8),(p+BitVec.ofNat 64 j,1)] : List Range),
      Apart m (stdin+BitVec.ofNat 64 off) 8 w.1 w.2
  bufferApart : ∀ j < 512, ∀ i, (field m stdin 8 64).toNat+i < (field m stdin 16 64).toNat →
    ∀ w ∈ ([(word v 4-8,8),(p+BitVec.ofNat 64 j,1)] : List Range),
      Apart m (field m stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2
  read : Readable m p 512
  sentinel : word v 0 = 0 → Prompt.Sentinel m p

/-- Run the caller's trim or EOF branch in the same counted segment as the
    pipe read. The continuation receives the bytes in the physical buffer. -/
theorem ReadAtGatewayPost.trimmed {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {l owns input site s v st c u allowed cost acc} {gateway : Guide.PipeGateway l owns input site s v st c u}
    (read : ReadAtGatewayPost L obs Q gateway allowed cost acc) (b : Nat)
    (trim : ∀ replies (after : KernelState) (out : X86Proofs.CFG.Output Value KernelData Reg.count) phase,
      allowed replies after out phase → c.Returns out → out.store = after.external →
      Guide.PipeReadResult l {s with external := c.mem} after (Fgets.dest c) (word out.values 0) input phase →
      TrimLayout site out.values out.store (Fgets.dest c))
    (next : ∀ replies (after : KernelState) (out : X86Proofs.CFG.Output Value KernelData Reg.count) phase w n (bytes : List UInt8),
      allowed replies after out phase → c.Returns out → out.store = after.external →
      Guide.PipeReadResult l {s with external := c.mem} after (Fgets.dest c) (word out.values 0) input phase →
      StepsLe Img.image (5*511+31) (Guide.LineCall.result site out.values out.store st) (Guide.Strip.block site .next w n st) →
      word w 4 = word out.values 4 → w[22] = out.values[22] → bytes.length < 512 → CString n (Fgets.dest c) bytes →
      (word out.values 0 ≠ 0 → input = (bytes ++ [10]) ++ phase.remaining l) →
      Guide.TrimReturn site out.values w out.store n (Fgets.dest c) bytes →
      ChatInputAt l {after with external := n} phase →
      CallsSegment L l.tid obs Q b (acc++callsObserved obs replies) (Guide.Strip.block site .next w n st)) :
    CallsSegment L l.tid obs Q (25+cost+(5*511+31+b)) acc (Guide.after site v s.external st) := by
  apply read.fromGuide
  intro rs after out phase ok ret store result
  have layout := trim rs after out phase ok ret store result
  rw [store] at layout
  obtain ⟨w,n,bytes,steps,fit,str,split,rsp,flags,trimmed,window⟩ := result.toCaller site out.values st
    layout.nonzero layout.pointer layout.slot layout.localWord layout.apart layout.fileApart layout.bufferApart layout.read layout.sentinel
  rw [← store] at steps trimmed
  have rest := next rs after out phase w n bytes ok ret store result steps rsp flags fit str split trimmed window
  obtain ⟨j,bound,path⟩ := steps
  have loc : ExpiryLocalImage Img.image → ExpiryLocal Img.code (Guide.LineCall.result site out.values out.store st).cursor.body :=
    fun h => h "chat" _ site.readBack _ ForwardSite.lookup (by cases site <;> rfl)
  exact (CallsInvariant.steps loc path rest).mono (by omega)

theorem ReadAtGateway.trimmed {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {l owns input site s v st c u allowed cost acc} {gateway : Guide.PipeGateway l owns input site s v st c u}
    (read : ReadAtGateway L obs Q gateway allowed cost acc) (b : Nat)
    (trim : ∀ replies (after : KernelState) (out : X86Proofs.CFG.Output Value KernelData Reg.count) phase,
      allowed replies → c.Returns out → out.store = after.external →
      Guide.PipeReadResult l {s with external := c.mem} after (Fgets.dest c) (word out.values 0) input phase →
      TrimLayout site out.values out.store (Fgets.dest c))
    (next : ∀ replies (after : KernelState) (out : X86Proofs.CFG.Output Value KernelData Reg.count) phase w n (bytes : List UInt8),
      allowed replies → c.Returns out → out.store = after.external →
      Guide.PipeReadResult l {s with external := c.mem} after (Fgets.dest c) (word out.values 0) input phase →
      StepsLe Img.image (5*511+31) (Guide.LineCall.result site out.values out.store st) (Guide.Strip.block site .next w n st) →
      word w 4 = word out.values 4 → w[22] = out.values[22] → bytes.length < 512 → CString n (Fgets.dest c) bytes →
      (word out.values 0 ≠ 0 → input = (bytes ++ [10]) ++ phase.remaining l) →
      Guide.TrimReturn site out.values w out.store n (Fgets.dest c) bytes →
      ChatInputAt l {after with external := n} phase →
      CallsSegment L l.tid obs Q b (acc++callsObserved obs replies) (Guide.Strip.block site .next w n st)) :
    CallsSegment L l.tid obs Q (25+cost+(5*511+31+b)) acc (Guide.after site v s.external st) :=
  ReadAtGatewayPost.trimmed read b trim next

end ProvableZdr.Llama2c.ChatLoop.Public
