import ProvableZdr.Llama2c.ChatLoop.Public.State
import ProvableZdr.Llama2c.ChatLoop.Loop.Encode
import ProvableZdr.Llama2c.ChatLoop.Prompt.MarkerGame
import ProvableZdr.Llama2c.ChatLoop.Prompt.StickyGame
import ProvableZdr.Llama2c.ChatLoop.Prompt.SystemGame
import ProvableZdr.Llama2c.ChatLoop.Prompt.UserGame

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Loop Musl.Stdio Mallocng

/-- Contracts and uniform prices for the callees used between model positions. -/
structure PromptCalls (s : Session) where
  dry : FnSpec KernelData
  dryCost : dry.Ctx → Nat
  dryRun : SatisfiesWithin Img.image "printf_core" dry dryCost
  printLimit : Nat
  sprintfCost : Musl.Fmt.PrintCall → Nat
  sprintfLimit : Nat
  sprintfRun : Musl.Fmt.Print.SprintfObligation sprintfCost
  sprintfPrice : ∀ (again : Bool) c, Musl.Fmt.Print.SprintfEntry c →
    c.format=(Guide.template again s.systemLine).format →
    c.first=Prompt.firstArg (Guide.template again s.systemLine) s.systemLine s.userLine →
    c.second=s.userLine → sprintfCost c≤sprintfLimit
  lineCost : List UInt8 → Nat
  lineRead : ∀ bytes, bytes=s.systemLine ∨ bytes=s.userLine →
    CallsBudgetAt Img.image "fgets" (Guide.readerSpec true (Fgets.promptSpec bytes) Fgets.Prompt.caller) 0 (lineCost bytes)
  markerCost : Nat
  markerRead : CallsBudgetAt Img.image "fgets" (Guide.readerSpec true Fgets.markerSpec Fgets.Marker.caller) 0 markerCost
  encoder : CallsSpec true
  encodeLimit : Nat
  encodeCost : Nat
  encodeRun : CallsBudgetAt Img.image "encode" encoder encodeLimit encodeCost

noncomputable def PromptCalls.guideCost {s} (d : PromptCalls s) (site : Guide.Site) :=
  d.printLimit+StdoutCore.budget s (.piece site.literal site.bytes) d.printLimit+139

noncomputable def PromptCalls.toCount {s} (d : PromptCalls s) :=
  d.encodeCost+d.printLimit+StdoutCore.budget s .assistant d.printLimit+133

noncomputable def PromptCalls.userCost {s} (d : PromptCalls s) :=
  d.lineCost s.userLine+5*(s.userLine.length+1)+d.sprintfLimit+63+d.toCount

noncomputable def PromptCalls.firstCost {s} (d : PromptCalls s) :=
  d.guideCost .system+(d.lineCost s.systemLine+5*(s.systemLine.length+1)+34)+(d.guideCost .first+d.userCost)

noncomputable def PromptCalls.againCost {s} (d : PromptCalls s) :=
  d.guideCost .again+max (d.markerCost+d.sprintfLimit+34) (d.sprintfLimit+113)+d.toCount

/-- Normal results at the six-argument encode CALL. B4 supplies the stored
    arrays, count and real returned heap. Chat supplies the count-entry registers. -/
structure EncoderResult (a : Activation) (tokens : BitVec 64) (call : Call) (o : Out) (rs : Replies) : Prop where
  abi : call.Returns o
  trace : history.holds rs
  charge : outputUsed a.session o.store≤outputUsed a.session call.mem
  df : o.values[22].get 1=0
  two : 2≤(memLoad o.store (Alloc.sp a.caller+92) 32).toNat
  room : Musl.Fmt.Region o.store (word o.values 4-232) 232
  apart : StackApart o.store a.files [(word o.values 4-8,8)]
  memory : ∃ H phase, MemoryAt (a.loop tokens) o.store H phase ∧ a.persistent o.store

/-- Admission of a single reached encoder activation and its post-encode
    variadic printf. Exit and fault refer to the original call history. -/
def EncodeAt {K : Knows} {α : Type} (a : Activation) (tokens : BitVec 64) (d : PromptCalls a.session)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop) (acc : List α)
    (again : Bool) (call : Call) : Prop :=
  ∃ x : d.encoder.Ctx, d.encoder.size x≤d.encodeLimit ∧ d.encoder.pre x call.args call.mem ∧
    (∀ o rs, d.encoder.post x o rs → EncoderResult a tokens call o rs) ∧
    (∀ o rs, d.encoder.post x o rs → ∀ H phase, MemoryAt (a.loop tokens) o.store H phase → a.persistent o.store →
      ∀ p, Assistant.Passed again o.values o.store p → InputWindow a.session H a.files phase p.mem →
        GuideCost.Ready (K:=K) a.tid obs Q (acc++callsObserved obs rs) d.dryCost p a.session H a.files phase .assistant
          (fun k => storedCount (a.loop tokens) H (memLoad o.store (Alloc.sp a.caller+92) 32) k ∧ a.persistent k)
          history d.printLimit) ∧
    (∀ u rs, Calls.Stopped Img.image a.tid u → d.encoder.exit x a.tid u rs → Q (acc++callsObserved obs rs) u) ∧
    (∀ u rs, d.encoder.StoreFaultEvidence K Img.image a.tid u → d.encoder.fault K x a.tid u rs → Q (acc++callsObserved obs rs) u)

structure CallerRegs (a : Activation) (v : Regs) : Prop where
  stack : word v 4=Alloc.sp a.caller
  sampler : word v 13=word a.caller.args 2
  controls : savedControls v=savedControls a.caller.args

theorem CallerRegs.afterRead {a v w} (before : CallerRegs a v) (read : Guide.ReadRegisters v w) : CallerRegs a w :=
  ⟨read.stack.trans before.stack,read.sampler.trans before.sampler,read.controls.trans before.controls⟩

/-- At the actual hardware handoff, derive the two register variants from
    the instruction sequence and the encoder ABI before calling the induction. -/
theorem EncodeAt.count {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {a tokens d site v m bytes} {c : Call} {pos : Nat}
    (admits : EncodeAt (K:=K) a tokens d obs Q acc (Prompt.Encode.repeated site) c)
    (handoff : Prompt.Encode.Handoff site v m c.args c.mem bytes) (regs : CallerRegs a v)
    (position : (if Prompt.Encode.repeated site then ((word v 5).setWidth 32).toNat else 0)=pos)
    (array : word c.args 8=tokens) (task : CallsTaskEntry c.mem a.tid) (st : Frames) (b : Nat)
    (next : ∀ w k H phase rs, CountEntry (a.loop tokens) (Prompt.Encode.repeated site) pos w k →
      MemoryAt (a.loop tokens) k H phase → a.persistent k → history.holds rs →
      outputUsed a.session k≤outputUsed a.session c.mem+11 →
      CallsSegment L a.tid obs Q b (acc++callsObserved obs rs) (Assistant.count (Prompt.Encode.repeated site) w k st)) :
    let t := Prompt.Encode.called (Prompt.Encode.repeated site) c.args c.mem
    CallsSegment L a.tid obs Q (d.toCount+b) acc (t.withStack (t.stack++st)) := by
  obtain ⟨x,size,pre,normal,layout,stop,fault⟩ := admits
  apply encodeToCount d.encodeRun d.dryRun (a.loop tokens) c x _ pos st size pre handoff.returnWord task a.persistent history
    (b:=b) (next:=next) (layout:=layout) (stop:=stop) (fault:=fault)
  intro o rs post
  have result := normal o rs post
  exact ⟨result.abi,result.trace,result.charge,
    countFromHandoff handoff position regs.stack regs.sampler regs.controls (handoff.tokens.symm.trans array)
      result.abi result.df result.two,result.room,result.apart,result.memory⟩

end ProvableZdr.Llama2c.ChatLoop.Public
