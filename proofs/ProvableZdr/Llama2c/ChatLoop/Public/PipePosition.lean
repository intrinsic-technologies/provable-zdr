import ProvableZdr.Llama2c.ChatLoop.Output.ModelReturn
import ProvableZdr.Llama2c.ChatLoop.Public.PipePaths

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Loop Musl.Stdio Mallocng
open Compute.Greedy (Site)

/-- The concrete facts needed to turn one pipe-backed model visit into the
    abstract formatter and scanner admission used by `Loop.modelToLimit`.
    `memory` is the abstract FILE/input view at the same store as `pipe`.
    `state` transports the abstract loop state returned by the output row to
    the pipe-aware induction state, retaining the actual device charge and
    timer epoch. -/
structure PositionAdmission {K : Knows} {L : Lifting Img.image K} {α : Type}
    (a : Activation) (st : Frames) (obs : KernelState → Decision → List α)
    (base : List α) (tokens : BitVec 64) (s : Site) (pos : Nat) (fresh : Bool)
    (acc : List α) (v : Regs) (m prior : KernelData) (H : Mallocng.HeapState)
    (phase : Musl.Stdio.InputPhase) (pipePhase : ChatInputPhase) (epoch : KernelData) (user : List UInt8)
    {arrays : Compute.Forward.Run.Arrays} {writes : List Range}
    {B : Musl.Fmt.ScanCall → Nat} (b : Nat) : Type where
  memory : MemoryAt (a.loop tokens) m H phase
  forward : ForwardSite.Input s v m arrays writes
  apart : Musl.Stdio.StackApart m a.files ([(word v 4-8,8)]++writes)
  stack : word v 4 = Alloc.sp a.caller
  sampler : word v 13 = word a.caller.args 2
  controls : savedControls v = savedControls a.caller.args
  df : v[22].get 1 = 0
  count : Assistant.length v = memLoad m (Alloc.sp a.caller + 92) 32
  index : (Assistant.index v).toNat ≤ (Assistant.length v).toNat
  forced : fresh = true → (Assistant.index v).toNat < (Assistant.length v).toNat
  spent : Musl.Stdio.outputUsed a.session prior ≤ prefixLimit pos
  guide : Musl.Stdio.outputUsed a.session m ≤ Musl.Stdio.outputUsed a.session prior + guideBytes pos fresh
  writesSafe : WriteLayout (a.loop tokens) H ([(word v 4-8,8)]++writes)
  persistent : KernelData → Prop
  retain : ∀ store, KeptBytes m store ([(word v 4-8,8)]++writes) → persistent store
  history : HistoryRule
  scanner : ∀ x, Decode.Scan.Checked x → Decode.Scan.Runs x (B x)
  scanBudget : Nat
  printBudget : Nat
  flushBudget : Nat
  layout : ∀ out store, ForwardSite.Sampled s v out m →
    KeptBytes m store ([(word v 4-8,8)]++writes) →
    InputWindow a.session H a.files phase store →
    OutputLayout (K:=K) a.tid obs
      (CallsEnd Img.image outcomes a st a.tid obs base · · K) acc s out store
      (word a.caller.args 6) (memLoad store (word a.caller.args 6) 64)
      a.session H a.files phase B scanBudget printBudget flushBudget
      (fun k => storedCount (a.loop tokens) H (Assistant.length v) k ∧ persistent k) history
  pipe : PipeMemoryAt a.launch (a.loop tokens) m H pipePhase epoch user
  pipeSpent : Loop.pipeSpent a.launch m ≤ prefixLimit pos + guideBytes pos fresh
  state : ∀ (out w : Regs) (store : KernelData) (rs : List (KernelState × Decision)),
    ForwardSite.Sampled s v out m → AtLimit s out w →
    State (a.loop tokens) (pos+1) w store →
    PipeState a.launch (a.loop tokens) (pos+1) w store
  next : ∀ (out w : Regs) (store : KernelData) (rs : List (KernelState × Decision)),
    ForwardSite.Sampled s v out m → AtLimit s out w →
    PipeState a.launch (a.loop tokens) (pos+1) w store →
    persistent store → history.holds rs →
    CallsSegment L a.tid obs (CallsEnd Img.image outcomes a st a.tid obs base · · K) b
      (acc++callsObserved obs rs) (atAction s .next w store st)

/-- Execute one sampled-token row and leave the continuation at the next
    loop test. The byte bound is charged at the actual pipe store. -/
theorem position {cost : Costs} {K : Knows} {L : Lifting Img.image K} {st : Frames}
    {a : Activation}
    {α : Type} {obs : KernelState → Decision → List α} {base : List α}
    {tokens s pos fresh acc v m H phase pipePhase epoch user b}
    {arrays : Compute.Forward.Run.Arrays} {writes : List Range} {B : Musl.Fmt.ScanCall → Nat}
    (selected : Selected (a.loop tokens) s pos fresh v m)
    (facts : PositionAdmission (K:=K) (L:=L) (arrays:=arrays) (writes:=writes) (B:=B)
      a st obs base tokens s pos fresh acc v m
      (a.caller.mem) H phase pipePhase epoch user b)
    (logged : Logged obs base acc)
    (limit : pos < 512) :
    CallsSegment L a.tid obs (CallsEnd Img.image outcomes a st a.tid obs base · · K)
      (modelBudget + max 167 (facts.scanBudget + facts.printBudget + facts.flushBudget + 67) + b) acc
      ((ForwardSite.block s v m).withStack st) := by
  let c := a.loop tokens
  have _physicalFee := facts.pipeSpent
  have run := Loop.modelToLimit (K:=K) (L:=L) (obs:=obs)
    (Q:=(CallsEnd Img.image outcomes a st a.tid obs base · · K)) (acc:=acc) c st
    facts.forward selected.position (by exact facts.memory) facts.apart facts.stack facts.sampler
    facts.controls facts.df facts.count selected.indexBound facts.forced facts.spent facts.guide
    facts.writesSafe facts.persistent facts.retain facts.history facts.scanner facts.scanBudget
    facts.printBudget facts.flushBudget b facts.layout
    (fun out w store rs sample lim state live log => by
      have pipeState := facts.state out w store rs sample lim state
      exact facts.next out w store rs sample lim pipeState live log)
  exact run

end ProvableZdr.Llama2c.ChatLoop.Public
