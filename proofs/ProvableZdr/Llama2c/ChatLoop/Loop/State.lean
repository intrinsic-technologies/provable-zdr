import ProvableZdr.Llama2c.ChatLoop.Loop.Registers
import ProvableZdr.Llama2c.ChatLoop.Output.Trailing

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio
/-- Fixed addresses and resources for one invocation of chat, including the
    token array allocated before reading the first prompt. -/
structure Context where
  caller : Call
  tokens : BitVec 64
  env : Mallocng.HeapEnv
  session : Session
  files : List OpenFileSlot
  tid : Tid
  heapFacts : KernelData → Mallocng.HeapState → Prop := fun _ _ => True

/-- Memory at the loop test. Encode may change the heap and advance stdin
    from the VEOF marker to sticky EOF. The caller stack slots stay fixed. -/
structure Storage (c : Context) (m : KernelData) (H : Mallocng.HeapState)
    (timerState : KernelData → Prop := NoArmedTimer) (user : List UInt8 := c.session.userLine) : Prop where
  room : Musl.Fmt.Region m (Alloc.sp c.caller - 8) 2392
  steps : memLoad m (Alloc.sp c.caller + 44) 32 = 512
  saves : Output.Epilogue.Saved c.caller m
  array : memLoad m (Alloc.sp c.caller + 8) 64 = c.tokens
  transformer : memLoad m (Alloc.sp c.caller + 24) 64 = word c.caller.args 7
  tokenizer : memLoad m (Alloc.sp c.caller + 32) 64 = word c.caller.args 6
  previousUser : memLoad m (Alloc.sp c.caller + 16) 64 = Alloc.sp c.caller + 656
  rendered : memLoad m (Alloc.sp c.caller + 48) 64 = Alloc.sp c.caller + 1168
  format : memLoad m (Alloc.sp c.caller + 56) 64 = Alloc.sp c.caller + 96
  allocated : (c.tokens, 4608) ∈ H.allocs
  heap : Mallocng.HeapInv c.env m H
  sys : Mallocng.HeapSys m
  injective : AllInjective m
  quiet : timerState m
  userText : CString m (Alloc.sp c.caller + 656) user
  arrayRead : Readable m c.tokens 4608
  capacity : (memLoad m (Alloc.sp c.caller + 92) 32).toNat ≤ 1152
  tokensValid : Assistant.Tokens m c.tokens (memLoad m (Alloc.sp c.caller + 92) 32).toNat

/-- Data outside a position's write footprint that the next token choice and
    final teardown will reuse. Encode may change the count before this phase. -/
def storedCount (c : Context) (H : Mallocng.HeapState) (n : BitVec 32) (store : KernelData) : Prop :=
  Storage c store H ∧ memLoad store (Alloc.sp c.caller+92) 32 = n

structure MemoryAt (c : Context) (m : KernelData) (H : Mallocng.HeapState) (phase : InputPhase) : Prop
    extends Storage c m H where
  input : InputWindow c.session H c.files phase m
  phaseAfterPrompt : phase = .marker ∨ phase = .eof
  task : CallsTaskEntry m c.tid

/-- Facts shared by the limit test, both loop heads, and the final newline.
    The model position lives in a different register on the unrolled first copy. -/
structure State (c : Context) (pos : Nat) (v : Regs) (m : KernelData)
    (memoryAt : KernelData → Prop := fun store => ∃ H phase, MemoryAt c store H phase)
    (outputAt : KernelData → Nat := outputUsed c.session) : Prop where
  memory : memoryAt m
  stack : word v 4 = Alloc.sp c.caller
  sampler : word v 13 = word c.caller.args 2
  controls : savedControls v = savedControls c.caller.args
  df : v[22].get 1 = 0
  count : Assistant.length v = memLoad m (Alloc.sp c.caller + 92) 32
  indexBound : (Assistant.index v).toNat ≤ (Assistant.length v).toNat
  nextToken : (word v 15).toNat < 32000
  spent : outputAt m ≤ prefixLimit pos

private theorem State.transport {c pos v w m memoryAt outputAt} (h : State c pos v m memoryAt outputAt)
    (sp : w[4]=v[4]) (bx : w[3]=v[3]) (count : w[12]=v[12])
    (sam : w[13]=v[13]) (token : w[15]=v[15]) (ctrl : savedControls w=savedControls v)
    (df : w[22]=v[22]) : State c pos w m memoryAt outputAt := by
  have len : Assistant.length w=Assistant.length v := congrArg (fun r : Value => (r.get 64).setWidth 32) count
  have idx : Assistant.index w=Assistant.index v := congrArg (fun r : Value => (r.get 64).setWidth 32) bx
  exact { h with
    stack := (congrArg (Value.get 64) sp).trans h.stack
    sampler := (congrArg (Value.get 64) sam).trans h.sampler
    controls := ctrl.trans h.controls
    df := df ▸ h.df
    count := len.trans h.count
    indexBound := idx ▸ len ▸ h.indexBound
    nextToken := by unfold word; rw [token]; exact h.nextToken }

theorem State.advanced {c pos s v w m memoryAt outputAt} (h : State c pos v m memoryAt outputAt) (step : Output.Limit.Advanced s v w) :
    State c pos w m memoryAt outputAt :=
  h.transport step.stack step.bx step.length step.sampler step.token step.controls step.df

theorem State.finished {c pos v w m memoryAt outputAt} (h : State c pos v m memoryAt outputAt) (kept : Keep v w) (df : w[22]=v[22]) :
    State c pos w m memoryAt outputAt := by
  obtain ⟨bx, sp, _, count, sampler, _, token, ctrl⟩ := kept
  exact h.transport sp bx count sampler token ctrl df

theorem State.boundWord {c pos v m} (h : State c pos v m) :
    Readable m (word v 4+44) 4 ∧ memLoad m (word v 4+44) 32=512 := by
  obtain ⟨H, phase, mem⟩ := h.memory
  rw [h.stack]
  have addr : Alloc.sp c.caller-8+BitVec.ofNat 64 52 = Alloc.sp c.caller+44 := by bv_omega
  exact ⟨addr ▸ mem.room.readAt 52 4 (by decide) (by decide), mem.steps⟩

end ProvableZdr.Llama2c.ChatLoop.Loop
