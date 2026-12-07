import ProvableZdr.Llama2c.ChatLoop.Loop.Game
import ProvableZdr.Llama2c.ChatLoop.Loop.PipeState
import ProvableZdr.Llama2c.ChatLoop.Loop.Finish
import ProvableZdr.Llama2c.ChatLoop.Alloc.Game
import ProvableZdr.Llama2c.Basic.Contracts
import ProvableZdr.Llama2c.ChatLoop.Public.Remaining
import ProvableZdr.Llama2c.ChatLoop.Public.ChatBack
import ProvableZdr.Llama2c.Calls.Window
import ProvableZdr.Llama2c.Img.Instrs

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Musl.Stdio Mallocng

abbrev Replies := List (KernelState × Decision)
abbrev Frames := List (Frame KernelData)

structure Costs where
  scanner : Musl.Fmt.ScanCall → Nat
  scan : Nat
  print : Nat
  flush : Nat
  initialPrompt : Nat
  laterPrompt : Nat

structure Activation where
  caller : Call
  launch : Composition.Launch
  tid : Tid
  session : Session
  files : List OpenFileSlot
  env : HeapEnv
  initialHeap : HeapState
  tp : BitVec 64
  checkpoint : Range
  allocationKeep : List Range
  finalKeep : List Range
  persistent : KernelData → Prop
  exit : Tid → Thread KernelData → Replies → Prop
  fault : Knows → Tid → Thread KernelData → Replies → Prop
  heapFacts : KernelData → HeapState → Prop := fun _ _ => True

def Activation.loop (a : Activation) (tokens : BitVec 64) : Loop.Context :=
  ⟨a.caller,tokens,a.env,a.session,a.files,a.tid,a.heapFacts⟩

def history : HistoryRule where
  holds rs := ∀ r∈rs, replyRule r
  empty := by simp
  append x y _ h := (List.mem_append.mp h).elim (x _) (y _)

def Logged {α : Type} (obs : KernelState → Decision → List α) (base acc : List α) : Prop :=
  ∃ rs : Replies, history.holds rs ∧ acc=base++callsObserved obs rs

theorem Logged.append {α : Type} {obs : KernelState → Decision → List α} {base acc : List α} {rs}
    (a : Logged obs base acc) (b : history.holds rs) : Logged obs base (acc++callsObserved obs rs) := by
  obtain ⟨xs,a,rfl⟩ := a
  exact ⟨xs++rs,history.append a b,by simp only [callsObserved,List.flatMap_append,List.append_assoc]⟩

/-- The last free consumed the actual token pointer. Its full allocator post
    exposes the new heap, the surviving live bytes, every caller keep range,
    and any pre-free state facts carried into the tail free. -/
structure Normal (a : Activation) (o : Out) (rs : Replies)
    (spent : KernelData → Nat := Loop.pipeSpent a.launch)
    (beforeFree : Call → HeapState → Prop := fun c prior =>
      a.persistent c.mem ∧
        PipeStdioInv a.launch (FileHeap.owns prior) a.files { a.launch.initial with external := c.mem } ∧
        HeapInv a.env c.mem prior ∧
        c.rsp = a.caller.rsp) : Prop where
  returned : a.caller.Returns o
  history : history.holds rs
  bounded : spent o.store≤Spec.Llama2c.outMax
  remaining : RemainingInput a.launch o.store
  mainFrame : ∃ (c : Call) (prior : HeapState) (tokens : BitVec 64) (earlier io : Replies) (H : HeapState) (t : Llama2c.BuildTokenizer.Tables) (sorted : BitVec 64),
    rs = earlier ++ io ∧ (tokens,4608) ∈ prior.allocs ∧ word c.args 7 = tokens ∧
    HeapTrace c.mem.current replyRule io ∧ HeapPost ⟨c,a.env,prior,a.tp,a.finalKeep⟩ o H freeScratch none ∧
    H.allocs = prior.allocs.filter (·.1 != word c.args 7) ∧ BytesKept c.mem o.store H.allocs ∧
    MainFrame a.env a.session.ckpt a.tp H o t sorted ∧ beforeFree c prior

theorem Normal.free {a o rs spent beforeFree} (post : Normal a o rs spent beforeFree) :
    ∃ (c : Call) (H : HeapState) (tokens : BitVec 64) (earlier io : Replies), rs=earlier++io ∧ (tokens,4608)∈H.allocs ∧
      word c.args 7=tokens ∧ (freeSpec replyRule).post ⟨c,a.env,H,a.tp,a.finalKeep⟩ o io := by
  obtain ⟨c,prior,tokens,earlier,io,H,_,_,split,owned,arg,trace,hp,allocs,kept,_,_⟩ := post.mainFrame
  exact ⟨c,prior,tokens,earlier,io,split,owned,arg,trace,H,hp,allocs,kept⟩

/-- Only the endpoints are used below to admit the localized prompt and FILE
    paths. The public precondition is defined after those admissions. -/
noncomputable def outcomes : CallsSpec true where
  Ctx := Activation
  pre _ _ _ := True
  post := fun a o rs => Normal a o rs
  exit a := a.exit
  fault K a := a.fault K
  faultMap := some Img.instrs.knows

noncomputable abbrev finishCost := 161+(Epilogue.freeBudget replyRule+9)
def Costs.position (c : Costs) := Loop.positionBudget c.scan c.print c.flush
noncomputable def Costs.loop (c : Costs) := c.position+Loop.remainingBudget (c.laterPrompt+c.position) finishCost 511
noncomputable def Costs.total (c : Costs) :=
  callsBudget Img.image "malloc" (mallocSpec replyRule) 0 + (c.initialPrompt+c.loop) + 23

structure Entry (a : Activation) (spent : KernelData → Nat := outputUsed a.session) : Prop where
  current : a.caller.mem.current=some a.tid
  room : Alloc.Room a.caller
  code : a.env.code=Img.code
  steps : (word a.caller.args 9).setWidth 32=512
  system : word a.caller.args 8=0
  user : word a.caller.args 1=0
  heap : HeapPre (Alloc.heap a.caller a.env a.initialHeap a.tp a.checkpoint a.allocationKeep)
    (Alloc.args a.caller) (Alloc.stored a.caller)
  high : 0x419000≤(Alloc.sp a.caller).toNat
  apart : ∀ e∈Img.code, NumDisjoint (e.1,1) (Alloc.sp a.caller,2384)
  pushApart : ∀ e∈Img.code, NumDisjoint (e.1,1) (Alloc.sp a.caller-8,8)
  emptyOutput : spent a.caller.mem≤prefixLimit 0
  keepStreams : ∀ p∈[stdin,stdout,stderr], (p,Musl.Stdio.fileBytes)∈a.finalKeep

/-- The geometry for the last stdout call, the chronological validity of its
    replies and the returned heap's admission of the tail free. -/
structure Last (a : Activation) (tokens : BitVec 64) (v : Regs) (m : KernelData) : Prop where
  apart : StackApart m a.files [(Alloc.sp a.caller-8,8)]
  layout : ∀ H phase, Loop.MemoryAt (a.loop tokens) m H phase →
    ∀ p, Newline.Args .trailing v m p → InputWindow a.session H a.files phase p.mem →
    Newline.Layout p a.session a.files ∧ (∀ off ∈ [8,16], Newline.Protected p (stdin+off) 8) ∧
    (∀ off, Epilogue.watched off → Newline.Protected p (Alloc.sp a.caller+BitVec.ofNat 64 off) 8)
  admission : ∀ H phase, Loop.MemoryAt (a.loop tokens) m H phase → ∀ p o rs c, Newline.Args .trailing v m p →
    Newline.Result p o rs → o.values[22]=v[22] → InputWindow a.session H a.files phase o.store →
    Epilogue.Tail a.caller c o.values o.store tokens → HeapPre ⟨c,a.env,H,a.tp,a.finalKeep⟩ c.args c.mem freeScratch none
  remainingAtFree : ∀ H phase, Loop.MemoryAt (a.loop tokens) m H phase → ∀ p printed io c,
    Newline.Args .trailing v m p → Newline.Result p printed io →
    Epilogue.Tail a.caller c printed.values printed.store tokens →
    RemainingAtFree a.launch ⟨c,a.env,H,a.tp,a.finalKeep⟩
  frameAfterFree : ∀ H phase, Loop.MemoryAt (a.loop tokens) m H phase → ∀ p printed io c o J,
    Newline.Args .trailing v m p → Newline.Result p printed io →
    Epilogue.Tail a.caller c printed.values printed.store tokens →
    HeapPost ⟨c,a.env,H,a.tp,a.finalKeep⟩ o J freeScratch none →
    J.allocs = H.allocs.filter (·.1 != tokens) → BytesKept c.mem o.store J.allocs →
    ∃ t sorted, MainData a.env a.session.ckpt J o t sorted
  newlineHistory : ∀ p o rs, Newline.Args .trailing v m p → Newline.Result p o rs → history.holds rs

end ProvableZdr.Llama2c.ChatLoop.Public
