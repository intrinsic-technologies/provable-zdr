import ProvableZdr.Llama2c.Game.Cuts
import ProvableZdr.Llama2c.Img.Link
import ProvableZdr.Mallocng.Budget.History

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86Proofs LinuxUser LinuxUserProofs ProvableZdr.Spec ProvableZdr.Spec.Llama2c Mallocng

/-- Use the ELF and stack layout that loaded this child. -/
noncomputable def heapEnv (l : Launch) : HeapEnv :=
  let p := l.ok.loaded.choose
  let choice := l.ok.loaded.choose_spec.choose
  let stack := Loader.layout p input l.launch choice
  ⟨Llama2c.Img.code, [(0x400000,0x190), (0x401000,0x11056), (0x413000,0x2de8),
    (0x416fa0,0x1220), (0x418060,0x150), (BitVec.ofNat 64 stack.bottom,stack.top-stack.bottom)]⟩

/-- Definitionally  emptyHeap at the physical launch census. -/
def firstHeap (l : Launch) : HeapState where
  ctx := ⟨0,0,0,0,0,0,0⟩
  areas := []
  metas := []
  frees := []
  rings := fun _ => []
  slots := []
  regions := []
  dataBase := spaceDataPages (Memory.space l.initial.external)

abbrev atPrefix (l : Launch) (ds : List Decision) := (Ladder.trace P l.initial ds).state

def publicRequest (s : KernelState) (pc : BitVec 64) : Option (Option Nat) :=
  if pc = 0x40639d then some (some (reg s .rdi).toNat)
  else if pc = 0x406040 then some (some ((reg s .rdi).toNat * (reg s .rsi).toNat))
  else if pc = 0x406127 then some none else none

/-- The two ends of a paid interval are a physical public entry and its caller's return.
    The request comes from the entry registers and the result from the return registers. -/
structure ReturnedCall (l : Launch) (before after : List Decision) (request : Option Nat) : Prop where
  interval : ∃ turns, turns ≠ [] ∧ after = before ++ turns
  normal : (Ladder.trace P l.initial after).ending = .exhausted
  first : ∀ mid rest, after = before ++ mid ++ rest → rest ≠ [] →
    ¬ (reg (atPrefix l (before ++ mid)) .rsp = reg (atPrefix l before) .rsp + 8 ∧
      (Machine.ThreadContext.capture (atPrefix l (before ++ mid))).RIP =
        memLoad (atPrefix l before).external (reg (atPrefix l before) .rsp) 64)
  entry : ∃ pc, AtPC l (atPrefix l before) pc ∧ publicRequest (atPrefix l before) pc = some request
  caller : ∃ pc : BitVec 64, Word (atPrefix l before) (reg (atPrefix l before) .rsp) 8 pc.toNat ∧ AtPC l (atPrefix l after) pc
  popped : reg (atPrefix l after) .rsp = reg (atPrefix l before) .rsp + 8

/-- A gap between receipts contains no entire public heap call. A partially executed
    enclosing call can thus hand off to an inner allocation. -/
def NoReturn (l : Launch) (before turns : List Decision) : Prop :=
  ∀ entry stop rest, before ++ turns = stop ++ rest → before.length < stop.length →
    ∀ n, ¬ ReturnedCall l entry stop n

/-- The history belongs to this decision prefix. Each receipt is the native R35
    charge between the two heaps at the actual call boundaries. -/
inductive Receipts (l : Launch) : List Decision → HeapState → List Nat → Nat → Prop where
  | start : Receipts l [] (firstHeap l) [] 0
  | travel {ds H fixed k} (prior : Receipts l ds H fixed k) (turns : List Decision)
      (between : NoReturn l ds turns) : Receipts l (ds ++ turns) H fixed k
  | fixed {ds es I J ns n k} (prior : Receipts l ds I ns k)
      (returned : ReturnedCall l ds es (some n))
      (before : HeapInv (heapEnv l) (atPrefix l ds).external I)
      (after : HeapInv (heapEnv l) (atPrefix l es).external J)
      (charge : Budget.CallCharge (some n) (reg (atPrefix l es) .rax) I J) :
      Receipts l es J (n :: ns) k
  | encode {ds es I J ns k} (prior : Receipts l ds I ns k)
      (returned : ReturnedCall l ds es (some 57))
      (before : HeapInv (heapEnv l) (atPrefix l ds).external I)
      (after : HeapInv (heapEnv l) (atPrefix l es).external J)
      (charge : Budget.CallCharge (some 57) (reg (atPrefix l es) .rax) I J) :
      Receipts l es J ns (k+1)
  | free {ds es I J ns k} (prior : Receipts l ds I ns k)
      (returned : ReturnedCall l ds es none)
      (before : HeapInv (heapEnv l) (atPrefix l ds).external I)
      (after : HeapInv (heapEnv l) (atPrefix l es).external J)
      (charge : Budget.CallCharge none (reg (atPrefix l es) .rax) I J) :
      Receipts l es J ns k

theorem Receipts.ordinary {l ds H ns k} (h : Receipts l ds H ns k) :
    Budget.Ordinary (firstHeap l) H ns k := by
  induction h with
  | start => exact .nil _
  | travel _ _ _ ih => exact ih
  | fixed _ _ _ _ paid ih => exact .fixed ih paid
  | encode _ _ _ _ paid ih => exact .encode ih paid
  | free _ _ _ _ paid ih => exact .free ih paid

/-- The ten mapper requests and the sixteen full calloc products in release order.
    These are Weights.Allocation.sizes and State.Field.requests. -/
def weights : List Nat := [16,524288000,512,512,512,512,512,512,512,16]
def stateFields : List Nat :=
  [16384,16384,16384,44032,44032,4096,16384,11008,44032,16384,16384,16384,524288,128000,2147483648,2147483648]

def throughState : List Nat := [1264] ++ weights ++ stateFields
def beforePieces : List Nat := throughState ++ [256000,128000,1264]

/-- R's first ordinary history, the amortized tokenizer-piece block, and the
    second ordinary history. Free steps keep the list of requests. -/
def BudgetAt (l : Launch) (c : Cut) (H : HeapState) : Prop :=
  let first := firstHeap l
  let paid := fun (rs : List Nat) => Budget.Ordinary first H rs.reverse 0
  let after := fun (tail : List Nat) (k : Nat) =>
    ∃ mid done_, Budget.Ordinary first mid beforePieces.reverse 0 ∧
      Budget.Pieces mid done_ 32000 ∧ Budget.Ordinary done_ H tail.reverse k
  match c with
  | .elf | .main | .parsed | .checkpoint => H = first
  | .weights => paid [1264]
  | .weightsBack | .checkpointBack | .state => paid ([1264] ++ weights)
  | .transformerBack | .tokenizer => paid throughState
  | .tokenizerBack | .sampler => after [] 0
  | .samplerBack | .chat => after [256000] 0
  | .chatBack | .freeSampler | .samplerFreed | .freeTokenizer | .tokenizerFreed |
      .freeTransformer | .transformerFreed | .mainBack | .exit =>
    ∃ k ≤ 512, after ([256000,4608] ++ (if k = 0 then [] else [512000])) k

structure HeapAt (l : Launch) (ds : List Decision) (H : HeapState) : Prop where
  inv : HeapInv (heapEnv l) (atPrefix l ds).external H
  base : H.dataBase = (firstHeap l).dataBase
  history : ∃ fixed encodes, Receipts l ds H fixed encodes

def accounts : Accounts := fun l ds a => ∃ H, HeapAt l ds H ∧ a = ⟨H.dataBase,H.dataPages⟩

theorem HeapAt.recorded {l ds H} (h : HeapAt l ds H) :
    accounts l ds ⟨H.dataBase,H.dataPages⟩ := ⟨H,h,rfl⟩

/-- Each row takes room for its own heap, including its retired pages. -/
theorem HeapAt.room {l ds H pc} (h : HeapAt l ds H) (room : HeapRoom accounts l)
    (exhausted : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atPc : AtPC l (atPrefix l ds) pc) (site : pc = 0x40639d ∨ pc = 0x406040) :
    let s := atPrefix l ds
    let n := if pc = 0x406040 then (reg s .rdi).toNat * (reg s .rsi).toNat else (reg s .rdi).toNat
    n ≤ 9223372036854771710 → ∀ sp proc lim, s.external.currentSpace? = some sp →
      s.external.currentProcess? = some proc → proc.limits[RLIMIT_DATA]? = some lim →
      H.dataBase + H.dataPages + needPages n ≤ lim.soft.toNat / BackingStore.pageSize := by
  intro s n valid sp proc lim selected current found
  exact ((room ds exhausted pc atPc site valid).2 _ h.recorded sp proc lim selected current found).2

end ProvableZdr.Llama2c.Composition.Concrete
