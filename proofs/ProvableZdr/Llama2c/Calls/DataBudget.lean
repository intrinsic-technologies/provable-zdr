import ProvableZdr.Llama2c.Calls.Tokenizer.Pieces
import ProvableZdr.Mallocng.Contracts

namespace ProvableZdr.Llama2c.Calls.DataBudget
open LinuxUser Spec.Llama2c Mallocng

/-- The header controls the 4,096-position allocation even though chat runs 512 steps. -/
def weights : List Nat :=
  let c := releaseConfig
  [16,4*c.vocabSize*c.dim] ++ List.replicate 7 (16*c.nLayers) ++ [16]

def state : List Nat :=
  let c := releaseConfig
  let kv := c.dim*c.nKvHeads/c.nHeads
  let cache := 4*c.nLayers*c.seqLen*kv
  [4*c.dim,4*c.dim,4*c.dim,4*c.hiddenDim,4*c.hiddenDim,
   c.dim,4*c.dim,c.hiddenDim,4*c.hiddenDim,4*c.dim,4*kv,4*kv,
   4*c.nHeads*c.seqLen,4*c.vocabSize,cache,cache]

/-- The two FILEs, weight descriptors and embeddings, run state, vocabulary
    arrays, sampler, chat prompt-token array, and the first encode's sorted index. -/
def fixed : List Nat :=
  let v := releaseConfig.vocabSize
  [1264] ++ weights ++ state ++ [1264,8*v,4*v,8*v,1152*4,16*v]

/-- Conservative caller allowances for A's proposed R7 charge. Small tokenizer
    strings fit class 1, encode's 57 bytes fit class 3, and all other grouped
    requests use the largest entry of the linked size-class table as an upper bound. -/
def cap (n : Nat) : Nat :=
  if n≤28 then 3*16*sizeClass 1+64
  else if n≤57 then 3*16*sizeClass 3+64
  else if n≤mmapThreshold then 3*16*sizeClass 47+64
  else pageBytes*((n+20+pageBytes-1)/pageBytes)

def ceiling := (fixed.map cap).sum + releaseConfig.vocabSize*cap (maxPiece+1) + nSteps*cap (2*maxPiece+3)

theorem releaseTotals : fixed.length=33 ∧ ceiling=4835517120 ∧ ceiling/4096=1180546 ∧
    dataLimit/4096-ceiling/4096=130174 := by decide +kernel

private theorem pieces {charge : Nat → Nat} {tokens : List Nat} (valid : ∀ i∈tokens, i<32000)
    (cost : ∀ n≤28, charge n≤cap n) :
    (tokens.map (fun i => charge ((Tokenizer.piece i).length+1))).sum≤tokens.length*160 := by
  induction tokens with
  | nil => simp
  | cons i is ih =>
    have size := (Tokenizer.pieceSize i (valid i List.mem_cons_self)).2.1
    change (Tokenizer.piece i).length≤27 at size
    have bound := cost ((Tokenizer.piece i).length+1) (by omega)
    rw [cap,ite_eq_left (by omega)] at bound
    change _≤160 at bound
    have tail := ih (fun i hi => valid i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Prefixes may consume fixed requests in any order. A failing or unissued
    allocation can be omitted. Each position can invoke encode at most once. -/
theorem charges {charge : Nat → Nat} {done_ left tokens : List Nat} {encodes : Nat}
    (fixedCalls : (done_++left).Perm fixed) (valid : ∀ i∈tokens, i<32000)
    (count : tokens.length≤32000) (turns : encodes≤nSteps)
    (fixedCost : ∀ n∈done_, charge n≤cap n) (small : ∀ n≤28, charge n≤cap n)
    (encodeCost : charge (2*maxPiece+3)≤cap (2*maxPiece+3)) :
    (done_.map charge).sum + (tokens.map (fun i => charge ((Tokenizer.piece i).length+1))).sum +
      encodes*charge (2*maxPiece+3) ≤ ceiling := by
  have fold {xs : List Nat} (bound : ∀ n∈xs, charge n≤cap n) : (xs.map charge).sum≤(xs.map cap).sum := by
    induction xs with
    | nil => simp
    | cons n ns ih =>
      exact Nat.add_le_add (bound n List.mem_cons_self) (ih fun k hk => bound k (List.mem_cons_of_mem _ hk))
  have fixedBound := fold fixedCost
  have same := (fixedCalls.map cap).sum_nat
  simp only [List.map_append,List.sum_append] at same
  have vocab := pieces valid small
  have temp := Nat.mul_le_mul turns encodeCost
  change _ ≤ (fixed.map cap).sum+32000*160+nSteps*cap (2*maxPiece+3)
  omega

/-- Apply the census to A's concrete DataRoom. The in-flight allocation is
    accounted once, even for a two-GiB cache. The remaining 130,174 pages
    cover the initial image, allocator slack and the current call's overhead. -/
theorem room {m : KernelData} {H : HeapState} {need earlier now slack overhead : Nat}
    (usage : pageBytes*H.dataPages≤earlier+pageBytes*slack)
    (call : pageBytes*need≤now+pageBytes*overhead) (charged : earlier+now≤ceiling)
    (reserve : H.dataBase+slack+overhead≤130174)
    (limit : ∀ proc lim, m.currentProcess?=some proc → proc.limits[RLIMIT_DATA]?=some lim →
      dataLimit≤lim.soft.toNat) : DataRoom m H need := by
  intro proc lim current found
  have budget := limit proc lim current found
  have total := releaseTotals.2.1
  change 4096*H.dataPages≤earlier+4096*slack at usage
  change 4096*need≤now+4096*overhead at call
  change 5368709120≤lim.soft.toNat at budget
  change _≤lim.soft.toNat/4096
  omega

end ProvableZdr.Llama2c.Calls.DataBudget
