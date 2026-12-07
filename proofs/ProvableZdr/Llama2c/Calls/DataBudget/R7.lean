import ProvableZdr.Llama2c.Calls.DataBudget.Process

namespace ProvableZdr.Llama2c.Calls.DataBudget
open LinuxUser Spec.Llama2c Mallocng

/-- musl 1.2.6 mallocng's size_to_class for a grouped request. The first ten
    classes use the slot index directly. For larger requests the two comparisons
    select within the four linked size-class entries for this power of two. -/
def groupClass (n : Nat) : Nat :=
  let k := (n+3)/16
  if k<10 then k else
    let units := k+1
    let i := 4*(Nat.log2 units-3)+8
    let j := if sizeClass (i+1)<units then i+2 else i
    if sizeClass j<units then j+1 else j

/-- The proposed R7 amortized charge. The allocator establishes its
    relation to dataPages. Individual mappings include the twenty-byte overhead. -/
def r7Charge (n : Nat) : Nat :=
  if mmapThreshold<n then pageBytes*((n+20+pageBytes-1)/pageBytes)
  else 3*16*sizeClass (groupClass n)+64

def r7Ceiling := (fixed.map r7Charge).sum + releaseConfig.vocabSize*r7Charge (maxPiece+1) +
  nSteps*r7Charge (2*maxPiece+3)

theorem r7Totals : (fixed.map r7Charge).sum=4822568336 ∧ r7Charge (maxPiece+1)=160 ∧
    r7Charge (2*maxPiece+3)=256 ∧ r7Ceiling=4827819408 ∧ dataLimit/4096-r7Ceiling/4096=132054 := by
  decide +kernel

private theorem pieceCharge {n : Nat} (h : n≤28) : r7Charge n≤160 :=
  (show ∀ k : Fin 29, r7Charge k.val≤160 by decide +kernel) ⟨n,by omega⟩

/-- The charge sum of any issued prefix, allowing any order for the fixed
    allocations and at most one temporary encode allocation per position. -/
theorem r7Prefix {issued left tokens : List Nat} {encodes : Nat}
    (fixedCalls : (issued++left).Perm fixed) (valid : ∀ i∈tokens, i<32000)
    (count : tokens.length≤32000) (turns : encodes≤nSteps) :
    (issued.map r7Charge).sum + (tokens.map (fun i => r7Charge ((Tokenizer.piece i).length+1))).sum +
      encodes*r7Charge (2*maxPiece+3) ≤ r7Ceiling := by
  have tailBound : (tokens.map (fun i => r7Charge ((Tokenizer.piece i).length+1))).sum≤tokens.length*160 := by
    induction tokens with
    | nil => simp
    | cons i xs ih =>
      have width := (Tokenizer.pieceSize i (valid i List.mem_cons_self)).2.1
      change (Tokenizer.piece i).length≤27 at width
      have head := pieceCharge (n:=(Tokenizer.piece i).length+1) (by omega)
      have tail := ih (fun j hj => valid j (List.mem_cons_of_mem _ hj)) (by simp at count; omega)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have fixedSum := (fixedCalls.map r7Charge).sum_nat
  simp only [List.map_append,List.sum_append] at fixedSum
  have temp := Nat.mul_le_mul_right (r7Charge (2*maxPiece+3)) turns
  change _ ≤ (fixed.map r7Charge).sum + 32000*r7Charge (maxPiece+1) + nSteps*r7Charge (2*maxPiece+3)
  rw [r7Totals.2.1]
  omega

/-- The reserved pages cover the process's initial mappings, the heap slack
    and the current request's overhead. The request is charged exactly once. -/
theorem r7Room {m : KernelData} {H : HeapState} {need earlier now slack overhead : Nat}
    (usage : pageBytes*H.dataPages≤earlier+pageBytes*slack)
    (call : pageBytes*need≤now+pageBytes*overhead) (charged : earlier+now≤r7Ceiling)
    (reserve : H.dataBase+slack+overhead≤132054) (limit : HasLimit m) : DataRoom m H need := by
  intro proc lim current found
  have budget := limit.lower current found
  have total := r7Totals.2.2.2.1
  change 4096*H.dataPages≤earlier+4096*slack at usage
  change 4096*need≤now+4096*overhead at call
  change 5368709120≤lim.soft.toNat at budget
  change _≤lim.soft.toNat/4096
  omega

end ProvableZdr.Llama2c.Calls.DataBudget
