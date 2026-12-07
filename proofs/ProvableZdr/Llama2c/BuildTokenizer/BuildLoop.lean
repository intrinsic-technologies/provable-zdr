import ProvableZdr.Llama2c.BuildTokenizer.BuildWalk

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Musl.Stdio Mallocng

/-- Each record follows score, length, allocation, piece and terminator.
    The zero-record suffix consists of fclose and the final ABI return. -/
def loopCost (edge : Nat) : Nat → Nat
  | 0 => edge
  | n+1 => edge+(edge+(edge+(edge+(edge+loopCost edge n))))

section
variable {K : Knows} {L : Lifting Img.image K} {α : Type} {p : Plan} {s : Frames}
    {obs : KernelState → Decision → List α} {base : List α} {op cl diag : Nat}

local notation "edge" => edgeCost p.limit op cl diag

private theorem terminateRecord {i v m rs n} (g : Ready p) (state : p.holds .finish i v m rs) (task : CallsTaskEntry m p.tid)
    (next : ∀ w k, p.holds (if i+1=32000 then .close else .score) (i+1) w k rs → CallsTaskEntry k p.tid →
      if i+1=32000 then Walk L p s obs base n rs 20 b20 w k else Walk L p s obs base n rs 12 b12 w k) :
    Walk L p s obs base (edge+n) rs 19 b19 v m := by
  obtain ⟨t,H,ready⟩ := g.finish v m i rs state
  obtain ⟨past,cell,score⟩ := ready.piece.separated ready.heap ready.injective
  obtain ⟨w,step,bx,kept,records⟩ := ready.piece.finish ready.heap g.code ready.injective s past cell score
  have ⟨back,eq⟩ := (KeptBytes.store m (finalByte t m i) (0:BitVec 8)).eq
  have active : CallsTaskEntry (memStore m (finalByte t m i) (0:BitVec 8)) p.tid := eq ▸ task.of_tasks rfl rfl
  have go := next w _ (ready.next w bx kept records) active
  have path := StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup step
  have end_ : CallsSegment L p.tid obs (CallsEnd (K:=K) Img.image spec p s p.tid obs base) n
      (base++callsObserved obs rs) (if i+1=32000 then block 20 b20 w (memStore m (finalByte t m i) (0:BitVec 8)) s else block 12 b12 w (memStore m (finalByte t m i) (0:BitVec 8)) s) := by
    split <;> simpa only [*,↓reduceIte] using go
  apply (CallsInvariant.steps (fun loc => loc "build_tokenizer" _ 19 _ lookup rfl) path end_).mono
  have len : max 1 (((ir Img.place_build_tokenizer).counts 19).length-0)≤20 := by decide
  change max 1 (((ir Img.place_build_tokenizer).counts 19).length-0)+n≤_
  unfold edgeCost; omega

private theorem oneRecord (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {i v m rs n} (g : Ready p) (live : p.holds .score i v m rs) (task : CallsTaskEntry m p.tid)
    (next : ∀ w k hist, p.holds (if i+1=32000 then .close else .score) (i+1) w k hist → CallsTaskEntry k p.tid →
      if i+1=32000 then Walk L p s obs base n hist 20 b20 w k else Walk L p s obs base n hist 12 b12 w k) :
    Walk L p s obs base (edge+(edge+(edge+(edge+(edge+n))))) rs 12 b12 v m := by
  apply walkRead (op:=op) (cl:=cl) (diag:=diag) .score task (g.read .score i v m rs live (by intro e; cases e))
  intro x k hist held cur
  apply walkRead (op:=op) (cl:=cl) (diag:=diag) .length cur (g.read .length i x k hist held (by intro e; cases e))
  intro x k hist held cur
  apply walkMalloc (op:=op) (cl:=cl) (diag:=diag) mallocA .piece (g.allocate .piece i x k hist held) cur
  intro x k hist held cur
  by_cases zero : word x 14=0
  · obtain ⟨hole,quiet,ok,output,frame,process,low⟩ := g.tableFault x k i hist held zero
    apply (walkTableFault (s:=s) (obs:=obs) (base:=base) cur zero hole quiet ok output (frame s) process low).mono
    unfold edgeCost; omega
  · apply walkRead (op:=op) (cl:=cl) (diag:=diag) .piece cur (g.read .piece i x k hist held (fun _ => zero))
    intro y j tail after current
    exact terminateRecord g after current (fun w m => next w m tail)

/-- Induction on the exact remaining record count. Every successful iteration
    inserts a fresh terminated piece before its successor or the close site. -/
theorem walkRecords (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    (g : Ready p) (b : Budgets p op cl diag) (remaining : Nat) {i v m rs} (count : i+remaining=32000)
    (live : p.holds (if remaining=0 then .close else .score) i v m rs) (task : CallsTaskEntry m p.tid) :
    if remaining=0 then Walk L p s obs base (loopCost edge remaining) rs 20 b20 v m
    else Walk L p s obs base (loopCost edge remaining) rs 12 b12 v m := by
  induction remaining generalizing i v m rs with
  | zero =>
    simp only [Nat.add_zero] at count
    subst i
    obtain ⟨e,ready⟩ := g.closeFile v m rs live
    exact walkClose b task ready
  | succ rem ih =>
    simp only [Nat.succ_ne_zero,↓reduceIte,loopCost] at live ⊢
    apply oneRecord mallocA g live task
    intro w k hist at_ current
    have end_ : i+1=32000 ↔ rem=0 := by omega
    simp only [end_] at at_ ⊢
    exact ih (by omega) at_ current

end
end ProvableZdr.Llama2c.BuildTokenizer.Build
