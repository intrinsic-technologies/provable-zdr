import ProvableZdr.Llama2c.BuildTokenizer.BuildLoop

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Musl.Stdio Mallocng

def totalCost (edge : Nat) : Nat := edge+(edge+(edge+(edge+(edge+loopCost edge 32000))))

section
variable {K : Knows} {L : Lifting Img.image K} {α : Type} {p : Plan} {s : Frames}
    {obs : KernelState → Decision → List α} {base : List α} {op cl diag : Nat}

private theorem walkOpen {e v m rs n} (g : OpenAt p v m rs e) (b : Budgets p op cl diag) (task : CallsTaskEntry m p.tid)
    (next : ∀ x k hist, p.holds .header 0 x k hist → CallsTaskEntry k p.tid → Walk L p s obs base n hist 8 b8 x k) :
    Walk L p s obs base (edgeCost p.limit op cl diag+n) rs 2 b2 v m := by
  have opened : CallsBudgetAt Img.image "fopen" (Llama2c.ReadCheckpoint.relax (Fopen.invariantSpec e.tid)) p.limit op := g.tid ▸ b.opened
  have diagRun : CallsBudgetAt Img.image "fprintf" (Failure.openFile.messageSpec e.streams) p.limit diag := g.streams ▸ b.diagnostic
  let Q := CallsEnd (K:=K) Img.image spec p s p.tid obs base
  have full : ∀ w, BytePieces.OpenArgs v w → ∀ o tail, (Fopen.invariantSpec e.tid).post (e.context (openCtx v w m)) o tail →
      word o.values 0≠0 → ∀ x, RegistersKeptBut [19] o.values x → CallsTaskEntry o.store e.tid →
      CallsSegment L e.tid obs Q n ((base++callsObserved obs rs)++callsObserved obs tail) (block 8 b8 x o.store s) := by
    intro w args o tail ok nz x kept active
    have seg := next x o.store (rs++tail) (g.full w args o tail ok nz x kept) (g.tid ▸ active)
    simpa only [Q,Walk,g.tid,callsObserved,List.flatMap_append,List.append_assoc] using seg
  have run := openGame (L:=L) obs (base++callsObserved obs rs) Q e v m s p.limit op diag n opened diagRun g.room g.stack g.call full
    (fun w args o tail ok zero x kept => ⟨(g.fail w args o tail ok zero x kept).1,fun writes u reported end_ => by
      have safe := (g.fail w args o tail ok zero x kept).2 writes reported
      have terminal : ExitOneAt p.session p.tid u := by simpa only [g.tid,g.streams] using end_
      apply Or.inl; apply Or.inr
      refine ⟨.inl (terminal.imp (fun _ _ _ => True.intro)),rs++(tail++writes),⟨terminal,safe⟩,?_⟩
      simp only [callsObserved,List.flatMap_append,List.append_assoc]⟩) (g.tid ▸ task)
  rw [g.tid] at run
  exact run.mono (by unfold edgeCost; omega)

/-- The actual entry, both initial allocations, the 512-byte table copy,
    fopen, the four-byte header, all 32,000 iterations, and fclose/return. -/
theorem walkEntry (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    (g : Ready p) (b : Budgets p op cl diag) (task : CallsTaskEntry p.outer.mem p.tid) :
    Walk L p s obs base (totalCost (edgeCost p.limit op cl diag)) [] 0 b0 p.outer.args p.outer.mem := by
  unfold totalCost
  apply walkMalloc (op:=op) (cl:=cl) (diag:=diag) mallocA .table (g.allocate .table 0 _ _ [] g.entry) task
  intro v m hist held cur
  apply walkMalloc (op:=op) (cl:=cl) (diag:=diag) mallocA .scores (g.allocate .scores 0 v m hist held) cur
  intro v m hist held cur
  obtain ⟨e,open_⟩ := g.openFile v m hist held
  apply walkOpen open_ b cur
  intro v m hist held cur
  apply walkRead (op:=op) (cl:=cl) (diag:=diag) .header cur (g.read .header 0 v m hist held (by intro eq; cases eq))
  intro v m hist held cur
  obtain ⟨count,first⟩ := g.first v m hist held
  obtain ⟨w,path,bx,kept⟩ := firstRecord v m s count
  have atRecord := walkRecords (L:=L) (s:=s) (obs:=obs) (base:=base) mallocA g b 32000 (i:=0)
      (by decide) (first w bx kept) cur
  exact (CallsInvariant.steps (fun loc => loc "build_tokenizer" _ 10 _ lookup rfl) path atRecord).mono
    (by unfold edgeCost; omega)

end
end ProvableZdr.Llama2c.BuildTokenizer.Build
