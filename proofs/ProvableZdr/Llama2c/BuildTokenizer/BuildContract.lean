import ProvableZdr.Llama2c.BuildTokenizer.BuildEntry
import ProvableZdr.Llama2c.Main.LegPlans.Chain

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Musl.Stdio Mallocng

private theorem relaxed {f T limit n} (h : CallsBudgetAt Img.image f T limit n) :
    CallsBudgetAt Img.image f (Llama2c.ReadCheckpoint.relax T) limit n := by
  intro a v m sz pre s
  obtain ⟨u,entry,game⟩ := h a v m sz pre s
  exact ⟨u,entry,fun K L tid cur alone α obs base =>
    Calls.mapEnd (game K L tid cur alone α obs base) (fun _ _ e => .inl e)⟩

private def peak (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (peak f n) (f (n+1))

private theorem underPeak (f : Nat → Nat) {i n} (le : i≤n) : f i≤peak f n := by
  induction n with
  | zero =>
    obtain rfl : i=0 := by omega
    exact Nat.le_refl _
  | succ n ih =>
    by_cases last : i=n+1
    · rw [last]; exact Nat.le_max_right ..
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left ..)

private theorem loopBudget {u w} (le : u≤w) (i : Nat) : loopCost u i≤loopCost w i := by
  induction i with
  | zero => exact le
  | succ i ih => simp only [loopCost]; omega

private theorem totalBudget {u w} (le : u≤w) : totalCost u≤totalCost w := by
  have step := loopBudget le 32000
  unfold totalCost; omega

/-- Entry-to-return, certified store fault, or exit(1) for the linked
    build_tokenizer. The allocator proof supplies exactly the public implementation
    hypothesis from HeapContracts. The admission is Build.Ready. -/
theorem contract (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule)) :
    SatisfiesCalls Img.image "build_tokenizer" spec := by
  intro limit
  have stdio := Llama2c.ReadCheckpoint.checkpointStdioBudgets (heapContracts_of_malloc mallocA)
  let op := fun i => Classical.choose (stdio i).1
  have closeRun (i : Nat) : ∃ n, ∀ tid, CallsBudgetAt Img.image "fclose" (CloseDirection.spec tid) i n := by
    obtain ⟨n,free⟩ := public_free_satisfies replyRule i
    refine ⟨n+135,fun tid => CloseDirection.budget ?_⟩
    intro c args m size pre s
    obtain ⟨u,entry,game⟩ := free c args m size ⟨pre.1,pre.2.1,heapReplyRule _⟩ s
    refine ⟨u,entry,fun K L task cur only α obs base => ?_⟩
    apply Calls.mapEnd (game K L task cur only α obs base)
    rintro events t (⟨F,o,rs,fn_,last,stack,out,post,log⟩ | ⟨_,_,no,_⟩)
    · exact CallsEnd.of_returnThread ⟨F,fn_,last,stack,out⟩ ⟨HeapTrace.of_replies pre.2.2 post.1.replies,post.2⟩ log
    · exact no.elim
  let cl := fun i => Classical.choose (closeRun i)
  let cost := fun i => totalCost (edgeCost i (op i) (cl i) limit)
  refine ⟨peak cost limit,?_⟩
  intro p v m cap pre s
  obtain ⟨⟨rfl,rfl⟩,ready⟩ := pre
  let diag := callsBudget Img.image "fprintf" (Failure.openFile.messageSpec p.session) p.limit
  change max p.limit diag≤limit at cap
  have b : Budgets p (op p.limit) (cl p.limit) diag :=
    ⟨relaxed (Classical.choose_spec (stdio p.limit).1 p.tid),Classical.choose_spec (closeRun p.limit) p.tid,
      Calls.budget (messageContract .openFile p.session) p.limit⟩
  let c := p.outer
  refine ⟨block 0 b0 c.args c.mem s,by rw [Thread.enterFn_of_func lookup]; rfl,?_⟩
  intro K L tid current alone α obs base
  obtain rfl := Option.some.inj (current.symm.trans ready.task)
  have run := walkEntry (L:=L) (s:=s) (obs:=obs) (base:=base) mallocA ready b ⟨current,alone⟩
  have diagBound : diag≤limit := Nat.le_trans (Nat.le_max_right ..) cap
  have costBound : totalCost (edgeCost p.limit (op p.limit) (cl p.limit) diag)≤cost p.limit := by
    apply totalBudget
    unfold edgeCost messageCostWith; omega
  have full := run.mono (Nat.le_trans costBound (underPeak cost (Nat.le_trans (Nat.le_max_left ..) cap)))
  simpa only [Walk,callsObserved,List.flatMap_nil,List.append_nil] using full

/-- Main's tokenizer site consumes the actual ABI, the next main cutpoint
    and the same ordered exit/fault history. Its remaining obligation is to
    establish Build.Ready from the main call's physical state. -/
theorem mainAdmission {S : Llama2c.Main.LegPlans.Callees} {main : Llama2c.Main.LegPlans.Plan} {p : Plan}
    (row : S.spec .tokenizer=spec) (prior : Log) (ready : Ready p) (budget : spec.size p≤main.limit)
    (normal : ∀ o rs, Returned p o rs → main.holds Llama2c.Main.LegPlans.Site.tokenizer.next o.values o.store (prior++rs))
    (exit : ∀ tid u rs, spec.exit p tid u rs → main.exits tid u (prior++rs))
    (fault : ∀ K tid u rs, spec.fault K p tid u rs → main.faults K tid u (prior++rs)) :
    ∃ x, Llama2c.Main.LegPlans.Admission S main .tokenizer p.outer prior x := by
  let admits (t : CallsSpec true) := ∃ x : t.Ctx,
    t.pre x p.outer.args p.outer.mem ∧ t.size x≤main.limit ∧
    (∀ o rs, t.post x o rs → p.outer.Returns o ∧ main.holds Llama2c.Main.LegPlans.Site.tokenizer.next o.values o.store (prior++rs)) ∧
    (∀ tid u rs, t.exit x tid u rs → main.exits tid u (prior++rs)) ∧
    (∀ K tid u rs, t.fault K x tid u rs → main.faults K tid u (prior++rs))
  have given : admits spec := ⟨p,⟨⟨rfl,rfl⟩,ready⟩,budget,fun o rs h => ⟨h.1,normal o rs h⟩,exit,fault⟩
  obtain ⟨x,pre,sz,post,stopped,failed⟩ := (show admits (S.spec .tokenizer) from row ▸ given)
  exact ⟨x,pre,sz,post,stopped,failed,by rw [row]; exact Or.inr rfl⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
