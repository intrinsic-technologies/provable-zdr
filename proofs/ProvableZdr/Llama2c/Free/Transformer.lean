import ProvableZdr.Llama2c.Free.Advance

namespace ProvableZdr.Llama2c.Free.Transformer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

private theorem safeAppend {a b : Replies} (h : SafeLog a) (k : SafeLog b) : SafeLog (a++b) :=
  fun r hr => (List.mem_append.mp hr).elim (h r) (k r)

noncomputable def tailCost := 3+callsBudget Img.image "free_run_state" State.spec 0

private theorem final {K : Knows} {L : Lifting Img.image K} {α : Type} {p : Plan} (ready : Ready p)
    (obs : KernelState → Decision → List α) (base : List α) (s : Frames) {v m H prior cl un fd}
    (held : p.holds 15 v m H (prior++cl++un++fd)) (live : H.allocs=weightsLeft p)
    (start : ∃ H, Releases p.toPlan 9 H prior) (safe : SafeLog (prior++cl++un++fd))
    (classifier : Observed p .classifier cl) (munmap : Observed p .mapping un) (close : Observed p .fd fd)
    (cur : CallsTaskEntry m p.tid) :
    CallsSegment L p.tid obs (CallsEnd (K:=K) Img.image spec p s p.tid obs base) tailCost
      (base++callsObserved obs (prior++cl++un++fd)) (Owner.transformer.block 15 v m s) := by
  obtain ⟨pop,footer,obj,admits⟩ := ready.tail v m H _ held
  obtain ⟨w,jump,args⟩ := Free.tail .transformer v m s pop (by intro bad; cases bad)
  obtain ⟨child,same,env,init,fields,can,frame⟩ := admits w args
  have pre : State.spec.pre child w m := ⟨by rw [same]; exact ⟨rfl,rfl⟩,can⟩
  obtain ⟨u,found,run⟩ := Calls.budget State.contract 0 child w m (Nat.le_refl _) pre s
  change _=Thread.Outcome.ofOption (Thread.enterFn Img.image "free_run_state" w m s) at jump
  rw [found] at jump
  have path : StepsN Img.image 3 (Owner.transformer.block 15 v m s) u :=
    StepsN.of_blockStep (F:=Owner.transformer.func) Owner.transformer.lookup jump
  apply CallsInvariant.steps (fun loc => loc _ _ 15 _ Owner.transformer.lookup (Owner.transformer.present 15 (by decide))) path
  apply Calls.mapEnd (run K L p.tid cur.current cur.alone α obs (base++callsObserved obs (prior++cl++un++fd)))
  rintro a t ((⟨F,o,rs,hf,last,stack,term,post,events⟩|⟨_,_,no,_⟩)|⟨_,_,no,_⟩)
  · change State.Returned child o rs at post
    obtain ⟨endHeap,heap,sys,removed,_⟩ := post.heap
    rw [env] at heap
    rw [fields,init,live] at removed
    have current := can.task
    rw [same] at current
    have tid : child.tid=p.tid := Option.some.inj (current.symm.trans cur.current)
    have abi := footer.returns args (same ▸ post.abi)
    have ptr : word child.outer.args 7=word p.outer.args 7+136 := by rw [same]; exact args.ptr.trans (congrArg (·+136) obj)
    apply CallsEnd.of_returnThread (rs:=prior++cl++un++fd++rs) ⟨F,hf,last,stack,term⟩
    · exact ⟨abi,post.df,tid ▸ post.quiet,safeAppend safe post.safe,frame o rs post,⟨endHeap,heap,sys,removed⟩,
        prior,cl,un,fd,rs,child,start,classifier,munmap,close,post,ptr,rfl⟩
    · simpa only [callsObserved,List.flatMap_append,List.append_assoc] using events
  · exact no.elim
  · exact no.elim

/-- All weight frees, optional unmap and close, and the sixteen-field
    RunState tail release, with exact call order on every admitted reply. -/
theorem contract : SatisfiesCalls Img.image "free_transformer" spec := by
  intro _
  let bound := Action.classifier.cost (Action.mapping.cost (Action.fd.cost tailCost))
  refine ⟨cost bound 9,?_⟩
  intro p v m _ pre s
  obtain ⟨⟨rfl,rfl⟩,ready⟩ := pre
  refine ⟨Owner.transformer.block 0 p.outer.args p.outer.mem s,?_,?_⟩
  · change Thread.enterFn Img.image Owner.transformer.symbol _ _ _=_
    rw [Thread.enterFn_of_func Owner.transformer.lookup]; rfl
  · intro K L tid current alone α obs base
    obtain rfl := Option.some.inj (current.symm.trans ready.task)
    let Q := CallsEnd (K:=K) Img.image spec p s p.tid obs base
    have continue_ : ∀ v m H prior, p.holds 9 v m H prior → H.allocs=remaining p.fields p.initial.allocs 9 →
        Releases p.toPlan 9 H prior → SafeLog prior → CallsTaskEntry m p.tid →
        CallsSegment L p.tid obs Q bound (base++callsObserved obs prior) (Owner.transformer.block 9 v m s) := by
      intro a k H prior held live history safe cur
      apply advance obs base Q s _ (ready.action .classifier a k H prior held) cur
      intro b k1 H1 cl first removed clObs clSafe now
      apply advance obs base Q s _ (ready.action .mapping b k1 H1 (prior++cl) first) now
      intro c k2 H2 un second same unObs unSafe now
      apply advance obs base Q s _ (ready.action .fd c k2 H2 (prior++cl++un) second) now
      intro d k3 H3 fd third same' fdObs fdSafe now
      have remain : H3.allocs=weightsLeft p := same'.trans (same.trans (removed.trans (congrArg (balance p .classifier) live)))
      exact final ready obs base s third remain ⟨H,history⟩ (safeAppend (safeAppend (safeAppend safe clSafe) unSafe) fdSafe) clObs unObs fdObs now
    have seg := walk (L:=L) obs base Q s bound ready.toPrefixReady continue_ 9 (i:=0) rfl ready.entry rfl
      .start (by intro _ h; contradiction) ⟨current,alone⟩
    simpa only [Q,callsObserved,List.flatMap_nil,List.append_nil] using seg

end ProvableZdr.Llama2c.Free.Transformer
