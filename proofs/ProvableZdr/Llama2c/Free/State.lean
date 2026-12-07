import ProvableZdr.Llama2c.Free.Timers
import ProvableZdr.Llama2c.Free.Walk
import ProvableZdr.Llama2c.Free.Tail

namespace ProvableZdr.Llama2c.Free.State
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

abbrev pointers (p : Plan) : Llama2c.RunState.Pointers := fun f => p.fields f.ctorIdx

structure Ready (p : Plan) : Prop extends PrefixReady .state p where
  object : Llama2c.RunState.Installed p.outer.mem (word p.outer.args 7) (pointers p)
  last : ∀ v m H prior, p.holds 15 v m H prior →
    Readable m (word v 4) 8 ∧ Readable m (word v 3+120) 8 ∧ Footer p.outer v m ∧
    Owner.state.tailPtr v m=p.fields 15 ∧
    ∀ w, TailArgs .state v m w → ∃ tp keep,
      let c : HeapCall := ⟨⟨w,m⟩,p.env,H,tp,keep⟩
      callee.pre c w m ∧ ∀ o rs H', HeapPost c o H' freeScratch none →
        H'.allocs=H.allocs.filter (·.1 != p.fields 15) → BytesKept m o.store H'.allocs →
        ReturnTimers o.store p.tid ∧ p.frame o (prior++rs) ∧ BytesKept p.outer.mem o.store H'.allocs ∧
        Llama2c.RunState.Installed o.store (word p.outer.args 7) (pointers p)

structure Returned (p : Plan) (o : Out) (rs : Replies) : Prop where
  abi : p.outer.Returns o
  df : o.values[22].get 1=0
  quiet : ReturnTimers o.store p.tid
  safe : SafeLog rs
  frame : p.frame o rs
  slots : Llama2c.RunState.Installed o.store (word p.outer.args 7) (pointers p)
  releases : ∃ H, Releases p 16 H rs ∧ HeapInv p.env o.store H
  heap : ∃ H, HeapInv p.env o.store H ∧ HeapSys o.store ∧ H.allocs=remaining p.fields p.initial.allocs 16 ∧
    BytesKept p.outer.mem o.store H.allocs

def spec : CallsSpec true where
  Ctx := Plan
  pre p v m := p.outer.Holds v m ∧ Ready p
  post := Returned

noncomputable def tailCost := 3+callsBudget Img.image "free" callee 0

private theorem final {K : Knows} {L : Lifting Img.image K} {α : Type} {p : Plan} (ready : Ready p)
    (obs : KernelState → Decision → List α) (base : List α) (s : Frames) {v m H prior}
    (held : p.holds 15 v m H prior) (live : H.allocs=remaining p.fields p.initial.allocs 15)
    (history : Releases p 15 H prior) (safe : SafeLog prior) (cur : CallsTaskEntry m p.tid) :
    CallsSegment L p.tid obs (CallsEnd (K:=K) Img.image spec p s p.tid obs base) tailCost
      (base++callsObserved obs prior) (Owner.state.block 15 v m s) := by
  obtain ⟨pop,read,footer,ptr,admits⟩ := ready.last v m H prior held
  obtain ⟨w,jump,args⟩ := tail .state v m s pop (fun _ => read)
  obtain ⟨tp,keep,pre,next⟩ := admits w args
  let c : HeapCall := ⟨⟨w,m⟩,p.env,H,tp,keep⟩
  have sat := ReadCheckpoint.relax_satisfies (public_free_satisfies replyRule)
  obtain ⟨u,found,run⟩ := Calls.budget sat 0 c w m (Nat.le_refl _) pre s
  change _=Thread.Outcome.ofOption (Thread.enterFn Img.image "free" w m s) at jump
  rw [found] at jump
  have path : StepsN Img.image 3 (Owner.state.block 15 v m s) u :=
    StepsN.of_blockStep (F:=Owner.state.func) Owner.state.lookup jump
  apply CallsInvariant.steps (fun loc => loc _ _ 15 _ Owner.state.lookup (Owner.state.present 15 (by decide))) path
  apply Calls.mapEnd (run K L p.tid cur.current cur.alone α obs (base++callsObserved obs prior))
  rintro a t ((⟨F,o,rs,hf,last,frames,term,⟨trace,H',post,removed,kept⟩,events⟩|⟨_,_,no,_⟩)|⟨_,_,no,_⟩)
  · have value : word c.call.args 7=p.fields 15 := args.ptr.trans ptr
    rw [value] at removed
    obtain ⟨quiet,frame,survive,slots⟩ := next o rs H' post removed kept
    have endLive : H'.allocs=remaining p.fields p.initial.allocs 16 := by
      change H'.allocs=(remaining p.fields p.initial.allocs 15).filter _
      rw [←live]; exact removed
    have allowed : SafeLog (prior++rs) := fun r hr => (List.mem_append.mp hr).elim (safe r) (trace.allowed r)
    apply CallsEnd.of_returnThread (rs:=prior++rs) ⟨F,hf,last,frames,term⟩
    · have full := Releases.next history c o rfl rfl value pre trace post removed kept
      exact ⟨footer.returns args post.returns,post.df,quiet,allowed,frame,slots,⟨H',full,post.inv⟩,
        H',post.inv,post.sys,endLive,survive⟩
    · simpa only [callsObserved,List.flatMap_append,List.append_assoc] using events
  · exact no.elim
  · exact no.elim

/-- Fifteen ordinal heap calls and the restored tail call release all sixteen
    RunState fields, preserving caller memory for the surviving allocations. -/
theorem contract : SatisfiesCalls Img.image "free_run_state" spec := by
  intro _
  refine ⟨cost tailCost 15,?_⟩
  intro p v m _ pre s
  obtain ⟨⟨rfl,rfl⟩,ready⟩ := pre
  refine ⟨Owner.state.block 0 p.outer.args p.outer.mem s,?_,?_⟩
  · change Thread.enterFn Img.image Owner.state.symbol _ _ _=_
    rw [Thread.enterFn_of_func Owner.state.lookup]; rfl
  · intro K L tid current alone α obs base
    obtain rfl := Option.some.inj (current.symm.trans ready.task)
    have seg := walk (L:=L) obs base (CallsEnd (K:=K) Img.image spec p s p.tid obs base) s tailCost
      ready.toPrefixReady (fun _ _ _ _ held live history safe cur => final ready obs base s held live history safe cur)
      15 (i:=0) rfl ready.entry rfl .start (by intro _ h; contradiction) ⟨current,alone⟩
    simpa only [callsObserved,List.flatMap_nil,List.append_nil] using seg

end ProvableZdr.Llama2c.Free.State
