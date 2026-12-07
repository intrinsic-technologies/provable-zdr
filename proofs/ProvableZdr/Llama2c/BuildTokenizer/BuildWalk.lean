import ProvableZdr.Llama2c.BuildTokenizer.BuildPlan

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Musl.Stdio Mallocng

/-- A common allowance for each edge. The body uses one public malloc or
    fread per edge. The short-read allowance includes fwrite and exit. -/
noncomputable def edgeCost (limit op cl diag : Nat) : Nat :=
  256+callsBudget Img.image "malloc" allocSpec 0+(144*limit+100)+
    messageCostWith (callsBudget Img.image "fwrite" Fwrite.directSpec limit)+op+cl+messageCostWith diag

/-- The open and close allowances can be chosen uniformly in task. The
    diagnostic allowance is carried in the activation's size. -/
structure Budgets (p : Plan) (op cl diag : Nat) : Prop where
  opened : CallsBudgetAt Img.image "fopen" (Llama2c.ReadCheckpoint.relax (Fopen.invariantSpec p.tid)) p.limit op
  closed : CallsBudgetAt Img.image "fclose" (CloseDirection.spec p.tid) p.limit cl
  diagnostic : CallsBudgetAt Img.image "fprintf" (Failure.openFile.messageSpec p.session) p.limit diag

noncomputable abbrev Walk {K : Knows} (L : Lifting Img.image K) {α : Type}
    (p : Plan) (s : Frames) (obs : KernelState → Decision → List α) (base : List α)
    (n : Nat) (prior : Log) (label : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData) :=
  CallsSegment L p.tid obs (CallsEnd (K:=K) Img.image spec p s p.tid obs base) n
    (base++callsObserved obs prior) (block label body v m s)

section
variable {K : Knows} {L : Lifting Img.image K} {α : Type} {p : Plan} {s : Frames}
    {obs : KernelState → Decision → List α} {base : List α} {op cl diag : Nat}

private theorem stopped {rs : Log} {u : Thread KernelData} (h : ExitOneAt p.session p.tid u) (ok : SafeLog rs) :
    CallsEnd (K:=K) Img.image spec p s p.tid obs base (base++callsObserved obs rs) u :=
  .inl (.inr ⟨.inl (h.imp (fun _ _ _ => True.intro)),rs,⟨h,ok⟩,rfl⟩)

theorem walkMalloc (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    (a : Allocation) {i v m rs n} (g : AllocateAt p a i ⟨v,m⟩ rs) (task : CallsTaskEntry m p.tid)
    (next : ∀ x k hist, p.holds a.next i x k hist → CallsTaskEntry k p.tid →
      Walk L p s obs base n hist (a.label+1) a.afterBody x k) :
    Walk L p s obs base (edgeCost p.limit op cl diag+n) rs a.label a.body v m := by
  let c : Call := ⟨v,m⟩
  apply (mallocGame mallocA obs (base++callsObserved obs rs) _ a c s n g.room task ?_).mono
  · unfold edgeCost; omega
  · intro w args
    obtain ⟨hc,e,pre,post⟩ := g.call w args
    refine ⟨hc,e,pre,fun o tail actual current => ?_⟩
    have seg := next o.values o.store (rs++tail) (post o tail actual) current
    simpa only [Walk,callsObserved,List.flatMap_append,List.append_assoc] using seg

theorem walkRead (f : Field) {i v m rs n} (task : CallsTaskEntry m p.tid)
    (g : RegularAt p f i v m rs ∨ MissingAt p f v m rs)
    (next : ∀ x k hist, p.holds f.next i x k hist → CallsTaskEntry k p.tid →
      Walk L p s obs base n hist (f.label+2) f.successBody x k) :
    Walk L p s obs base (edgeCost p.limit op cl diag+n) rs f.label f.body v m := by
  have cost : messageCost .short p.session p.limit=messageCostWith (callsBudget Img.image "fwrite" Fwrite.directSpec p.limit) := rfl
  rcases g with regular|null
  · apply (regularReadGame obs (base++callsObserved obs rs) _ f p.session v m s p.limit n regular.ready task ?_ ?_).mono
    · unfold edgeCost; rw [cost]; omega
    · intro w args o tail post full x kept current
      have seg := next x o.store (rs++tail) (regular.full w args o tail post full x kept) current
      simpa only [Walk,callsObserved,List.flatMap_append,List.append_assoc] using seg
    · intro w args o tail post short x kept u writes report term
      have end_ := stopped (K:=K) (s:=s) (obs:=obs) (base:=base) term (regular.stop w args o tail post short x kept writes report)
      simpa only [callsObserved,List.flatMap_append,List.append_assoc] using end_
  · have seg := nullReadGame (L:=L) obs (base++callsObserved obs rs) f p.session v m s p.limit null.ready task
    apply (Calls.mapEnd seg ?_).mono
    · unfold edgeCost; rw [cost]; omega
    · rintro acc u ⟨tail,end_,eq⟩
      have kept := null.history K p.tid tail u end_
      have log : acc=base++callsObserved obs (rs++tail) := by simpa only [callsObserved,List.flatMap_append,List.append_assoc] using eq
      rw [log]
      cases end_ with
      | fault w u tail args cert actual =>
        exact .inr ⟨cert,_,⟨cert,nullLocation actual,kept,(nullFaultWritten p.session actual).trans null.output,null.fault K p.tid w args u tail cert actual⟩,rfl⟩
      | exit w o x u reads writes args short saved report terminal => exact stopped terminal kept

theorem walkTableFault {v m rs} (task : CallsTaskEntry m p.tid) (zero : word v 14=0)
    (hole : (Memory.space m).mappingAt? 0=none) (quiet : NoArmedTimer m) (log : SafeLog rs)
    (output : written p.session m=written p.session p.outer.mem)
    (frame : ∀ u, StepsN Img.image 3 (block 17 b17 v m s) u → p.faultFrame p.tid u rs)
    (process : FaultProcess m p.tid) (low : VectorNull.LowPages (Memory.space m)) :
    Walk L p s obs base 3 rs 17 b17 v m := by
  apply Calls.mapEnd (tableFaultStepsGame (L:=L) obs (base++callsObserved obs rs) v m s zero hole task quiet process low)
  rintro acc u ⟨eq,pc,_,mem,path,_,⟨cert⟩⟩
  exact CallsEnd.of_representedStoreFault rfl cert (rs:=rs) ⟨.inr ⟨cert⟩,⟨0x4044a4,by decide,pc⟩,log,mem ▸ output,frame u path⟩ eq

theorem walkClose {v m rs} (b : Budgets p op cl diag) (task : CallsTaskEntry m p.tid) {e} (g : CloseAt p v m rs e) :
    Walk L p s obs base (edgeCost p.limit op cl diag) rs 20 b20 v m := by
  have seg := closeGameWith (L:=L) obs (base++callsObserved obs rs) p.outer e v m s p.limit cl b.closed (fun _ _ _ h => h.1) task g.stack g.call g.ret
  apply (Calls.mapEnd seg ?_).mono
  · unfold edgeCost; omega
  · rintro acc u ⟨w,mid,o,tail,args,callee,eq,ret,abi,mem,df⟩
    apply CallsEnd.of_returnThread ret (g.finish w args mid tail callee o abi mem df)
    simpa only [callsObserved,List.flatMap_append,List.append_assoc] using eq

end
end ProvableZdr.Llama2c.BuildTokenizer.Build
