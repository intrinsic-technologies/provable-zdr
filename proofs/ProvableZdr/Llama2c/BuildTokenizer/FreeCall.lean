import ProvableZdr.Llama2c.BuildTokenizer.FreePlan

namespace ProvableZdr.Llama2c.BuildTokenizer.Free
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.free_tokenizer Mallocng
open Prelude.Execution.CallingConvention (mxcsrControlBits)

abbrev Safe (rs : Replies) := ∀ r∈rs, replyRule r

theorem safeAppend {a b : Replies} (left : Safe a) (right : Safe b) : Safe (a++b) :=
  fun r hr => (List.mem_append.mp hr).elim (left r) (right r)

noncomputable abbrev Walk {K : Knows} (L : Lifting Img.image K) {α : Type} (p : Plan) (s : Frames) (obs : KernelState → Decision → List α) (base : List α)
    (n : Nat) (prior : Replies) (i : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData) :=
  CallsSegment L p.tid obs (CallsEnd (K:=K) Img.image spec p s p.tid obs base) n (base++callsObserved obs prior) (block i b v m s)

theorem HeapAt.prepared {p i H c hc m} (a : HeapAt p i H c hc) (d : State p i m H) (r : Ready p) (bound : i≤32002)
    (ptr : word c.args 7=p.address i) : (freeSpec replyRule).pre hc c.args c.mem := by
  obtain null|⟨n,live⟩ := r.allocations.owned bound
  · exact ⟨a.pre,.inl (ptr.trans null),heapReplyRule _⟩
  · exact ⟨a.pre,.inr ⟨n,by rw [ptr,a.heap,d.allocs]; exact live⟩,heapReplyRule _⟩

theorem TailHeapAt.prepared {p H c hc m} (a : TailHeapAt p H c hc) (d : State p 32002 m H) (r : Ready p)
    (ptr : word c.args 7=p.address 32002) : (freeSpec replyRule).pre hc c.args c.mem := by
  obtain null|⟨n,live⟩ := r.allocations.owned (Nat.le_refl 32002)
  · exact ⟨a.pre,.inl (ptr.trans null),heapReplyRule _⟩
  · exact ⟨a.pre,.inr ⟨n,by rw [ptr,a.heap,d.allocs]; exact live⟩,heapReplyRule _⟩

theorem TailHeapAt.advance {p H c hc m} (a : TailHeapAt p H c hc) (d : State p 32002 m H)
    (ptr : word c.args 7=p.address 32002) {o H'} (_hp : HeapPost hc o H' freeScratch none)
    (allocs : H'.allocs=hc.H.allocs.filter (·.1 != word hc.call.args 7)) : H'.allocs=p.remaining 32003 := by
  rw [allocs,a.heap,d.allocs,a.call,ptr]; rfl

theorem HeapAt.advance {p i H c hc m} (a : HeapAt p i H c hc) (d : State p i m H)
    (ptr : word c.args 7=p.address i) {o H'} (_hp : HeapPost hc o H' freeScratch none)
    (allocs : H'.allocs=hc.H.allocs.filter (·.1 != word hc.call.args 7)) : H'.allocs=p.remaining (i+1) := by
  rw [allocs,a.heap,d.allocs,a.call,ptr]; rfl

theorem RegsAt.after {p a v m w hc o H} (r : RegsAt p v) (args : Passed a v w m)
    (call : hc.call=a.child v w m) (hp : HeapPost hc o H freeScratch none) :
    RegsAt p o.values ∧ word o.values 3=word w 3 := by
  have abi := hp.returns
  rw [call] at abi
  obtain ⟨_,sp,bx,bp,r12,r13,r14,r15,controls⟩ := abi
  have sp' : word o.values 4=word v 4 := by change _=word w 4+8 at sp; rw [sp,args.sp,BitVec.sub_add_cancel]
  have k := args.kept
  refine ⟨⟨sp'.trans r.sp,bp.trans ((congrArg (Value.get 64) (k.get 5 (by decide) (by decide))).trans r.obj),?_,?_,?_,?_,?_,hp.df⟩,bx⟩
  · exact r12.trans ((congrArg (Value.get 64) (k.get 12 (by decide) (by decide))).trans r.r12)
  · exact r13.trans ((congrArg (Value.get 64) (k.get 13 (by decide) (by decide))).trans r.r13)
  · exact r14.trans ((congrArg (Value.get 64) (k.get 14 (by decide) (by decide))).trans r.r14)
  · exact r15.trans ((congrArg (Value.get 64) (k.get 15 (by decide) (by decide))).trans r.r15)
  · exact controls.trans ((savedControls_of_eq (congrArg (Value.get 64) (k.get 53 (by decide) (by decide)))
      (congrArg (fun z : Value => mxcsrControlBits (z.get 32)) (k.get 39 (by decide) (by decide)))).trans r.controls)

/-- The active return frame names the piece-loop guard or the next array release. -/
def Site.frames (a : Site) (outer : Frames) : Frames :=
  .call "free_tokenizer" (a.label+1) (some ⟨64,a.guard⟩)::outer

theorem Site.pops {a : Site} {outer : Frames} {hc : HeapCall} {o J}
    (guard : hc.call.ret = a.guard) (post : HeapPost hc o J freeScratch none) :
    Thread.ret Img.image (a.frames outer) o = .next (block (a.label+1) a.after o.values o.store outer) := by
  have tag := post.returns.1.trans (congrArg (fun q : BitVec 64 => some (⟨64,q⟩ : Value)) guard)
  unfold Site.frames
  rw [Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]
  cases a <;> rfl

/-- The same returned heap and bank advance the loop ordinal in the native
contract and in the exact-prefix machine walk. -/
theorem HeapAt.next {p a i v m H w hc o J} (admits : HeapAt p i H (a.child v w m) hc)
    (ready : Ready p) (regs : RegsAt p v) (old : State p i m H)
    (index : a=.piece → word v 3=BitVec.ofNat 64 i) (passed : Passed a v w m)
    (ptr : word (a.child v w m).args 7=p.address i) (apart : GuardApart p i m (word v 4-8))
    (post : HeapPost hc o J freeScratch none) (filtered : J.allocs=hc.H.allocs.filter (·.1 != word hc.call.args 7))
    (kept : BytesKept hc.call.mem o.store J.allocs) :
    RegsAt p o.values ∧ State p (i+1) o.store J ∧ (a=.piece → word o.values 3=BitVec.ofNat 64 (i+1)) := by
  have allocs := admits.advance old ptr post filtered
  have pushed : MemoryAt p i hc.call.mem := admits.call ▸ old.mem.push apart a.guard
  have mem := pushed.afterFree post kept admits.obj admits.bank (fun hi => allocs ▸ ready.allocations.vocab (Nat.le_of_lt hi))
  obtain ⟨after,bx⟩ := regs.after passed admits.call post
  refine ⟨after,⟨mem,allocs,admits.live o J post filtered kept⟩,?_⟩
  intro piece
  rw [bx,passed.index,ite_eq_left piece,index piece,BitVec.ofNat_add]
  rfl

noncomputable def callCost (n : Nat) := 4+(heapCost+(n+1))

/-- Execute one linked call and return to its precise continuation. The
    surviving allocation list and every remaining piece pointer are rederived
    from the allocator's returned heap, protected bytes and caller stack. -/
theorem callGame {K : Knows} {L : Lifting Img.image K} {α : Type} {p : Plan} {s : Frames}
    {obs : KernelState → Decision → List α} {base : List α} {i v m H rs n} (ready : Ready p)
    (a : Site) (here : a.atIndex i) (bound : i≤32002) (r : RegsAt p v) (d : State p i m H)
    (index : a=.piece → word v 3=BitVec.ofNat 64 i) (cur : CallsTaskEntry m p.tid) (log : Safe rs)
    (next : ∀ (o : CFG.Output Value KernelData Reg.count) H' tail, RegsAt p o.values → State p (i+1) o.store H' →
      (a=.piece → word o.values 3=BitVec.ofNat 64 (i+1)) → CallsTaskEntry o.store p.tid → Safe (rs++tail) →
      o.values[22].get 1=0 →
      Walk L p s obs base n (rs++tail) (a.label+1) a.after o.values o.store) :
    Walk L p s obs base (callCost n) rs a.label a.body v m := by
  obtain ⟨wr,separate⟩ := ready.push a i v m H here d r
  obtain ⟨reads,value⟩ := d.site r here index
  obtain ⟨w,site,args⟩ := callSite a v m s reads wr
  let c := a.child v w m
  obtain ⟨hc,adm⟩ := ready.allocate a i v m H here d r index w args
  have ptr : word c.args 7=p.address i := args.pointer.trans value
  have heap := adm.prepared d ready bound ptr
  let st := a.frames s
  obtain ⟨u,enter,game⟩ := Calls.budget (Llama2c.ReadCheckpoint.relax_satisfies (public_free_satisfies replyRule)) 0 hc w c.mem (Nat.le_refl _) heap st
  change _=Thread.Outcome.ofOption (Thread.enterFn Img.image "free" w c.mem st) at site
  rw [enter] at site
  have path := StepsN.of_blockStep (F:=ir Img.place_free_tokenizer) lookup site
  have fr := KeptBytes.store m (word v 4-8) a.guard
  obtain ⟨_,eq⟩ := fr.eq
  have current : CallsTaskEntry c.mem p.tid := by change CallsTaskEntry (memStore m _ _) p.tid; rw [eq]; exact cur.of_tasks rfl rfl
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr enter)
  have guard : hc.call.ret=a.guard := by
    rw [adm.call]; change memLoad c.mem (word w 4) 64=_; rw [args.sp]
    exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ wr
  have seg : CallsSegment L p.tid obs (CallsEnd (K:=K) Img.image spec p s p.tid obs base) (heapCost+(n+1)) (base++callsObserved obs rs) u := by
    apply Calls.resumeOrStop (game K L p.tid current.current current.alone α obs _) (store ▸ current)
    · intro o tail post task
      obtain ⟨trace,H',hp,allocs,kept⟩ := post
      have ret := Site.pops (outer:=s) guard hp
      obtain ⟨after,data,roll⟩ := adm.next ready r d index args ptr separate hp allocs kept
      have run := next o H' tail after data roll task (safeAppend log trace.allowed) hp.df
      refine ⟨_,ret,?_⟩; simpa only [Walk,callsObserved,List.flatMap_append,List.append_assoc] using run
    · intro _ _ _ no; exact no.elim
    · intro _ _ _ no; exact no.elim
  have loc (l : ExpiryLocalImage Img.image) := l "free_tokenizer" _ a.label (a.body Img.place_free_tokenizer) lookup
    (show (ir Img.place_free_tokenizer).blocks a.label=some (a.body Img.place_free_tokenizer) by cases a <;> rfl)
  have len : max 1 (((ir Img.place_free_tokenizer).counts a.label).length-0)≤4 := by cases a <;> decide
  exact (CallsInvariant.steps loc path seg).mono (Nat.add_le_add_right len _)

end ProvableZdr.Llama2c.BuildTokenizer.Free
