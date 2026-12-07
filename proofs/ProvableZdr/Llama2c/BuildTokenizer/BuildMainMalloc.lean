import ProvableZdr.Llama2c.BuildTokenizer.BuildMainStack
import ProvableZdr.Llama2c.Calls.AfterMalloc

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

/-- The caller window and kept ranges for a specific returned heap. A
    surviving allocation witnesses that mallocng remains initialized. -/
theorem mainHeapFromPost {hc : HeapCall} {o H' sp below above live}
    (layout : Llama2c.ReadCheckpoint.StdioLayout hc.E hc.tp sp below above)
    (here : HeapHere hc.E hc.H hc.tp hc.keep hc.call.mem sp below above)
    (post : HeapPost hc o H') (own : live∈H'.allocs) :
    HeapHere hc.E H' hc.tp hc.keep o.store sp below above := by
  have tpForeign : FileHeap.Foreign hc.E hc.tp 8 := by
    rw [layout.tpEq]; exact ⟨(0x416fa0,0x1220),layout.dataSeg,by decide,by decide⟩
  have errnoForeign : FileHeap.Foreign hc.E (errnoAddr hc.tp) 4 := by
    rw [layout.tpEq]; exact ⟨(0x416fa0,0x1220),layout.dataSeg,by decide,by decide⟩
  exact ⟨windowAfter post here.inv layout.codeEq layout.instructions here.window layout.stackForeign,
    post.inv,post.sys,post.errno,here.tpOut,Llama2c.ReadCheckpoint.foreignOff here.stackOff post.inv layout.stackForeign,
    Llama2c.ReadCheckpoint.foreignOff here.tpOff post.inv tpForeign,Llama2c.ReadCheckpoint.foreignOff here.errnoOff post.inv errnoForeign,
    fun z => (initOfAlloc post.inv own z).elim,fun x hx => ⟨(post.keepAfterAtLeastOne x hx).1,(here.keepOff x hx).2⟩,
    fun x hx => (post.keepAfterAtLeastOne x hx).2⟩

/-- The stack, TLS and retained ranges for the next malloc follow from the
    preceding heap post. A live transformer allocation witnesses initialization
    even on the null-return arm. -/
theorem mainHeapAfterMalloc {hc : HeapCall} {o rs sp below above}
    (layout : Llama2c.ReadCheckpoint.StdioLayout hc.E hc.tp sp below above)
    (here : HeapHere hc.E hc.H hc.tp hc.keep hc.call.mem sp below above)
    {live : Range} (resident : live∈hc.H.allocs) (reply : allocSpec.post hc o rs) :
    ∃ H', HeapHere hc.E H' hc.tp hc.keep o.store sp below above ∧ live∈H'.allocs ∧
      HeapPost hc o H' ∧ BytesKept hc.call.mem o.store hc.H.allocs ∧ (∀ a∈hc.H.allocs, a∈H'.allocs) ∧ (word o.values 0=0 ∨ (word o.values 0,(word hc.call.args 7).toNat)∈H'.allocs) := by
  obtain ⟨_,H',post,payload,result⟩ := reply
  have allLive (a : Range) (present : a∈hc.H.allocs) : a∈H'.allocs := by
    rcases result with fail | success
    · rwa [fail.2]
    · rw [success.2.1]; exact List.mem_cons_of_mem _ present
  have own := allLive live resident
  refine ⟨H',mainHeapFromPost layout here post own,own,post,payload,allLive,?_⟩
  rcases result with fail | success
  · exact .inl fail.1
  · right; rw [success.2.1]; exact List.mem_cons_self

/-- The registers at the first return. Both allocator outcomes must reach
    the second request, for 128,000 bytes. -/
structure AtScores (caller c : Call) (v : Regs) (tp : BitVec 64) : Prop where
  object : word v 5=caller.rsp-600
  path : word v 3=word c.args 6
  stack : word v 4=caller.rsp-1048
  bytes : word v 13=128000
  count : word v 15=32000
  fs : word v 53=tp
  df : v[22].get 1=0

theorem mainAtScores {caller v m E H tp keep below above c w o H'}
    (g : MainHeap caller v m E H tp keep below above) (passed : Entered v m c)
    (arg : Allocation.table.args c w) (post : HeapPost ⟨Allocation.table.call c w,E,H,tp,keep⟩ o H') :
    AtScores caller c o.values tp := by
  obtain ⟨a,_⟩ := passed
  obtain ⟨bx,bp,_,r13,_,r15,controls⟩ := post.returns.2.2
  have base : c.rsp=caller.rsp-976 := by rw [a.stack,g.stack]; unfold Llama2c.Main.Argv.sp; bv_omega
  refine ⟨?_,bx.trans arg.path,?_,r13.trans arg.scoreBytes,r15.trans arg.vocabSize,?_,post.df⟩
  · rw [bp,arg.object,a.obj,g.stack]; unfold Llama2c.Main.Argv.sp; bv_omega
  · change word o.values 4=_
    have sp := post.returns.2.1
    change word o.values 4=word w 4+8 at sp
    rw [sp,arg.sp,base]; bv_omega
  · exact (congrArg Prod.fst (controls.trans (arg.controls.trans a.controls))).trans g.fs

theorem mainScoresRoom {caller c v m E H tp keep below above}
    (here : HeapHere E H tp keep m caller.rsp below above) (r : AtScores caller c v tp)
    (depth : 2080≤below) : Allocation.scores.room ⟨v,m⟩ := by
  have guard : slot v=caller.rsp-1056 := by unfold slot; rw [r.stack]; bv_omega
  exact ⟨r.object ▸ here.window.writeAt (by omega : 600≤below) (by decide),
    guard ▸ here.window.writeAt (by omega : 1056≤below) (by decide)⟩

theorem mainScoresFrame {caller c v m tp below} {w : Regs}
    (r : AtScores caller c v tp) (depth : 2080≤below) :
    ∃ W, KeptBytes m (Allocation.scores.call ⟨v,m⟩ w).mem W ∧ ∀ x∈W, InWindow caller.rsp below 0 x := by
  have guard : slot v=caller.rsp-1056 := by unfold slot; rw [r.stack]; bv_omega
  refine ⟨_,(KeptBytes.store m (word v 5) (word v 0)).trans (KeptBytes.store _ (slot v) (0x40421b#64)),?_⟩
  intro x hx
  rcases List.mem_append.mp hx with object | ret
  · obtain rfl := List.mem_singleton.mp object; exact ⟨600,by omega,by change 8≤600+0; decide,r.object⟩
  · obtain rfl := List.mem_singleton.mp ret; exact ⟨1056,by omega,by change 8≤1056+0; decide,guard⟩

theorem mainScoresHeap {caller c v m E H tp keep below above w}
    (here : HeapHere E H tp keep m caller.rsp below above) (r : AtScores caller c v tp)
    (depth : 2080≤below) (_top : 8≤above) :
    HeapHere E H tp keep (Allocation.scores.call ⟨v,m⟩ w).mem caller.rsp below above := by
  obtain ⟨_,frame,inside⟩ := mainScoresFrame (w:=w) r depth
  apply here.kept frame
  intro x hx
  obtain ⟨k,low,fit,addr⟩ := inside x hx
  exact ⟨k,low,by omega,addr⟩

/-- The complete score malloc precondition, including the guard at
    0x40421b. The first return can supply a null vocabulary pointer. -/
theorem mainScoresMalloc {caller v m E H tp keep below above c u mm H' w}
    (g : MainHeap caller v m E H tp keep below above)
    (here : HeapHere E H' tp keep mm caller.rsp below above) (r : AtScores caller c u tp)
    (arg : Allocation.scores.args ⟨u,mm⟩ w)
    /- R35 room/auxv at tokenizer score table malloc. -/
    (scoresRoom : DataRoom (Allocation.scores.call ⟨u,mm⟩ w).mem H' (Budget.need 128000)) : let d := Allocation.scores.call ⟨u,mm⟩ w
      word w 7=128000 ∧ allocSpec.pre (⟨d,E,H',tp,keep⟩ : HeapCall) w d.mem := by
  let d := Allocation.scores.call ⟨u,mm⟩ w
  obtain ⟨size,stack,kept⟩ := arg
  have next := mainScoresHeap (w:=w) here r g.depth g.top
  have room := mainScoresRoom here r g.depth
  have guard : slot u=caller.rsp-1056 := by unfold slot; rw [r.stack]; bv_omega
  have sp : d.rsp=caller.rsp-1056 := stack.trans guard
  have ret : d.ret=0x40421b := by
    change memLoad (memStore _ (slot u) (0x40421b#64)) (word w 4) 64=_
    rw [stack]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _
      ((KeptBytes.store mm (word u 5) (word u 0)).writable room.2)
  have depth := g.depth
  have top := g.top
  have ok : d.Returnable := ⟨sp ▸ next.window.readAt (by omega : 1056≤below) (by omega),ret ▸ (by decide)⟩
  have align : d.rsp.toNat%16=8 := by
    rw [sp,show (caller.rsp-1056).toNat=caller.rsp.toNat-1056 from next.window.at_ (by omega : 1056≤below)]; have := next.window.low; have := g.align; omega
  have paid : DataRoom d.mem H' (Budget.need (word w 7).toNat) := by
    rw [size,r.bytes]; exact scoresRoom
  exact ⟨size.trans r.bytes,next.pre g.code rfl sp (by change 1056+1024≤below; omega) top ok
    ((congrArg (Value.get 64) (kept.get 53 (by decide) (by decide))).trans r.fs)
    ((congrArg (Value.get 1) (kept.get 22 (by decide) (by decide))).trans r.df) align g.errno (fun _ eq _ => Option.some.inj eq ▸ paid) g.retained,heapReplyRule _⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
