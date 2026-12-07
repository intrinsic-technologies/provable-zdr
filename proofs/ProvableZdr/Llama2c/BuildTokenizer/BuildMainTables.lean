import ProvableZdr.Llama2c.BuildTokenizer.BuildMainMalloc

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

/-- The physical state at block 1 or block 2, before any table access. A null
    return from either allocation is retained until the first use in the loop. -/
structure MainTableState (caller outer : Call) (E : HeapEnv) (tp : BitVec 64)
    (keep : List Range) (below above : Nat) (live : Range) (v : Regs) (m : KernelData)
    (rs : Log) (size : Nat) (H : HeapState) : Prop where
  regs : AtScores caller outer v tp
  heap : HeapHere E H tp keep m caller.rsp below above
  transformer : live∈H.allocs
  allocation : word v 0=0 ∨ (word v 0,size)∈H.allocs
  history : SafeLog rs

theorem mainTableReturnWith {caller v m E H tp keep below above c w o rs live}
    (g : MainHeap caller v m E H tp keep below above) (passed : Entered v m c)
    (layout : Llama2c.ReadCheckpoint.StdioLayout E tp caller.rsp below above) (resident : live∈H.allocs)
    (arg : Allocation.table.args c w)
    {More : HeapState → Prop}
    (extra : ∀ H', HeapPost ⟨Allocation.table.call c w,E,H,tp,keep⟩ o H' →
      BytesKept (Allocation.table.call c w).mem o.store H.allocs → (∀ x∈H.allocs,x∈H'.allocs) → More H')
    (reply : allocSpec.post ⟨Allocation.table.call c w,E,H,tp,keep⟩ o rs) :
    ∃ H', More H' ∧ MainTableState caller c E tp keep below above live o.values o.store rs 256000 H' := by
  let hc : HeapCall := ⟨Allocation.table.call c w,E,H,tp,keep⟩
  obtain ⟨H',here,own,post,bytes,sameH,alloc⟩ :=
    mainHeapAfterMalloc (hc:=hc) layout (mainFirstHeap g passed) resident reply
  have req : (word hc.call.args 7).toNat=256000 := by change (word w 7).toNat=_; rw [arg.bytes]; rfl
  exact ⟨H',extra H' post bytes sameH,mainAtScores g passed arg post,here,own,req ▸ alloc,reply.1.allowed⟩

theorem mainTableReturn {caller v m E H tp keep below above c w o rs live}
    (g : MainHeap caller v m E H tp keep below above) (passed : Entered v m c)
    (layout : Llama2c.ReadCheckpoint.StdioLayout E tp caller.rsp below above) (resident : live∈H.allocs)
    (arg : Allocation.table.args c w)
    (reply : allocSpec.post ⟨Allocation.table.call c w,E,H,tp,keep⟩ o rs) :
    ∃ H', MainTableState caller c E tp keep below above live o.values o.store rs 256000 H' := by
  obtain ⟨H',_,state⟩ := mainTableReturnWith g passed layout resident arg (More:=fun _ => True)
    (fun _ _ _ _ => True.intro) reply
  exact ⟨H',state⟩

private theorem afterScoreRegs {caller outer u tp m w E H keep o H'}
    (r : AtScores caller outer u tp) (arg : Allocation.scores.args ⟨u,m⟩ w)
    (post : HeapPost ⟨Allocation.scores.call ⟨u,m⟩ w,E,H,tp,keep⟩ o H') : AtScores caller outer o.values tp := by
  obtain ⟨_,stack,k⟩ := arg
  obtain ⟨bx,bp,_,r13,_,r15,ctrl⟩ := post.returns.2.2
  have same (i : Nat) (hi : i<Reg.count) (keep : i∉([4,7] : List Nat)) :
      word w i hi=word u i hi := congrArg (Value.get 64) (k.get i hi keep)
  refine ⟨bp.trans ((same 5 (by decide) (by decide)).trans r.object),
    bx.trans ((same 3 (by decide) (by decide)).trans r.path),?_,
    r13.trans ((same 13 (by decide) (by decide)).trans r.bytes),
    r15.trans ((same 15 (by decide) (by decide)).trans r.count),
    (congrArg Prod.fst ctrl).trans ((same 53 (by decide) (by decide)).trans r.fs),post.df⟩
  have sp := post.returns.2.1
  change word o.values 4=word w 4+8 at sp
  rw [sp,stack]; unfold slot; rw [r.stack]; bv_omega

/-- Both tables now have the correct allocation size or a null pointer.
    The stored vocabulary address in the reached memory is the first reply's
    RAX, including when the second allocation fails. -/
theorem mainScoresReturnWith {caller c u m E H tp keep below above live prior w o rs}
    (before : MainTableState caller c E tp keep below above live u m prior 256000 H)
    (layout : Llama2c.ReadCheckpoint.StdioLayout E tp caller.rsp below above)
    (covered : FileHeap.Covered keep (word u 5) 8) (depth : 2080≤below) (top : 8≤above)
    (arg : Allocation.scores.args ⟨u,m⟩ w)
    {More : HeapState → Prop}
    (extra : ∀ H', HeapPost ⟨Allocation.scores.call ⟨u,m⟩ w,E,H,tp,keep⟩ o H' →
      BytesKept (Allocation.scores.call ⟨u,m⟩ w).mem o.store H.allocs → (∀ x∈H.allocs,x∈H'.allocs) → More H')
    (reply : allocSpec.post ⟨Allocation.scores.call ⟨u,m⟩ w,E,H,tp,keep⟩ o rs) :
    ∃ H', More H' ∧ MainTableState caller c E tp keep below above live o.values o.store (prior++rs) 128000 H' ∧
      memLoad o.store (word o.values 5) 64=word u 0 ∧
      (word u 0=0 ∨ (word u 0,256000)∈H'.allocs) := by
  let hc : HeapCall := ⟨Allocation.scores.call ⟨u,m⟩ w,E,H,tp,keep⟩
  obtain ⟨H',here,own,post,bytes,sameH,alloc⟩ :=
    mainHeapAfterMalloc (hc:=hc) layout (mainScoresHeap (w:=w) before.heap before.regs depth top) before.transformer reply
  have regs := afterScoreRegs before.regs arg post
  have req : (word hc.call.args 7).toNat=128000 := by
    change (word w 7).toNat=_; rw [arg.1,before.regs.bytes]; rfl
  have log : SafeLog (prior++rs) := by
    intro r hr; rcases List.mem_append.mp hr with h | h
    · exact before.history r h
    · exact reply.1.allowed r h
  refine ⟨H',extra H' post bytes sameH,⟨regs,here,own,req ▸ alloc,log⟩,?_,before.allocation.imp id (sameH _)⟩
  rw [regs.object,←before.regs.object]
  have saved := coveredLoad (hc:=hc) post covered (n:=64) (by decide)
  apply saved.trans
  have guard : slot u=caller.rsp-1056 := by unfold slot; rw [before.regs.stack]; bv_omega
  have w0 := before.heap.window
  have apart : Apart m (word u 5) 8 (slot u) 8 := by
    rw [before.regs.object,guard]; exact w0.apartAt (k:=600) (k':=1056) (n:=8) (n':=8) (by omega : 600≤below) (by omega : 1056≤below) (by omega) (by omega) (by decide)
  have room := mainScoresRoom before.heap before.regs depth
  change memLoad (memStore (memStore m _ _) (slot u) _) (word u 5) 64=_
  rw [memLoad_memStore_apart_kernel _ _ room.1.1 (Apart.of_space' (space_memStore ..) apart)]
  exact memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ room.1

theorem mainScoresReturn {caller c u m E H tp keep below above live prior w o rs}
    (before : MainTableState caller c E tp keep below above live u m prior 256000 H)
    (layout : Llama2c.ReadCheckpoint.StdioLayout E tp caller.rsp below above)
    (covered : FileHeap.Covered keep (word u 5) 8) (depth : 2080≤below) (top : 8≤above)
    (arg : Allocation.scores.args ⟨u,m⟩ w)
    (reply : allocSpec.post ⟨Allocation.scores.call ⟨u,m⟩ w,E,H,tp,keep⟩ o rs) :
    ∃ H', MainTableState caller c E tp keep below above live o.values o.store (prior++rs) 128000 H' ∧
      memLoad o.store (word o.values 5) 64=word u 0 ∧
      (word u 0=0 ∨ (word u 0,256000)∈H'.allocs) := by
  obtain ⟨H',_,state⟩ := mainScoresReturnWith before layout covered depth top arg (More:=fun _ => True)
    (fun _ _ _ _ => True.intro) reply
  exact ⟨H',state⟩

/-- The entry form, keeping the allocator's post. -/
theorem mainTableReturnWithPost {caller v m E H tp keep below above c w o rs live}
    (g : MainHeap caller v m E H tp keep below above) (passed : Llama2c.Main.LegPlans.Arguments .tokenizer v m c)
    (layout : Llama2c.ReadCheckpoint.StdioLayout E tp caller.rsp below above) (resident : live∈H.allocs)
    (arg : Allocation.table.args c w)
    (reply : allocSpec.post ⟨Allocation.table.call c w,E,H,tp,keep⟩ o rs) :
    ∃ H', HeapPost ⟨Allocation.table.call c w,E,H,tp,keep⟩ o H' ∧
      MainTableState caller c E tp keep below above live o.values o.store rs 256000 H' :=
  mainTableReturnWith g (EntryArgs.ofArguments g passed) layout resident arg
    (More:=fun H' => HeapPost ⟨Allocation.table.call c w,E,H,tp,keep⟩ o H') (fun _ post _ _ => post) reply

/-- The score allocation, keeping the allocator's post. -/
theorem mainScoresReturnWithPost {caller c u m E H tp keep below above live prior w o rs}
    (before : MainTableState caller c E tp keep below above live u m prior 256000 H)
    (layout : Llama2c.ReadCheckpoint.StdioLayout E tp caller.rsp below above)
    (covered : FileHeap.Covered keep (word u 5) 8) (depth : 2080≤below) (top : 8≤above)
    (arg : Allocation.scores.args ⟨u,m⟩ w)
    (reply : allocSpec.post ⟨Allocation.scores.call ⟨u,m⟩ w,E,H,tp,keep⟩ o rs) :
    ∃ H', HeapPost ⟨Allocation.scores.call ⟨u,m⟩ w,E,H,tp,keep⟩ o H' ∧
      MainTableState caller c E tp keep below above live o.values o.store (prior++rs) 128000 H' ∧
      memLoad o.store (word o.values 5) 64=word u 0 ∧
      (word u 0=0 ∨ (word u 0,256000)∈H'.allocs) :=
  mainScoresReturnWith before layout covered depth top arg
    (More:=fun H' => HeapPost ⟨Allocation.scores.call ⟨u,m⟩ w,E,H,tp,keep⟩ o H') (fun _ post _ _ => post) reply

end ProvableZdr.Llama2c.BuildTokenizer.Build
