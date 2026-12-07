import ProvableZdr.Llama2c.MapWeights.MallocWith
import ProvableZdr.Llama2c.MapWeights.ReturnRank
import ProvableZdr.Llama2c.MapWeights.Chain
import ProvableZdr.Llama2c.MapWeights.MallocRank

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth Interior Img Img.Fn.memory_map_weights

/-- The rank at the exact public malloc entry, conditional on a ranked
    continuation at its first physical RET. -/
def RankedMallocAt (l : Launch) (p : Plan) (R : List Decision → State image → Prop)
    (stop : KernelState → Prop) (ds : List Decision) : Prop :=
  ∀ {g H a v m after s w q x t b}, SiteInputs p g H a v m after →
    a.Args v w → a.CalleeAt v m w →
    Thread.enterFn image "malloc" w (a.pushed v m) (a.frames s) = some t →
    (Ladder.trace P l.initial q).ending = .exhausted → atPrefix l q = x.machine →
    R q x → Agrees instrs.lifting x → Running x l.tid t → OnlyTask x.machine l.tid →
    HeapAt l q H → MapperPops l ds q (g.map (fun e => e.alloc.bytes)) → heapCallsClosed l q →
    (∀ {o rs J}, CallOut p g H a v m w o rs J →
      RankedAt (l:=l) R stop ds (g.map (fun e => e.alloc.bytes)++[a.bytes]) J
        (block (a.callLabel+1) a.resumeBody o.values o.store s) b) →
    RankedSites l stop q x (b + rankedMallocCost l)

/-- The ordinary frame and the native entry facts used between two mallocs. -/
structure ChainWith (l : Launch) (p : Plan) (R : List Decision → State image → Prop)
    (reserve : Nat) : Prop where
  frame : RankFrame l R
  ready : Ready p
  tid : p.tid = l.tid
  env : p.env = heapEnv l
  fault : ∀ {q x}, R q x → FaultExit.StoreInputs l reserve x

namespace ChainWith
variable {l p R reserve ds stop} (c : ChainWith l p R reserve)

noncomputable def siteCostWith (l : Launch) (bound budget : Nat) : Nat :=
  ((budget+bound)+rankedMallocCost l)+16

include c in
/-- Execute the call block with all interleaved timers, then compose its public
    allocator and its native landing with the same selected physical heap. -/
theorem siteWith {g H a v m after bound label body next s b}
    (alloc : RankedMallocAt l p R stop ds) (room : reserve ≤ b)
    (at_ : ∀ {k}, TimersExpired m k → SiteInputs p g H a v k after ∧
      SiteLanding p g H a v k bound label body next)
    (finish : ∀ e J v' m', next e J v' m' →
      RankedAt (l:=l) R stop ds ((g++[e]).map (fun e => e.alloc.bytes)) J (block label body v' m' s) b) :
    RankedAt (l:=l) R stop ds (g.map (fun e => e.alloc.bytes)) H (block a.callLabel a.callBody v m s)
      (siteCostWith l bound b) := by
  obtain ⟨site,_⟩ := at_ (.refl m)
  obtain ⟨w,step,args,callee⟩ := Allocation.mallocEntryAt site.room s
  have found : image.func "malloc" = some (Fn.malloc.ir place_malloc) := Musl.Stdio.FileHeap.publicLookup false
  obtain ⟨t,enter⟩ : ∃ t, Thread.enterFn image "malloc" w (a.pushed v m) (a.frames s) = some t := by
    rw [Thread.enterFn_of_func found]; exact ⟨_,rfl⟩
  rw [enter] at step
  apply c.frame.span (MapperSteps.blockAt lookup step a.callLength)
  intro q x point
  obtain ⟨actual,run,shift⟩ := point.running
  obtain ⟨k,times,actualEntry,store⟩ := Allocation.enterAfterTimers enter shift
  obtain ⟨site,land⟩ := at_ times
  have pushed := site.live.stores c.ready (Allocation.pushFrame a v k) site.pieces
  have mem : (atPrefix l q).external = a.pushed v k :=
    (congrArg (fun z : KernelState => z.external) point.state).trans
      ((running_relation point.agrees run).store.symm.trans store)
  have ledger := point.held.2
  have heap : HeapAt l q H := ⟨mem ▸ c.env ▸ pushed.heap.inv,ledger.base,ledger.history⟩
  apply alloc site args (callee.afterTimers times) actualEntry point.exhausted point.state point.held.1
    point.agrees run point.only heap ledger.paid ledger.closed
  intro o rs J post
  apply (land s post).rankedSites c.frame c.tid post
  · intro q y held
    have f := c.fault held
    exact {f with budget := Nat.le_trans f.budget room}
  · intro v' m' ready q y point
    apply finish ⟨a,word o.values 0,rs⟩ J v' m' ready (q:=q) (x:=y)
    simpa only [List.map_append,List.map_cons,List.map_nil] using point

end ChainWith

/-- The final reader block receives the accumulated native post, all ten
    receipts and the selected heap at the actual physical return. -/
def RankedBack (l : Launch) (p : Plan) (R : List Decision → State image → Prop)
    (stop : KernelState → Prop) (ds : List Decision) (caller : Frames) (b : Nat) : Prop :=
  ∀ tok emb qd kd vd ad gd dd ud cd, let g := [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd]
    ∀ {o J q y}, FinalAt p g (FinalC p tok emb qd kd vd ad gd dd ud cd) o J →
    (Ladder.trace P l.initial q).ending = .exhausted → atPrefix l q = y.machine →
    R q y → Agrees instrs.lifting y → Running y l.tid (readerBack o.values o.store caller) →
    OnlyTask y.machine l.tid → HeapAt l q J → MapperPops l ds q (g.map (fun e => e.alloc.bytes)) →
    heapCallsClosed l q → RankedSites l stop q y b

namespace ChainWith
variable {l p R ds stop reserve} (c : ChainWith l p R reserve)

include c in
private theorem epilogueWith {g C ud cd J v m caller b}
    (saved : p.outer.ret = 0x4020d8) (last : AtEpilogue p g C ud cd J v m)
    (finish : ∀ {o q y}, FinalAt p (g++[cd]) (fun k =>
        ((C k ∧ Holds (word p.outer.args 7+80) 64 ud.ptr k) ∧ Descriptors k p.map cd.ptr .classifier 1) ∧
        Holds (word p.outer.args 7+96) 64 cd.ptr k) o J →
      (Ladder.trace P l.initial q).ending = .exhausted → atPrefix l q = y.machine →
      R q y → Agrees instrs.lifting y → Running y l.tid (readerBack o.values o.store caller) →
      OnlyTask y.machine l.tid → HeapAt l q J → MapperPops l ds q ((g++[cd]).map (fun e => e.alloc.bytes)) →
      heapCallsClosed l q → RankedSites l stop q y b) :
    RankedAt (l:=l) R stop ds ((g++[cd]).map (fun e => e.alloc.bytes)) J
      (block 32 (b32 π) v m (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) (b+10) := by
  obtain ⟨o,done_,post⟩ := last
  let s := Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller
  have tag := post.abi.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64,pc⟩ : Value)) saved)
  have go : (block 32 (b32 π) v m s).blockStep image = .next (readerBack o.values o.store caller) :=
    ((Thread.blockStep_eq_done done_).2 s).trans
      (Llama2c.ReadCheckpoint.retTo (i:=22) (body:=Fn.read_checkpoint.b22 place_read_checkpoint) rfl tag)
  apply c.frame.span (MapperSteps.blockAt lookup go (by decide))
  intro q x point
  obtain ⟨_,run,k,times,rfl⟩ := point.running
  have actual : FinalAt p (g++[cd]) _ {o with store := k} J := post.afterTimers times
  have mem : (atPrefix l q).external = k :=
    (congrArg (fun z : KernelState => z.external) point.state).trans (running_relation point.agrees run).store.symm
  have ledger := point.held.2
  exact finish actual point.exhausted point.state point.held.1 point.agrees run point.only
    ⟨mem ▸ c.env ▸ actual.live.heap.inv,ledger.base,ledger.history⟩ ledger.paid ledger.closed

noncomputable def descriptorCostWith (l : Launch) (reserve : Nat) : Nat :=
  [245,240,240,240,240,240,240].foldr (siteCostWith l) (siteCostWith l 5 (reserve+10)+6)

include c in
theorem descriptorsWith {tok emb H v m caller}
    (alloc : RankedMallocAt l p R stop ds) (saved : p.outer.ret = 0x4020d8)
    (at8 : AtQuery p tok emb H v m) (finish : RankedBack l p R stop ds caller reserve) :
    RankedAt (l:=l) R stop ds ([tok,emb].map (fun e => e.alloc.bytes)) H
      (block 8 (b8 π) v m (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) (descriptorCostWith l reserve) := by
  dsimp only [descriptorCostWith,List.foldr]
  apply c.siteWith alloc (by simp only [siteCostWith]; omega) (fun hist => (at8.afterTimers hist).siteAndLanding c.ready)
  intro qd _ _ _ at12
  apply c.siteWith alloc (by simp only [siteCostWith]; omega) (fun hist => (at12.afterTimers hist).siteAndLanding c.ready)
  intro kd _ _ _ at15
  apply c.siteWith alloc (by simp only [siteCostWith]; omega) (fun hist => (at15.afterTimers hist).siteAndLanding c.ready)
  intro vd _ _ _ at18
  apply c.siteWith alloc (by simp only [siteCostWith]; omega) (fun hist => (at18.afterTimers hist).siteAndLanding c.ready)
  intro ad _ _ _ at21
  apply c.siteWith alloc (by simp only [siteCostWith]; omega) (fun hist => (at21.afterTimers hist).siteAndLanding c.ready)
  intro gd _ _ _ at24
  apply c.siteWith alloc (by simp only [siteCostWith]; omega) (fun hist => (at24.afterTimers hist).siteAndLanding c.ready)
  intro dd _ _ _ at27
  apply c.siteWith alloc (by simp only [siteCostWith]; omega) (fun hist => (at27.afterTimers hist).siteAndLanding c.ready)
  intro ud _ _ _ at30
  obtain ⟨w,branch,site⟩ := at30.classifier c.ready (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)
  apply c.frame.span branch
  apply c.siteWith alloc (by omega) (fun hist => (site.afterTimers hist).siteAndLanding c.ready
    (fun _ h => h.1.1.1.1.1.1.1.1.1.1.1.1.1.saves))
  intro cd _ _ _ epilogue
  exact c.epilogueWith saved epilogue (finish tok emb qd kd vd ad gd dd ud cd)


private theorem descriptorRoom (l : Launch) (reserve : Nat) : reserve ≤ descriptorCostWith l reserve := by
  simp only [descriptorCostWith,List.foldr,siteCostWith]
  omega

theorem AtTokens.inputsAndLanding {p v m} (at_ : AtTokens p v m) (r : Ready p) :
    SiteInputs p [] p.initial (.descriptor .tokens) v m Allocation.all.tail ∧
    SiteLanding p [] p.initial (.descriptor .tokens) v m 9 4 (b4 π) (AtEmbedding p) := by
  refine ⟨⟨at_.live,at_.callRoom r,trivial,at_.callPieces r,at_.sp,
    (congrArg Prod.fst at_.controls).trans r.tls,by rw [at_.df]; exact r.direction,rfl⟩,?_⟩
  intro s w o rs J out
  rcases at_.resume r s out with ⟨null,u,steps,stuck⟩ | ⟨v',⟨k,le,steps⟩,emb⟩
  · exact .inl ⟨null,u,MapperSteps.ofBlockPrefix lookup rfl steps (by decide)
      (by change 4 ≤ max 1 ((ir π).counts 3).length; decide),stuck⟩
  · exact .inr ⟨v',_,MapperSteps.ofBlockPrefix lookup rfl steps le (Nat.le_trans le
      (by change 9 ≤ max 1 ((ir π).counts 3).length; decide)),emb⟩

noncomputable def embeddingCostWith (l : Launch) (reserve : Nat) : Nat :=
  siteCostWith l (11+12*Embedding.size) (descriptorCostWith l reserve)

include c in
theorem embeddingWith {tok H v m caller}
    (alloc : RankedMallocAt l p R stop ds) (saved : p.outer.ret = 0x4020d8)
    (at4 : AtEmbedding p tok H v m) (finish : RankedBack l p R stop ds caller reserve) :
    RankedAt (l:=l) R stop ds ([tok].map (fun e => e.alloc.bytes)) H
      (block 4 (b4 π) v m (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) (embeddingCostWith l reserve) :=
  c.siteWith alloc (descriptorRoom l reserve) (fun times => (at4.afterTimers times).siteAndLanding c.ready)
    (fun _ _ _ _ query => c.descriptorsWith alloc saved query finish)

include c in
/-- From the first physical malloc entry, rank and index all ten allocations,
    their intervening instructions, and the return to reader block 22. -/
theorem allCallsWith {v m w entry x t caller} (alloc : RankedMallocAt l p R stop ds)
    (at_ : AtTokens p v m) (saved : p.outer.ret = 0x4020d8) (finish : RankedBack l p R stop ds caller reserve)
    (args : Allocation.Args (.descriptor .tokens) v w) (callee : Allocation.CalleeAt (.descriptor .tokens) v m w)
    (enter : Thread.enterFn image "malloc" w ((Allocation.descriptor .tokens).pushed v m)
      ((Allocation.descriptor .tokens).frames (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) = some t)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = x.machine)
    (held : R entry x) (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (heap : HeapAt l entry p.initial) (paid : MapperPops l ds entry []) (closed : heapCallsClosed l entry) :
    RankedSites l stop entry x ((embeddingCostWith l reserve+9)+rankedMallocCost l) := by
  obtain ⟨site,landing⟩ := AtTokens.inputsAndLanding at_ c.ready
  apply alloc site args callee enter ex state held ag run only heap paid closed
  intro o rs J post
  apply (landing _ post).rankedSites c.frame c.tid post
  · intro q y held
    have f := c.fault held
    have cap := descriptorRoom l reserve
    exact {f with budget := Nat.le_trans f.budget (by unfold embeddingCostWith siteCostWith; omega)}
  · intro v' k ready
    exact c.embeddingWith alloc saved ready finish

end ChainWith
end ProvableZdr.Llama2c.MapWeights
