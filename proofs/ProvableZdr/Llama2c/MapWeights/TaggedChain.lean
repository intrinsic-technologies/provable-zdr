import ProvableZdr.Llama2c.MapWeights.ChainCut
import ProvableZdr.Llama2c.MapWeights.TaggedCursor
import ProvableZdr.Llama2c.MapWeights.TaggedFault
import ProvableZdr.Llama2c.MapWeights.TaggedFree
import ProvableZdr.Llama2c.MapWeights.EmbeddingExpiry

/-! Tagged ranks along the ten-allocation chain. They repeat the rank half of
    `ChainWith` with invariants that keep `RowPhys`. Site coverage still comes
    from `ChainWith.allCallsWith`. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth Interior Img Img.Fn.memory_map_weights

/-- The physical row facts at every cursor of a rank frame. -/
abbrev RowPhysFrom (l : Launch) (R : List Decision → State image → Prop) : Prop :=
  ∀ {p x t}, R p x → Running x l.tid t → RowPhys l x.machine

theorem RowPhysFrom.paid {l R ds ns H} (h : RowPhysFrom l R) : RowPhysFrom l (PaidFacts l R ds ns H) :=
  fun held run => h held.1 run

theorem RowPhysFrom.mapper (l : Launch) : RowPhysFrom l (MapperPhysical.atPrefix l) :=
  fun held run => held.rowPhys run.user

abbrev RankedAtT {l : Launch} (R : List Decision → State image → Prop) (stop : KernelState → Prop)
    (ds : List Decision) (ns : List Nat) (H : HeapState) (t : Thread KernelData) (b : Nat) : Prop :=
  ∀ {q x}, RankCursor l (PaidFacts l R ds ns H) t q x → TaggedRank l stop x.machine b

theorem RankFrame.spanT {l R stop ds ns H t u b n} (frame : RankFrame l R) (phys : RowPhysFrom l R)
    (path : MapperSteps n t u) (finish : RankedAtT (l:=l) R stop ds ns H u b) :
    RankedAtT (l:=l) R stop ds ns H t (b+n) := fun point =>
  point.prependTagged frame.withPayments phys.paid path (fun h => finish h)

/-- `Landing.rank` with tagged invariants. -/
theorem Landing.rankT {l R stop p g H a v m w o rs J s bound label body next b q x}
    (landing : Landing a s o bound label body next)
    (frame : RankFrame l R) (phys : RowPhysFrom l R) (tid : p.tid = l.tid)
    (out : CallOut p g H a v m w o rs J)
    (resources : ∀ {z y}, R z y → FaultExit.StoreInputs l b y)
    (finish : ∀ v' m', next v' m' → ∀ {z y}, RankCursor l R (block label body v' m' s) z y →
      TaggedRank l stop y.machine b)
    (point : RankCursor l R (block (a.callLabel+1) a.resumeBody o.values o.store s) q x) :
    TaggedRank l stop x.machine (b+bound) := by
  rcases landing with ⟨_,u,path,stuck⟩ | ⟨v',m',path,post⟩
  · apply RankCursor.prependTagged frame phys path _ point
    intro z y atStore
    obtain ⟨_,run,k,times,rfl⟩ := atStore.running
    have localBody := Locality.cursor (running_relation atStore.agrees run).boundary stuck.name
    obtain ⟨_,eqn⟩ := stuck.store
    have task : CallsTaskEntry u.cursor.store l.tid := by
      rw [eqn,←tid]
      exact out.task.of_tasks rfl rfl
    have fatal : Fatal u.cursor.store l.tid := by
      rw [eqn,←tid]
      exact out.fatal.backing _
    have cursor := (stuck.storeCursor localBody task fatal).shifted ⟨k,times,rfl⟩
    have h := resources atStore.held
    have physical : FaultExit.StoreState l y :=
      ⟨frame.safe atStore.held,atStore.agrees,atStore.only,h.quiet,h.process,h.sockets,_,run,cursor⟩
    obtain ⟨I,live⟩ := FaultExit.storeTagged physical stop
    exact ⟨I,5,live,Nat.le_trans (Nat.le_add_right _ _) h.budget⟩
  · exact RankCursor.prependTagged frame phys path (finish v' m' post) point

theorem Landing.rankedT {l R stop p ds ns g H a v m w o rs J s bound label body next b}
    (landing : Landing a s o bound label body next)
    (frame : RankFrame l R) (phys : RowPhysFrom l R) (tid : p.tid = l.tid) (out : CallOut p g H a v m w o rs J)
    (resources : ∀ {q y}, R q y → FaultExit.StoreInputs l b y)
    (finish : ∀ v' m', next v' m' → RankedAtT (l:=l) R stop ds ns J (block label body v' m' s) b) :
    RankedAtT (l:=l) R stop ds ns J (block (a.callLabel+1) a.resumeBody o.values o.store s) (b+bound) :=
  fun point => landing.rankT frame.withPayments phys.paid tid out (fun h => resources h.1)
    (fun v' m' next {_ _} h => finish v' m' next h) point

/-- `RankedMallocAt` with a tagged rank at the public malloc entry. -/
def RankedMallocAtT (l : Launch) (p : Plan) (R : List Decision → State image → Prop)
    (stop : KernelState → Prop) (ds : List Decision) : Prop :=
  ∀ {g H a v m after s w q x t b}, SiteInputs p g H a v m after →
    a.Args v w → a.CalleeAt v m w →
    Thread.enterFn image "malloc" w (a.pushed v m) (a.frames s) = some t →
    (Ladder.trace P l.initial q).ending = .exhausted → atPrefix l q = x.machine →
    R q x → Agrees instrs.lifting x → Running x l.tid t → OnlyTask x.machine l.tid →
    HeapAt l q H → MapperPops l ds q (g.map (fun e => e.alloc.bytes)) → heapCallsClosed l q →
    (∀ {o rs J}, CallOut p g H a v m w o rs J →
      RankedAtT (l:=l) R stop ds (g.map (fun e => e.alloc.bytes)++[a.bytes]) J
        (block (a.callLabel+1) a.resumeBody o.values o.store s) b) →
    TaggedRank l stop x.machine (b + rankedMallocCost l)

/-- `RankedBack` with a tagged rank at the reader block. -/
def RankedBackT (l : Launch) (p : Plan) (R : List Decision → State image → Prop)
    (stop : KernelState → Prop) (ds : List Decision) (caller : Frames) (b : Nat) : Prop :=
  ∀ tok emb qd kd vd ad gd dd ud cd, let g := [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd]
    ∀ {o J q y}, FinalAt p g (FinalC p tok emb qd kd vd ad gd dd ud cd) o J →
    (Ladder.trace P l.initial q).ending = .exhausted → atPrefix l q = y.machine →
    R q y → Agrees instrs.lifting y → Running y l.tid (readerBack o.values o.store caller) →
    OnlyTask y.machine l.tid → HeapAt l q J → MapperPops l ds q (g.map (fun e => e.alloc.bytes)) →
    heapCallsClosed l q → TaggedRank l stop y.machine b

/-- `ChainWith` with the physical row facts at its cursors. -/
structure ChainWithT (l : Launch) (p : Plan) (R : List Decision → State image → Prop)
    (reserve : Nat) : Prop extends ChainWith l p R reserve where
  phys : RowPhysFrom l R

namespace ChainWithT
variable {l p R reserve ds stop} (c : ChainWithT l p R reserve)

include c in
theorem siteWithT {g H a v m after bound label body next s b}
    (alloc : RankedMallocAtT l p R stop ds) (room : reserve ≤ b)
    (at_ : ∀ {k}, TimersExpired m k → SiteInputs p g H a v k after ∧
      SiteLanding p g H a v k bound label body next)
    (finish : ∀ e J v' m', next e J v' m' →
      RankedAtT (l:=l) R stop ds ((g++[e]).map (fun e => e.alloc.bytes)) J (block label body v' m' s) b) :
    RankedAtT (l:=l) R stop ds (g.map (fun e => e.alloc.bytes)) H (block a.callLabel a.callBody v m s)
      (ChainWith.siteCostWith l bound b) := by
  obtain ⟨site,_⟩ := at_ (.refl m)
  obtain ⟨w,step,args,callee⟩ := Allocation.mallocEntryAt site.room s
  have found : image.func "malloc" = some (Fn.malloc.ir place_malloc) := Musl.Stdio.FileHeap.publicLookup false
  obtain ⟨t,enter⟩ : ∃ t, Thread.enterFn image "malloc" w (a.pushed v m) (a.frames s) = some t := by
    rw [Thread.enterFn_of_func found]; exact ⟨_,rfl⟩
  rw [enter] at step
  apply c.frame.spanT c.phys (MapperSteps.blockAt lookup step a.callLength)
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
  apply (land s post).rankedT c.frame c.phys c.tid post
  · intro q y held
    have f := c.fault held
    exact {f with budget := Nat.le_trans f.budget room}
  · intro v' m' ready q y point
    apply finish ⟨a,word o.values 0,rs⟩ J v' m' ready (q:=q) (x:=y)
    simpa only [List.map_append,List.map_cons,List.map_nil] using point

include c in
private theorem epilogueWithT {g C ud cd J v m caller b}
    (saved : p.outer.ret = 0x4020d8) (last : AtEpilogue p g C ud cd J v m)
    (finish : ∀ {o q y}, FinalAt p (g++[cd]) (fun k =>
        ((C k ∧ Holds (word p.outer.args 7+80) 64 ud.ptr k) ∧ Descriptors k p.map cd.ptr .classifier 1) ∧
        Holds (word p.outer.args 7+96) 64 cd.ptr k) o J →
      (Ladder.trace P l.initial q).ending = .exhausted → atPrefix l q = y.machine →
      R q y → Agrees instrs.lifting y → Running y l.tid (readerBack o.values o.store caller) →
      OnlyTask y.machine l.tid → HeapAt l q J → MapperPops l ds q ((g++[cd]).map (fun e => e.alloc.bytes)) →
      heapCallsClosed l q → TaggedRank l stop y.machine b) :
    RankedAtT (l:=l) R stop ds ((g++[cd]).map (fun e => e.alloc.bytes)) J
      (block 32 (b32 π) v m (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) (b+10) := by
  obtain ⟨o,done_,post⟩ := last
  let s := Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller
  have tag := post.abi.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64,pc⟩ : Value)) saved)
  have go : (block 32 (b32 π) v m s).blockStep image = .next (readerBack o.values o.store caller) :=
    ((Thread.blockStep_eq_done done_).2 s).trans
      (Llama2c.ReadCheckpoint.retTo (i:=22) (body:=Fn.read_checkpoint.b22 place_read_checkpoint) rfl tag)
  apply c.frame.spanT c.phys (MapperSteps.blockAt lookup go (by decide))
  intro q x point
  obtain ⟨_,run,k,times,rfl⟩ := point.running
  have actual : FinalAt p (g++[cd]) _ {o with store := k} J := post.afterTimers times
  have mem : (atPrefix l q).external = k :=
    (congrArg (fun z : KernelState => z.external) point.state).trans (running_relation point.agrees run).store.symm
  have ledger := point.held.2
  exact finish actual point.exhausted point.state point.held.1 point.agrees run point.only
    ⟨mem ▸ c.env ▸ actual.live.heap.inv,ledger.base,ledger.history⟩ ledger.paid ledger.closed

theorem descriptorRoom (l : Launch) (reserve : Nat) :
    reserve ≤ ChainWith.descriptorCostWith l reserve := by
  simp only [ChainWith.descriptorCostWith,List.foldr,ChainWith.siteCostWith]
  omega

include c in
theorem descriptorsWithT {tok emb H v m caller}
    (alloc : RankedMallocAtT l p R stop ds) (saved : p.outer.ret = 0x4020d8)
    (at8 : AtQuery p tok emb H v m) (finish : RankedBackT l p R stop ds caller reserve) :
    RankedAtT (l:=l) R stop ds ([tok,emb].map (fun e => e.alloc.bytes)) H
      (block 8 (b8 π) v m (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) (ChainWith.descriptorCostWith l reserve) := by
  dsimp only [ChainWith.descriptorCostWith,List.foldr]
  apply c.siteWithT alloc (by simp only [ChainWith.siteCostWith]; omega) (fun hist => (at8.afterTimers hist).siteAndLanding c.ready)
  intro qd _ _ _ at12
  apply c.siteWithT alloc (by simp only [ChainWith.siteCostWith]; omega) (fun hist => (at12.afterTimers hist).siteAndLanding c.ready)
  intro kd _ _ _ at15
  apply c.siteWithT alloc (by simp only [ChainWith.siteCostWith]; omega) (fun hist => (at15.afterTimers hist).siteAndLanding c.ready)
  intro vd _ _ _ at18
  apply c.siteWithT alloc (by simp only [ChainWith.siteCostWith]; omega) (fun hist => (at18.afterTimers hist).siteAndLanding c.ready)
  intro ad _ _ _ at21
  apply c.siteWithT alloc (by simp only [ChainWith.siteCostWith]; omega) (fun hist => (at21.afterTimers hist).siteAndLanding c.ready)
  intro gd _ _ _ at24
  apply c.siteWithT alloc (by simp only [ChainWith.siteCostWith]; omega) (fun hist => (at24.afterTimers hist).siteAndLanding c.ready)
  intro dd _ _ _ at27
  apply c.siteWithT alloc (by simp only [ChainWith.siteCostWith]; omega) (fun hist => (at27.afterTimers hist).siteAndLanding c.ready)
  intro ud _ _ _ at30
  obtain ⟨w,branch,site⟩ := at30.classifier c.ready (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)
  apply c.frame.spanT c.phys branch
  apply c.siteWithT alloc (by omega) (fun hist => (site.afterTimers hist).siteAndLanding c.ready
    (fun _ h => h.1.1.1.1.1.1.1.1.1.1.1.1.1.saves))
  intro cd _ _ _ epilogue
  exact c.epilogueWithT saved epilogue (finish tok emb qd kd vd ad gd dd ud cd)

include c in
theorem embeddingWithT {tok H v m caller}
    (alloc : RankedMallocAtT l p R stop ds) (saved : p.outer.ret = 0x4020d8)
    (at4 : AtEmbedding p tok H v m) (finish : RankedBackT l p R stop ds caller reserve) :
    RankedAtT (l:=l) R stop ds ([tok].map (fun e => e.alloc.bytes)) H
      (block 4 (b4 π) v m (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) (ChainWith.embeddingCostWith l reserve) :=
  c.siteWithT alloc (descriptorRoom l reserve) (fun times => (at4.afterTimers times).siteAndLanding c.ready)
    (fun _ _ _ _ query => c.descriptorsWithT alloc saved query finish)

include c in
/-- The tagged rank of all ten allocations from the actual first malloc entry. -/
theorem allCallsWithT {v m w entry x t caller} (alloc : RankedMallocAtT l p R stop ds)
    (at_ : AtTokens p v m) (saved : p.outer.ret = 0x4020d8) (finish : RankedBackT l p R stop ds caller reserve)
    (args : Allocation.Args (.descriptor .tokens) v w) (callee : Allocation.CalleeAt (.descriptor .tokens) v m w)
    (enter : Thread.enterFn image "malloc" w ((Allocation.descriptor .tokens).pushed v m)
      ((Allocation.descriptor .tokens).frames (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) = some t)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = x.machine)
    (held : R entry x) (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (heap : HeapAt l entry p.initial) (paid : MapperPops l ds entry []) (closed : heapCallsClosed l entry) :
    TaggedRank l stop x.machine ((ChainWith.embeddingCostWith l reserve+9)+rankedMallocCost l) := by
  obtain ⟨site,landing⟩ := ChainWith.AtTokens.inputsAndLanding at_ c.ready
  apply alloc site args callee enter ex state held ag run only heap paid closed
  intro o rs J post
  apply (landing _ post).rankedT c.frame c.phys c.tid post
  · intro q y held
    have f := c.fault held
    have cap := descriptorRoom l reserve
    exact {f with budget := Nat.le_trans f.budget (by unfold ChainWith.embeddingCostWith ChainWith.siteCostWith; omega)}
  · intro v' k ready
    exact c.embeddingWithT alloc saved ready finish

end ChainWithT

/-- Timer expiries keep the token-site facts: they change no memory byte. -/
theorem AtTokens.afterTimers {p v m k} (h : AtTokens p v m) (times : TimersExpired m k) : AtTokens p v k := by
  induction times with
  | refl => exact h
  | @expire k₀ k₁ file opened state deadline time found target armed _ ih =>
    apply ih
    have kept {F} : BytesKept k₀ (expiredKernel k₀ file state deadline time) F := fun _ _ _ _ => rfl
    have c {g F C} (h : Content p g F C k₀) : Content p g F C (expiredKernel k₀ file state deadline time) :=
      ⟨h.2.1 _ _ h.1 kept,h.2⟩
    exact ⟨h.live.afterTimers ((TimersExpired.refl _).appendExpiry time found target armed),
      c h.saves,c h.rms,c h.dimAt,c h.headAt,c h.configAt,c h.sharedAt,c h.headsAt,
      h.sp,h.obj,h.cursor,h.dimLayers,h.dim,h.layers,h.config,h.df,h.controls⟩

private theorem embeddingRoom (l : Launch) (reserve : Nat) :
    reserve ≤ ChainWith.embeddingCostWith l reserve := by
  have := ChainWithT.descriptorRoom l reserve
  unfold ChainWith.embeddingCostWith ChainWith.siteCostWith
  omega

/-- The tagged rank from the token call block, before any allocation. -/
theorem ChainWithT.fromTokensT {l p R reserve ds stop v m caller} (c : ChainWithT l p R reserve)
    (alloc : RankedMallocAtT l p R stop ds) (saved : p.outer.ret = 0x4020d8)
    (at_ : AtTokens p v m) (finish : RankedBackT l p R stop ds caller reserve) :
    RankedAtT (l:=l) R stop ds [] p.initial (block 2 (b2 π) v m (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller))
      (ChainWith.siteCostWith l 9 (ChainWith.embeddingCostWith l reserve)) :=
  c.siteWithT (g:=[]) (a:=.descriptor .tokens) alloc (embeddingRoom l reserve)
    (fun times => ChainWith.AtTokens.inputsAndLanding (at_.afterTimers times) c.ready)
    (fun _ _ _ _ emb => c.embeddingWithT alloc saved emb finish)

/-- The untagged ranks and sites from the token call block. -/
theorem ChainWith.fromTokens {l p R reserve ds stop v m caller} (c : ChainWith l p R reserve)
    (alloc : RankedMallocAt l p R stop ds) (saved : p.outer.ret = 0x4020d8)
    (at_ : AtTokens p v m) (finish : RankedBack l p R stop ds caller reserve) :
    RankedAt (l:=l) R stop ds [] p.initial (block 2 (b2 π) v m (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller))
      (ChainWith.siteCostWith l 9 (ChainWith.embeddingCostWith l reserve)) :=
  c.siteWith (g:=[]) (a:=.descriptor .tokens) alloc (embeddingRoom l reserve)
    (fun times => ChainWith.AtTokens.inputsAndLanding (at_.afterTimers times) c.ready)
    (fun _ _ _ _ emb => c.embeddingWith alloc saved emb finish)

/-- `TerminalBackAt.ranked` with a tagged invariant. Every reader point is at the cut. -/
theorem TerminalBackAt.rankedT {l p ds caller b} (done_ : TerminalBackAt l p ds caller) :
    RankedBackT l p (MapperPhysical.atPrefix l) (RowStop l .weights (atPrefix l ds)) ds caller b := by
  intro tok emb qd kd vd ad gd dd ud cd
  dsimp only
  intro o J q x post ex state held agree running only heap paid closed
  let g := [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd]
  let C := FinalC p tok emb qd kd vd ad gd dd ud cd
  let stop := RowStop l .weights (atPrefix l ds)
  have finish {z y o'} (at_ : ReaderPoint l p ds caller g C J z y o') :
      stop y.machine ∧ CutState l .weightsBack z J :=
    done_ tok emb qd kd vd ad gd dd ud cd at_.post at_.ex at_.source at_.held at_.ag at_.run
      at_.held.only at_.heap at_.paid at_.closed
  let inv : TaggedInvariant l stop := {
    live := fun s _ => ∃ z y o', y.machine = s ∧ ReaderPoint l p ds caller g C J z y o'
    facts := by rintro _ _ ⟨_,_,_,rfl,pt⟩ before; exact (before (finish pt).1).elim
    turn := by rintro _ _ ⟨_,_,_,rfl,pt⟩; exact .inl (finish pt).1
    count := by rintro _ _ _ _ _ ⟨_,_,_,rfl,pt⟩ plain go; exact pt.count plain go
    expiry := by
      rintro _ _ _ _ _ ⟨z,y,_,rfl,pt⟩ go
      obtain ⟨y',out,eqn,next⟩ := pt.trigger (finish pt).1.1.1.1.rip go
      exact ⟨_,y',out,eqn,next⟩
    closed := by
      rintro _ _ _ _ ⟨_,_,_,rfl,pt⟩ _ before _
      exact (before (finish pt).1).elim }
  have root : ReaderPoint l p ds caller g C J q x o := ⟨post,ex,state,held,agree,running,heap,paid,closed⟩
  exact ⟨inv,0,⟨q,x,o,rfl,root⟩,Nat.zero_le _⟩

/-- At the RET successor of a mapper malloc, the tagged rank and the physical row. -/
def RankedRetT (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (c : HeapCall) (stop : KernelState → Prop) (b : Nat) : Prop :=
  ∀ {q x rs t o}, AllocatorInterior l instrs entry start stack q x → NativeReplies l entry q rs →
    Agrees instrs.lifting x → Running x l.tid t → ReturnThread image stack o t →
    (mallocTightSpec 720 replyRule).post c o rs → ∃ v, Thread.ret image stack o = .next v ∧ ∀ i y,
      (linuxUserVM image instrs.knows).step x (.run i) = .next y [] → Agrees instrs.lifting y →
      Running y l.tid v → OnlyTask y.machine l.tid →
      (TaggedRank l stop y.machine b ∧ RowPhys l y.machine) ∧
        armedCount y.machine.external ≤ armedCount l.initial.external

/-- The tagged rank of a mapper malloc, from its public entry. -/
theorem Allocation.taggedMalloc {l entry start s a c w t stop b}
    (pre : (mallocSpec replyRule).pre c w start.machine.external)
    (enter : Thread.enterFn image "malloc" w start.machine.external (Allocation.frames a s) = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = start.machine)
    (phys : ∀ {now x}, AllocatorInterior l instrs entry start (a.frames s) now x → RowPhys l x.machine)
    (next : RankedRetT l entry start (a.frames s) c stop b) :
    TaggedRank l stop start.machine (b + rankedMallocCost l) := by
  let st := a.frames s
  let timers := armedCount l.initial.external
  obtain ⟨walk,ranked,rank₀⟩ := mallocRankAtEntry replyRule l entry start st c w t pre enter ag run only floor sockets zombies
  have forms := malloc_observedInteriorFacts replyRule l entry start st c w t pre enter ag run only floor sockets zombies
  have frame : TaggedFreeFrame l (mallocTightSpec 720 replyRule) c entry start st stop (b + timers)
      (fun _ _ => True) := {
    phys := fun inside _ => phys inside
    keep := fun _ _ _ _ => trivial
    returned := fun inside _ log ag run ret post => by
      obtain ⟨v,pop,back⟩ := next inside log ag run ret post
      refine ⟨v,pop,?_⟩
      intro i y go agree running alone
      obtain ⟨⟨⟨J,j,live,bound⟩,row⟩,cap⟩ := back i y go agree running alone
      exact ⟨⟨J,j,live,by omega⟩,row⟩ }
  obtain ⟨J,live⟩ := frame.live walk forms.observed ranked (fun _ _ impossible => impossible.elim)
    (.entryState ex state) trivial .start rank₀
  exact ⟨J,_,live,by simp only [rankedMallocCost]; omega⟩

/-- `rankedMallocAtCut` with tagged ranks. -/
theorem rankedMallocAtCutT {l ds H₀ p} (r : Ready p) (tid : p.tid = l.tid) (env : p.env = heapEnv l)
    (cut : CutState l .weights ds H₀) (outer : p.outer.rsp = reg (atPrefix l ds) .rsp)
    (memory : p.outer.mem = (atPrefix l ds).external) :
    RankedMallocAtT l p (MapperPhysical.atPrefix l) (RowStop l .weights (atPrefix l ds)) ds := by
  intro g H a v m after s w q x t b site args callee enter ex state src ag run only heap paid closed next
  let c : HeapCall := ⟨a.child v w m,p.env,H,p.tp,callKeep p⟩
  have admission := mallocAdmission r site.live a v site.room site.request site.pieces site.sp site.fs site.df
    site.order args callee
  have pre : (mallocSpec replyRule).pre c w (a.pushed v m) := admission.1
  obtain ⟨floor,top⟩ := mallocStackAtCut cut outer site.sp args
  obtain ⟨pc,size,sp,mem,wordAt⟩ := a.entryRegisters args site.room site.request enter ag run ex state pre.1.ret.1 top
  have store : a.pushed v m = x.machine.external := state ▸ mem
  have room : (reg (atPrefix l q) .rsp).toNat + 8 < 2^64 := by
    rw [←sp]; exact Nat.lt_of_le_of_lt pre.1.ret.1.1 (by decide)
  have low : 0x401100 ≤ (reg x.machine .rsp).toNat := by rw [←state,←sp]; exact floor
  have saved := Allocation.savedPC site.room args
  have charge : (word c.call.args 7).toNat = a.bytes :=
    (congrArg BitVec.toNat args.bytes).trans (Allocation.requestNat site.request)
  have reach : MallocReach.certificate.InteriorPC l q x (a.frames s) :=
    MallocReach.interiorPC replyRule l q x _ c w t (store ▸ pre) (store ▸ enter) ag run only low src.fault.sockets src.zombies
  obtain ⟨walk,_,_⟩ := mallocRankAtEntry replyRule l q x (a.frames s) c w t
    (store ▸ pre) (store ▸ enter) ag run only low src.fault.sockets src.zombies
  apply Allocation.taggedMalloc (a:=a) (s:=s) (c:=c) (store ▸ pre) (store ▸ enter) ag run only low
    src.fault.sockets src.zombies ex state
  · intro now z inside
    have facts := Calls.AllocatorReplies.interiorFacts WriteForms.mallocWrites walk (fun path => (reach path).1) src.memory inside
    obtain ⟨zombies,sockets⟩ := Llama2c.Main.Cleanup.freeExternal walk inside
    exact ⟨facts.safe,facts.pipe,fun _ => Llama2c.Main.Cleanup.freeNoPipe walk inside,sockets,zombies,
      interiorActive walk inside⟩
  · intro now z acc u o path log agree running ret result
    obtain ⟨trace,J,post,kept,outcome⟩ := result
    change HeapPost c o J 720 (some (word c.call.args 7).toNat) at post
    rw [charge] at post outcome
    have pop := a.returnBlock (s:=s) post saved
    refine ⟨_,pop,?_⟩
    intro i y go ag' back alone
    have accepted := (step_next go).1
    rw [←path.physical.2] at accepted
    obtain ⟨ex',eqn⟩ := rowPrefixNext path.physical.1 accepted
    change atPrefix l (now++[.run i]) = y.machine at eqn
    have physical := running_relation ag' back
    obtain ⟨paid',closed',receipt,rax⟩ := a.payReturn (c:=c) (store ▸ pre) (store ▸ enter) ag run only
      low src.fault.sockets src.zombies path room state size paid closed pc wordAt post saved sp mem
      (eqn ▸ physical) ex' (eqn ▸ back.current) (eqn ▸ back.user)
    have chosen : HeapAt l (now++[.run i]) J := heapAtAnnotatedPop heap receipt
      (eqn ▸ physical.store) rax (env ▸ post.inv) post.dataBase post.charge
    have restored := MapperPhysical.heapReturn src walk reach path agree running ret pop ag' back alone post store physical.store
    have out : CallOut p g H a v m w o acc J := by
      apply admission.2 o acc J trace post kept
      · rcases outcome with ⟨null,old⟩ | ⟨nz,fresh,_⟩
        · simpa only [ite_eq_left null] using old
        · simpa only [ite_eq_right nz] using fresh
      · intro nz
        rcases outcome with ⟨null,_⟩ | ⟨_,_,rd,wr⟩
        · exact (nz null).elim
        · exact ⟨rd,wr⟩
      · exact a.taskAtReturn ag' (tid ▸ back) (tid ▸ alone)
    exact ⟨⟨next out ⟨ex',eqn,⟨restored,PaidSpan.ofHeap chosen paid' closed'⟩,ag',⟨_,back,.start _⟩,alone⟩,
      restored.rowPhys back.user⟩,restored.fault.armed⟩

/-- The tagged rank of the ten allocations from the actual first malloc entry. -/
theorem ChainWithT.allCallsFromCutT {l ds H₀ p v m w entry x t caller}
    (r : Ready p) (tid : p.tid = l.tid) (env : p.env = heapEnv l)
    (cut : CutState l .weights ds H₀) (outer : p.outer.rsp = reg (atPrefix l ds) .rsp)
    (memory : p.outer.mem = (atPrefix l ds).external) (at_ : AtTokens p v m) (saved : p.outer.ret = 0x4020d8)
    (finish : TerminalBackAt l p ds caller)
    (args : Allocation.Args (.descriptor .tokens) v w) (callee : Allocation.CalleeAt (.descriptor .tokens) v m w)
    (enter : Thread.enterFn image "malloc" w ((Allocation.descriptor .tokens).pushed v m)
      ((Allocation.descriptor .tokens).frames (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) = some t)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = x.machine)
    (held : MapperPhysical l x.machine) (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (only : OnlyTask x.machine l.tid) (heap : HeapAt l entry p.initial)
    (paid : MapperPops l ds entry []) (closed : heapCallsClosed l entry) :
    TaggedRank l (RowStop l .weights (atPrefix l ds)) x.machine
      ((ChainWith.embeddingCostWith l (mapperReserve l)+9)+rankedMallocCost l) := by
  let frame : ChainWithT l p (MapperPhysical.atPrefix l) (mapperReserve l) :=
    ⟨⟨MapperPhysical.rankFrame l,r,tid,env,fun src =>
      ⟨src.fault.quiet,src.fault.process,src.fault.sockets,Nat.add_le_add_left src.fault.armed 5⟩⟩,
     RowPhysFrom.mapper l⟩
  exact frame.allCallsWithT (rankedMallocAtCutT r tid env cut outer memory) at_ saved finish.rankedT
    args callee enter ex state held ag run only heap paid closed

end ProvableZdr.Llama2c.MapWeights
