import ProvableZdr.Llama2c.Main.Cleanup.SamplerReturn
import ProvableZdr.Llama2c.Main.Cleanup.FreeInterior
import ProvableZdr.Llama2c.Main.Cleanup.FreeRank
import ProvableZdr.Llama2c.Main.Cleanup.FreePhysics
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Free
import ProvableZdr.Llama2c.CallLegs.Contract
import ProvableZdr.Llama2c.Pipe.Device
import ProvableZdr.Mallocng.Free.Public

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng

set_option maxRecDepth 14000
set_option maxHeartbeats 900000

noncomputable def samplerEntryVM (l : Launch) (ds : List Decision) : State Img.image :=
  let s := atPrefix l ds
  launchThread Img.image s l.tid (some (Cleanup.after .sampler ⟨argsOf (ThreadContext.capture s),s.external⟩))

/-- The free implementation's prefix invariant, specialized to the single
    guarded return into main. The row adds its own receipt log and derives
    the back cut from the native post at RET. -/
structure SamplerInterior (l : Launch) (ds : List Decision) (bound : Nat)
    (I : List Decision → State Img.image → Prop) where
  walk : RowWalk l .freeSampler (atPrefix l ds) Img.instrs I
  entry : I [] (samplerEntryVM l ds)
  budget : walk.budget≤bound

theorem freeEntryRoom {l ds H} (cut : CutState l .freeSampler ds H) :
    (reg (atPrefix l ds) .rsp).toNat+8<2^64 := by
  let sp := reg (atPrefix l ds) .rsp
  obtain ⟨⟨resources,_,_⟩,_,_⟩ := cut.extra
  have limit := resources.destructorReturnBound
  change ((sp+8)-8).toNat+8≤AddressSpace.userAddressLimit at limit
  rw [BitVec.add_sub_cancel] at limit
  exact Nat.lt_of_le_of_lt limit (by decide)

/-- The physical stack bound rules out a matching pop at every preceding
    decision, including a reschedule or expiry at the native RET itself. -/
private theorem beforePop {l ds H now x}
    (depth : AllocatorStackBound l Img.instrs ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []))
    (cut : CutState l .freeSampler ds H)
    (inside : AllocatorInterior l Img.instrs ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []) now x) :
    ¬BuildTokenizerSampler.poppedAt l ds now := by
  have bound := depth inside
  let sp := reg (atPrefix l ds) .rsp
  have room : sp.toNat+8<2^64 := freeEntryRoom cut
  intro pop
  have eqn := congrArg BitVec.toNat pop.1
  change (reg (atPrefix l now) .rsp).toNat=(sp+8).toNat at eqn
  rw [BitVec.toNat_add] at eqn
  change (reg (atPrefix l now) .rsp).toNat=(sp.toNat+8) % (2^64) at eqn
  rw [Nat.mod_eq_of_lt room] at eqn
  change (reg (atPrefix l now) .rsp).toNat≤sp.toNat at bound
  omega

private noncomputable def samplerInvocation (l : Launch) (ds : List Decision) : HeapInvocation :=
  freeInvocation ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []) Cut.samplerFreed.pc

private abbrev SamplerTrace (l : Launch) (ds now : List Decision) (x : State Img.image) :=
  SamplerLog l ds now ∧ FreeArrival l (samplerInvocation l ds) now x

theorem samplerInteriorFacts {l ds H}
    (cut : CutState l .freeSampler ds H) {t}
    (entry : let c := freeCallAt l H (atPrefix l ds)
             Thread.enterFn Img.image "free" c.call.args c.call.mem (LegPlans.Site.freeSampler.frames [])=some t)
    (pre : let c := freeCallAt l H (atPrefix l ds)
           (freeSpec (HeapReply (some l.tid))).pre c c.call.args c.call.mem)
    (agree : Agrees Img.instrs.lifting (samplerEntryVM l ds))
    (active : Running (samplerEntryVM l ds) l.tid t) (alone : OnlyTask (atPrefix l ds) l.tid) :
    AllocatorStackBound l Img.instrs ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []) ∧
    ScratchDepth.Interior.AllocatorMprotectAnon l ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []) ∧
    ScratchDepth.Interior.FreeInteriorPC l ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []) ∧
    ScratchDepth.Interior.WrapperIdentity 0x406127 l ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []) ∧
    ScratchDepth.Interior.RankedReturn l ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames [])
      (freeSpec (HeapReply (some l.tid))) (freeCallAt l H (atPrefix l ds)) ∧
    ScratchDepth.Interior.Walked l ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []) ∧
    FreeUserForms l ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []) := by
  let s := atPrefix l ds
  have floor : 0x401100≤(reg s .rsp).toNat := by
    obtain ⟨⟨res,_,_⟩,_,_⟩ := cut.extra
    let base := reg s .rsp+8
    have win := res.window.at_ (k:=976) (by decide)
    change ((base+968)-976).toNat=(base+968).toNat-976 at win
    have start := res.stackBase
    change 0x419000≤(base+968).toNat-32712 at start
    rw [show (base+968)-976=reg s .rsp from (by dsimp only [base]; bv_omega)] at win
    omega
  have zombies : NoExternalZombie s.external := by
    obtain ⟨_,_,one,_,_⟩ := cut.kernel.staged
    exact one.zombies
  have bounds := ScratchDepth.Interior.free_observedInteriorFacts (HeapReply (some l.tid)) l ds _ _ _ _ _ pre entry agree active alone floor cut.kernel.socketAbsent zombies
  have native := ScratchDepth.Interior.free_rankedReturn (HeapReply (some l.tid)) l ds _ _ _ _ _ pre entry agree active alone floor cut.kernel.socketAbsent zombies
  have pc : ScratchDepth.Interior.FreeInteriorPC l ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []) :=
    ScratchDepth.Interior.free_interiorPC (HeapReply (some l.tid)) l ds _ _ _ _ _ pre entry agree active alone floor cut.kernel.socketAbsent zombies
  have wrapper : ScratchDepth.Interior.WrapperIdentity 0x406127 l ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []) :=
    ScratchDepth.Interior.free_wrapperIdentity (HeapReply (some l.tid)) l ds _ _ _ _ _ pre entry agree active alone floor cut.kernel.socketAbsent zombies
  exact ⟨bounds.stackBound,bounds.protectAnon,pc,wrapper,native,
    freeWalked _ l ds _ _ _ _ _ pre entry agree active alone floor cut.kernel.socketAbsent zombies,bounds.observed⟩

theorem samplerPops {l ds H o rs}
    (word_ : Word (atPrefix l ds) (reg (atPrefix l ds) .rsp) 8 Cut.samplerFreed.pc.toNat)
    (post : (freeSpec (HeapReply (some l.tid))).post (freeCallAt l H (atPrefix l ds)) o rs) :
    Thread.ret Img.image (LegPlans.Site.freeSampler.frames []) o=.next (LegPlans.Site.freeSampler.back o []) := by
  have callWord : (freeCallAt l H (atPrefix l ds)).call.ret=LegPlans.Site.freeSampler.pc := by
    change memLoad (atPrefix l ds).external (freeCallAt l H (atPrefix l ds)).call.rsp 64=Cut.samplerFreed.pc
    rw [freeCallAt_rsp]
    exact Epilogue.loadSaved (v:=Cut.samplerFreed.pc) word_
  obtain ⟨_,_,hp,_,_⟩ := post
  exact LegPlans.Site.ret (hp.returns.1.trans (congrArg (fun a : BitVec 64 => some (⟨64,a⟩ : Value)) callWord))

private theorem samplerFinished {l ds H p i y o rs bound}
    (cut : CutState l .freeSampler ds H) (at_ : At l .freeSampler (atPrefix l ds))
    (post : (freeSpec (HeapReply (some l.tid))).post (freeCallAt l H (atPrefix l ds)) o rs)
    (ex : (Ladder.trace P l.initial ((ds++p)++[.run i])).ending=.exhausted)
    (state : atPrefix l ((ds++p)++[.run i])=y.machine)
    (ag : Agrees Img.instrs.lifting y) (run : Running y l.tid (LegPlans.Site.freeSampler.back o []))
    (safe : Safe l.initial y.machine l.tid l.ports) (pipe : PipeFrame l y.machine)
    (pay : let finish := (ds++p)++[.run i]
           AtPC l (atPrefix l finish) Cut.samplerFreed.pc → BuildTokenizerSampler.poppedAt l ds finish →
           ReturnedCall l ds finish none ∧ WalkReceipts l finish ds finish) :
    IndexedToCut l .samplerFreed (RowStop l .freeSampler (atPrefix l ds)) ((ds++p)++[.run i]) y.machine bound := by
  obtain ⟨_,returned⟩ := samplerReturn cut at_ state ex ag run safe pipe pay post
  exact returned.finishAt cut ex state pipe

private theorem samplerPosition {l ds H now x}
    (cut : CutState l .freeSampler ds H) (at_ : At l .freeSampler (atPrefix l ds))
    (native : ScratchDepth.Interior.NativeReturn l ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames [])
      (freeSpec (HeapReply (some l.tid))) (freeCallAt l H (atPrefix l ds)))
    (trace : SamplerTrace l ds now x) (safe : Safe l.initial x.machine l.tid l.ports) (pipe : PipeFrame l x.machine)
    (ex : (Ladder.trace P l.initial now).ending=.exhausted) (state : atPrefix l now=x.machine) :
    AllocatorInterior l Img.instrs ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []) now x ∨
      (RowStop l .freeSampler (atPrefix l ds) x.machine ∧ SiteBoundary l .samplerFreed now) := by
  obtain ⟨log,arrived⟩ := trace
  cases arrived with
  | active inside => exact .inl inside
  | @returned prior z y i u o live ag run ret go =>
    obtain ⟨acc,replies⟩ := interiorReplies live.inside
    have post := native.post live.inside replies run ret
    have step := ret.step.trans (samplerPops at_.2.1 post)
    obtain ⟨_,executed,back,ag'⟩ := Img.instrs.run_step step ag run i
    rw [go] at executed
    cases executed
    let ticket : InvocationReturn := ⟨samplerInvocation l ds,prior,z,.run i,x⟩
    have first : ticket.First l := ⟨live,⟨i,u,o,rfl,run,ret⟩,go⟩
    have ledger := log.pending (r:=ticket) rfl (samplerEntryAt at_) first ex
    obtain ⟨_,returned⟩ := samplerReturn cut at_ state ex ag' back safe pipe (fun pc pop => by
      obtain ⟨receipt,rest⟩ := ledger.seal ⟨pc,pop⟩
      exact ⟨receipt,rest.receipts⟩) post
    exact .inr ⟨returned.back cut ex state pipe,returned.boundary cut ex (state ▸ pipe)⟩

private noncomputable def SamplerInterior.tracked {l ds I b H} (D : SamplerInterior l ds b I)
    (depth : AllocatorStackBound l Img.instrs ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []))
    (exclude : FreePCExclusion l ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []))
    (wrapper : ScratchDepth.Interior.WrapperIdentity 0x406127 l ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames []))
    (cut : CutState l .freeSampler ds H) (at_ : At l .freeSampler (atPrefix l ds))
    (native : ScratchDepth.Interior.NativeReturn l ds (samplerEntryVM l ds) (LegPlans.Site.freeSampler.frames [])
      (freeSpec (HeapReply (some l.tid))) (freeCallAt l H (atPrefix l ds))) :=
  D.walk.track ds (fun p x => SamplerTrace l ds (ds++p) x) (by
    intro p x y d inv trace before ex state _ _ ag _ go _
    have pos := samplerPosition cut at_ native trace (D.walk.safe inv) (D.walk.pipe inv) ex state
    have inside := pos.resolve_right (fun stop => before stop.1)
    have live : (samplerInvocation l ds).Live l (ds++p) x := ⟨inside,trace.1.first_,depth,freeEntryRoom cut⟩
    have log := trace.1.step d (samplerEntryAt at_) (beforePop depth cut inside) (FreeEntryAt.ofWrapper (samplerEntryAt at_) exclude wrapper inside)
    simpa only [←List.append_assoc] using And.intro log (FreeArrival.advance live ag go))

/-- The native admission and the site's suffix coverage start at the same
    supplied prefix. This is also the entry used by the free receipt log. -/
theorem samplerIndexedAt {l ds H b I n} (D : SamplerInterior l ds b I)
    (cut : CutState l .freeSampler ds H) (here : Here carry l .freeSampler (atPrefix l ds))
    (ex : (Ladder.trace P l.initial ds).ending=.exhausted)
    (limit : CallsBudgetAt Img.image "free" (freeSpec (HeapReply (some l.tid))) 0 n) :
    Nonempty (Admission carry l .freeSampler Img.instrs "free" (freeSpec (HeapReply (some l.tid))) 0 (b+1+n) (atPrefix l ds)) ∧
    SitesFrom l .samplerFreed ds := by
  let s := atPrefix l ds
  let hc := freeCallAt l H s
  let x := samplerEntryVM l ds
  let stack := LegPlans.Site.freeSampler.frames []
  let device := Llama2c.Pipe.device l
  let t := Cleanup.after .sampler hc.call
  obtain ⟨agree,active,alone⟩ := Cleanup.nativeEntry .sampler here
  have pre := samplerFreeAdmission here.1 cut
  have entry : Thread.enterFn Img.image "free" hc.call.args s.external stack=some t :=
    (Cleanup.linkedCallee .sampler hc.call).1
  obtain ⟨depth,_,pcs,wrapper,ranked,_⟩ := samplerInteriorFacts cut entry pre agree active alone
  have exclude : FreePCExclusion l ds x stack := FreePCExclusion.ofInterior pcs
  have native := ranked.native
  let w := D.tracked depth exclude wrapper cut here.1 native
  have beforeRet {p z} (h : I p z ∧ Agrees Img.instrs.lifting z ∧
      (Ladder.trace P l.initial (ds++p)).ending=.exhausted ∧ atPrefix l (ds++p)=z.machine ∧ SamplerTrace l ds (ds++p) z)
      (before : ¬RowStop l .freeSampler s z.machine) :
      AllocatorInterior l Img.instrs ds x stack (ds++p) z :=
    (samplerPosition cut here.1 native h.2.2.2.2 (w.safe h) (w.pipe h) h.2.2.1 h.2.2.2.1).resolve_right
      (fun done_ => before done_.1)
  have handoff := w.handoff ds device
    (fun h _ before => exclude.sites (beforeRet h before))
    (fun h ex' eqn stop => by
      rcases samplerPosition cut here.1 native h.2.2.2.2 (w.safe h) (w.pipe h) ex' eqn with inside | finished
      · have sp := congrArg BitVec.toNat stop.2
        rw [←eqn,BitVec.toNat_add] at sp
        change _=((reg (atPrefix l ds) .rsp).toNat+8) % 2^64 at sp
        rw [Nat.mod_eq_of_lt (freeEntryRoom cut)] at sp
        have bound := depth inside
        omega
      · exact SitesFrom.boundary finished.2)
    (fun h before cursor go => native.expiry (beforeRet h before) cursor go)
  obtain ⟨u,ent,segment⟩ := limit hc hc.call.args s.external (Nat.le_refl _) pre stack
  obtain rfl := Option.some.inj (entry.symm.trans ent)
  have atX : atPrefix l ds=x.machine := rfl
  have start : I [] x ∧ Agrees Img.instrs.lifting x ∧
      (Ladder.trace P l.initial (ds++[])).ending=.exhausted ∧ atPrefix l (ds++[])=x.machine ∧
      SamplerTrace l ds (ds++[]) x :=
    ⟨D.entry,agree,by simpa using ex,by simpa using atX,by simpa using FreeLog.start (samplerEntryAt here.1),
      by rw [List.append_nil]; apply FreeArrival.active; exact AllocatorInterior.entryState ex atX⟩
  have indexed : IndexedToCut l .samplerFreed (RowStop l .freeSampler s) (ds++[]) x.machine (b+1+n) := by
    apply allocatorThenAndSites (dest:=.samplerFreed) (ds:=ds) (p:=[]) (stack:=stack) (S:=freeSpec (HeapReply (some l.tid))) (c:=hc) device w handoff
      (segment Img.instrs.knows Img.instrs.lifting l.tid here.1.1.current alone _ ReplyHistory [])
      (by simpa using ex) (by simpa using atX) start agree active alone D.budget (by intro _ _ h; exact h)
    intro p z u o rs prev _ _ _ running _ ret post _
    refine ⟨LegPlans.Site.freeSampler.back o [],samplerPops here.1.2.1 post,?_⟩
    intro i y before go next ag run _ done_ state _
    let a := freeInvocation ds x stack Cut.samplerFreed.pc
    let r : InvocationReturn := ⟨a,ds++p,z,.run i,y⟩
    have live : a.Live l (ds++p) z := ⟨beforeRet prev before,prev.2.2.2.2.1.first_,depth,freeEntryRoom cut⟩
    have first : r.First l := ⟨live,⟨i,u,o,rfl,running,ret⟩,go⟩
    have log : SamplerLog l ds r.finish := by
      change SamplerLog l ds ((ds++p)++[.run i]); simpa only [List.append_assoc] using next.2.2.2.2.1
    have pending := log.pending (r:=r) rfl (samplerEntryAt here.1) first done_
    apply samplerFinished cut here.1 post done_ state ag run (w.safe next) (w.pipe next)
    dsimp only
    intro pc popped
    obtain ⟨receipt,ledger⟩ := pending.seal ⟨pc,popped⟩
    exact ⟨receipt,ledger.receipts⟩
  refine ⟨⟨Admission.ofAnnotated hc hc.call.args stack (Nat.le_refl _) pre alone (rowFrame ds device w)
    (Nat.le_trans D.budget (by omega)) x rfl ⟨[],start.2.2.1,start.2.2.2.1,start⟩ agree ?_ indexed.game⟩,?_⟩
  · intro u ent
    cases Option.some.inj (entry.symm.trans ent)
    exact active
  · simpa only [List.append_nil] using indexed.sites

/-- Specialize the native budget once. Both composition projections use the
    public free contract at the allocator entry selected by that projection. -/
theorem samplerFreeAndSitesOfWalk (l : Launch) (b : Nat)
    (inside : ∀ ds H, (Ladder.trace P l.initial ds).ending=.exhausted →
      CutState l .freeSampler ds H → Here carry l .freeSampler (atPrefix l ds) →
      ∃ I, Nonempty (SamplerInterior l ds b I)) :
    NativeCallAt carry l .freeSampler ∧ SiteInterval l .freeSampler (some .samplerFreed) := by
  let S := freeSpec (HeapReply (some l.tid))
  have cert : SatisfiesCalls Img.image "free" S := public_free_satisfies _
  obtain ⟨n,limit⟩ := cert 0
  have admits (ds H) (cut : CutState l .freeSampler ds H) (here : Here carry l .freeSampler (atPrefix l ds))
      (ex : (Ladder.trace P l.initial ds).ending=.exhausted) :
      Nonempty (Admission carry l .freeSampler Img.instrs "free" S 0 (b+1+n) (atPrefix l ds)) ∧
      SitesFrom l .samplerFreed ds := by
    obtain ⟨I,⟨D⟩⟩ := inside ds H ex cut here
    exact samplerIndexedAt D cut here ex limit
  constructor
  · refine ⟨Img.instrs,false,S,0,b+1+n,cert,?_⟩
    intro s here _
    obtain ⟨ds,H,ex,rfl,cut⟩ := here.2.1
    exact (admits ds H cut here ex).1
  · apply SitesFrom.interval
    rintro ds ⟨here,H,cut⟩ ex
    exact (admits ds H cut here ex).2

end ProvableZdr.Llama2c.Main.Cleanup
