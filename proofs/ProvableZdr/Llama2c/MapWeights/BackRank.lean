import ProvableZdr.Llama2c.MapWeights.ChainWith
import ProvableZdr.Llama2c.MapWeights.PhysicalRank

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth Interior Img

/-- The reader's terminal callback establishes the public return and the cut
    for the exact prefix handed off by the ten-allocation chain. -/
def TerminalBackAt (l : Launch) (p : Plan) (ds : List Decision) (caller : Frames) : Prop :=
  ∀ tok emb qd kd vd ad gd dd ud cd, let g := [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd]
    ∀ {o J q y}, FinalAt p g (FinalC p tok emb qd kd vd ad gd dd ud cd) o J →
    (Ladder.trace P l.initial q).ending = .exhausted → atPrefix l q = y.machine →
    MapperPhysical l y.machine → Agrees instrs.lifting y → Running y l.tid (readerBack o.values o.store caller) →
    OnlyTask y.machine l.tid → HeapAt l q J → MapperPops l ds q (g.map (fun e => e.alloc.bytes)) →
    heapCallsClosed l q → RowStop l .weights (atPrefix l ds) y.machine ∧ CutState l .weightsBack q J

structure ReaderPoint (l : Launch) (p : Plan) (ds : List Decision) (caller : Frames)
    (g : List Grant) (C : KernelData → Prop) (J : HeapState) (q : List Decision) (y : State image) (o : Out) : Prop where
  post : FinalAt p g C o J
  ex : (Ladder.trace P l.initial q).ending = .exhausted
  source : atPrefix l q = y.machine
  held : MapperPhysical l y.machine
  ag : Agrees instrs.lifting y
  run : Running y l.tid (readerBack o.values o.store caller)
  heap : HeapAt l q J
  paid : MapperPops l ds q (g.map (fun e => e.alloc.bytes))
  closed : heapCallsClosed l q

theorem readerFirst (v : Regs) (k : KernelData) (caller : Frames) :
    ∃ t, (readerBack v k caller).step image = .next t := by
  have counts' : (Fn.read_checkpoint.ir place_read_checkpoint).counts 22 = [2,3,3,3,3,3,3,3] := rfl
  rw [Thread.step_inside (F:=Fn.read_checkpoint.ir place_read_checkpoint) Llama2c.ReadCheckpoint.lookup (by change 1<8; decide)]
  dsimp only [readerBack,Llama2c.ReadCheckpoint.block,Cursor.advance]
  simp only [counts',List.getElem_cons_zero,Fn.read_checkpoint.b22,Block.advance,dialect_eval,OpOn.eval_out_kernel]
  erw [exec_rip_kernel (by intro s; rfl)]
  exact ⟨_,rfl⟩

theorem ReaderPoint.count {l p ds caller g C J q x o d z es}
    (point : ReaderPoint l p ds caller g C J q x o) (plain : ∀ f a, d ≠ .trigger f a)
    (go : Engine.step P x.machine d = .next z es) : armedCount z.external ≤ armedCount x.machine.external := by
  obtain ⟨u,inst⟩ := readerFirst o.values o.store caller
  rcases point.ag.lone_running instrs point.run point.held.only inst d with rej | ⟨rfl,sched⟩ |
    ⟨_,y,rfl,moved,_,_,_,same⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,e,rfl,_⟩ | ⟨_,rfl,_⟩
  · rw [step_reject.mp rej] at go; contradiction
  · rw [(step_next sched).1] at go; cases go; exact Nat.le_refl _
  · rw [(step_next moved).1] at go; cases go; simp only [armedCount,armedTimers,same.openFiles,Nat.le_refl]
  · exact (plain f a rfl).elim
  · rw [engine_reap_noExternalZombie pid point.held.zombies] at go; contradiction
  · rw [engine_network_absent id e (point.held.fault.sockets id)] at go; contradiction
  · exact (engine_externalPipeEnd_ne_next go).elim

theorem ReaderPoint.trigger {l p ds caller g C J q x o f a y}
    (point : ReaderPoint l p ds caller g C J q x o) (rip : x.machine.RIP = Cut.weightsBack.pc)
    (go : Engine.step P x.machine (.trigger f a) = .next y []) :
    ∃ z o', z.machine = y ∧ ReaderPoint l p ds caller g C J (q++[.trigger f a]) z o' := by
  rcases point.ag.trigger_every f a with rej | ⟨_,st,dl,tm,found,timer,armed,vm,_⟩
  · rw [step_reject.mp rej] at go; contradiction
  have same := (step_next vm).1
  rw [go] at same
  cases same
  have old := point.source
  have raw := (step_next vm).1
  rw [←old] at raw
  obtain ⟨ex,at_⟩ := rowPrefixNext point.ex raw
  change atPrefix l (q++[.trigger f a]) = _ at at_
  have mem : o.store = x.machine.external := (running_relation point.ag point.run).store
  have elapsed := (TimersExpired.refl o.store).appendExpiry tm (mem ▸ found) timer armed
  let o' := {o with store := expiredKernel o.store f st dl tm}
  have shifted := point.run.expired f st dl tm
  have post := point.post.afterTimers elapsed
  have gap : OrdinaryTravel.NoEntry l q (q++[.trigger f a]) := by
    intro j from_ _ shorter
    obtain rfl := from_.eq_of_length_le (by simp at shorter; omega)
    apply MallocReach.noPublic
    rw [point.source,rip]
    decide
  have travel := OrdinaryTravel.noReturn gap (OrdinaryTravel.OutsideHeap.noCrossing point.closed)
  obtain ⟨fixed,k,history⟩ := point.heap.history
  refine ⟨_,o',rfl,post,ex,at_,point.held.afterTrigger point.ag vm,point.ag.expired _ _ _ _,?_,?_,
    point.paid.travel _ travel,OrdinaryTravel.OutsideHeap.travel point.closed (List.prefix_append _ _) gap⟩
  · change Running _ l.tid (readerBack o.values (expiredKernel o.store f st dl tm) caller)
    rw [mem]
    exact shifted
  · exact ⟨by rw [at_]; exact (point.source ▸ point.heap.inv).expired,point.heap.base,_,_,history.travel _ travel⟩

theorem TerminalBackAt.ranked {l p ds caller b} (done_ : TerminalBackAt l p ds caller) :
    RankedBack l p (MapperPhysical.atPrefix l) (RowStop l .weights (atPrefix l ds)) ds caller b := by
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
  let inv : ExpiryInvariant l stop := {
    live := fun s _ => ∃ z y o', y.machine = s ∧ ReaderPoint l p ds caller g C J z y o'
    facts := by rintro _ _ ⟨_,_,_,rfl,pt⟩ before; exact (before (finish pt).1).elim
    turn := by rintro _ _ ⟨_,_,_,rfl,pt⟩; exact .inl (finish pt).1
    count := by rintro _ _ _ _ _ ⟨_,_,_,rfl,pt⟩ plain go; exact pt.count plain go
    expiry := by
      rintro _ _ _ _ _ ⟨z,y,_,rfl,pt⟩ go
      obtain ⟨y',out,eqn,next⟩ := pt.trigger (finish pt).1.1.1.1.rip go
      exact ⟨_,y',out,eqn,next⟩ }
  have root : ReaderPoint l p ds caller g C J q x o := ⟨post,ex,state,held,agree,running,heap,paid,closed⟩
  obtain ⟨back,cut⟩ := finish root
  exact ⟨⟨inv,0,⟨q,x,o,rfl,root⟩,Nat.zero_le _⟩,SitesFrom.boundary ⟨state ▸ back.1,J,cut⟩⟩

end ProvableZdr.Llama2c.MapWeights
