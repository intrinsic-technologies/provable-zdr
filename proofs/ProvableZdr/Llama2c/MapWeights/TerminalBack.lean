import ProvableZdr.Llama2c.MapWeights.BackRank
import ProvableZdr.Llama2c.MapWeights.ReturnedSlot
import ProvableZdr.Llama2c.MapWeights.ReturnBudget
import ProvableZdr.Llama2c.MapWeights.SavedAtReturn
import ProvableZdr.Llama2c.MapWeights.ShutdownAtBack
import ProvableZdr.Llama2c.MapWeights.EndpointStdio

namespace ProvableZdr.Llama2c.MapWeights
set_option maxHeartbeats 10000000
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Llama2c.Main.BuildTokenizerSampler

private theorem readerKernelAtBack {l s t p g C o J} (entry : KernelFacts l s)
    (physical : MapperPhysical l t) (result : FinalAt p g C o J) (ready : Ready p)
    (start : p.outer.mem = s.external) (finish : o.store = t.external)
    (tid : p.tid = l.tid) (current : t.external.current = some l.tid)
    (fs : ∃ ctx, t.external.currentFsContext? = some ctx)
    (ids : t.external.hostFacts.fileIdentitiesMapped = .known true) : KernelFacts l t := by
  have sys := result.live.heap.sys
  have frame := result.live.kernel
  have fatal := result.live.fatal
  rw [finish] at sys
  rw [start, finish] at frame
  rw [finish, tid] at fatal
  obtain ⟨task,proc,staged,group,handler⟩ := fatal.staged
  have timers := result.live.kernel.tableQuiet ready.quiet
  rw [finish] at timers
  refine ⟨⟨sys.ready.kvm,sys.ready.noHandler,sys.space,sys.process,
      sys.allocated.files,sys.allocated.mapped,sys.files⟩,
    physical.fault.armed,TableQuiet.reachable current timers,physical.fault.process,
    entry.dataLimit.of_currentProcess frame.process,?_,fs,frame.files.trans entry.fileSystem,
    ids,physical.fault.sockets,?_,⟨fatal.low.header,fatal.low.nonStack⟩,
    physical.fault.quiet⟩
  · rw [frame.process]
    exact entry.nofileLimit
  · exact ⟨task,proc,⟨staged.found,staged.group,staged.alone,staged.robust,staged.outsideInit,
      staged.children,staged.modeled,staged.external,staged.notifying,staged.zombies⟩,group,handler⟩

private theorem readerExtraAtBack {l ds H q o rs J} (p : Plan)
    (cut : CutState l .weights ds H)
    (at_ : At l .weights (atPrefix l ds))
    (slot : WeightsBackSlot l q J (atPrefix l q))
    (post : Returned p o rs)
    (p_eq : p = (physicalPlan l (atPrefix l ds) H).withEndpointRanges)
    (store : o.store = (atPrefix l q).external)
    (pop : reg (atPrefix l q) .rsp = p.outer.rsp+8) :
    CutExtra .weightsBack l q J (atPrefix l q) := by
  let s := atPrefix l ds
  let post' := post
  obtain ⟨sentinels,abi,direction,quiet,framePost,kernelPost,permissions,liveFrame,readablePost,
    mapping,shutdown,staged,weightsPost⟩ := post
  have ready : Ready p := by
    rw [p_eq]
    exact readyAtWeights cut at_
  have sp : p.outer.rsp = reg s .rsp := by
    rw [p_eq]
    exact (planPointers cut).1
  have ptr : word p.outer.args 6 = p.outer.rsp+200 := by
    rw [p_eq]
    exact (planPointers cut).2.1
  have old : WeightsSlot l ds H s := cut.extra.2.2
  have top := old.top
  have low := old.heap.window.low
  rw [←sp] at top low
  change (p.outer.rsp+120+968).toNat+56 ≤ 2^47-4096 at top
  change 32712 ≤ (p.outer.rsp+120+968).toNat at low
  have limit : p.outer.rsp.toNat+104 ≤ AddressSpace.userAddressLimit := by
    change p.outer.rsp.toNat+104 ≤ 2^47-4096
    bv_omega
  have rbx : Llama2c.Main.BuildTokenizerSampler.Word s (p.outer.rsp+48) 8 (p.outer.rsp+200).toNat := sp ▸ cut.extra.1
  have start : p.outer.mem = s.external := by rw [p_eq]; rfl
  have kept := Returned.keptStackWord ready post' (s:=s) (t:=atPrefix l q) start store
    (by simp [keep] : (p.outer.rsp,104) ∈ keep p) 48 (by decide) limit (BitVec.isLt _) rbx
  have address : reg (atPrefix l q) .rsp+192 = word p.outer.args 6 := by
    calc
      reg (atPrefix l q) .rsp+192 = (p.outer.rsp+8)+192 := by rw [pop]
      _ = p.outer.rsp+200 := by bv_omega
      _ = word p.outer.args 6 := ptr.symm
  refine ⟨?_,?_,slot⟩
  · change Llama2c.Main.BuildTokenizerSampler.Word (atPrefix l q) (reg (atPrefix l q) .rsp+40) 8 (reg (atPrefix l q) .rsp+192).toNat
    rw [pop,show p.outer.rsp+8+40 = p.outer.rsp+48 by bv_omega,
      show p.outer.rsp+8+192 = p.outer.rsp+200 by bv_omega]
    exact kept
  · change CheckpointConfigAt (atPrefix l q) (reg (atPrefix l q) .rsp+192)
    rw [address]
    let addr : BitVec 64 := word p.outer.args 6
    change CheckpointConfigAt (atPrefix l q) addr
    have keepConfig : (addr,28) ∈ keep p := by
      dsimp [addr]
      simp [keep]
    have readable0 : Readable o.store addr 28 := readablePost (addr,28) keepConfig
    have readable : Readable (atPrefix l q).external addr 28 := by
      rw [← store]
      exact readable0
    refine ⟨readable,?_⟩
    intro off val listed
    have fits : off+32/8 ≤ 28 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
      rcases listed with h|h|h|h|h|h|h <;> omega
    have kept : memLoad o.store (addr + BitVec.ofNat 64 off) 32 =
        memLoad p.outer.mem (addr + BitVec.ofNat 64 off) 32 := by
      apply memLoad_congr
      intro i hi
      have e := framePost (addr,28) keepConfig (off+i) (by omega)
      simpa only [BitVec.ofNat_add,BitVec.add_assoc] using e
    have kept' : memLoad (atPrefix l q).external (addr + BitVec.ofNat 64 off) 32 =
        memLoad p.outer.mem (addr + BitVec.ofNat 64 off) 32 :=
      Eq.mp (congrArg (fun m => memLoad m (addr + BitVec.ofNat 64 off) 32 =
        memLoad p.outer.mem (addr + BitVec.ofNat 64 off) 32) store) kept
    exact kept'.trans (by simpa [addr] using ready.fields off val listed)


/-- Reconstruct the public weights return and its heap at the very same
    exhausted prefix. The returned store may already include timer expiries. -/
theorem terminalBackAtWeights {l ds H caller} (cut : CutState l .weights ds H)
    (at_ : At l .weights (atPrefix l ds)) :
    TerminalBackAt l (physicalPlan l (atPrefix l ds) H).withEndpointRanges ds caller := by
  let base := physicalPlan l (atPrefix l ds) H
  let p := base.withEndpointRanges
  intro tok emb qd kd vd ad gd dd ud cd g o J q y fa exhausted reached physical ag run _ heap paid closed
  let t := atPrefix l q
  obtain ⟨pc,pop,store⟩ := fa.readerReturn exhausted reached ag run
  have sp : p.outer.rsp = reg (atPrefix l ds) .rsp := (planPointers cut).1
  have ready := readyAtWeights cut at_
  have post := returned ready fa
  have slot := FinalAt.readerSlot cut at_ fa exhausted reached ag run paid
  have phys : MapperPhysical l t := by simpa [t] using (reached.symm ▸ physical)
  have kernel := readerKernelAtBack cut.kernel phys fa ready rfl store rfl pc.current
    phys.fsContext phys.idsMapped
  have stdio := fa.stdio cut rfl store rfl (fun _ h => base.staticKeep h)
    base.imageKeep.1 base.imageKeep.2 phys.memory.pipe slot.pristine
  obtain ⟨shutdown,tid⟩ := post.shutdownAtBack cut.shutdown (cut.tid (by decide))
  have reentry := Reentry.ofRunning instrs rfl ag run .weightsBack (reached ▸ pc.rip)
  have back : CutState l .weightsBack q J :=
    ⟨cut.launch,heap,closed,fa.backBudget cut.budget,stdio,kernel,reached ▸ reentry,
      post.savedAtBack ready cut paid rfl store sp pop,store ▸ shutdown,fun _ => store ▸ tid,
      fun _ h => (fa.initialized ready h).elim,readerExtraAtBack p cut at_ slot post rfl store pop⟩
  refine ⟨?_,back⟩
  rw [←reached]
  exact ⟨⟨⟨pc,trivial,phys.memory.safe⟩,⟨q,J,exhausted,rfl,back⟩,
    phys.memory.pipe,stdio.budget⟩,by rw [pop,sp]⟩

end ProvableZdr.Llama2c.MapWeights
