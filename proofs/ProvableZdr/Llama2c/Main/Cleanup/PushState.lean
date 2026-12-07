import ProvableZdr.Llama2c.Main.Cleanup.PushFiles
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Carry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapWrites
import ProvableZdr.Llama2c.Main.Cleanup.HeapGeometry
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnMemory
import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.Calls

/-- The eight-byte hardware return address is in the active stack range.
The witness applies to main's destructor calls and to CRT's call to exit. -/
structure CallPush (s z : KernelState) (addr pc : BitVec 64) : Prop where
  memory : z.external = memStore s.external addr pc
  writable : Writable Img.code s.external addr 8

theorem CallPush.frame {s z a pc} (push : CallPush s z a pc) : KeptBytes s.external z.external [(a,8)] :=
  push.memory ▸ KeptBytes.store s.external a pc

private theorem heapSystem {l s} (kernel : KernelFacts l s) : HeapSys s.external :=
  ⟨⟨kernel.quiet.current,kernel.noKvm,kernel.noHandler⟩,kernel.space,
    ⟨kernel.allocatedFiles,kernel.allocatedMappings⟩,kernel.filesApart,kernel.process⟩

theorem CallPush.stackResources {l H s z base a pc} (push : CallPush s z a pc)
    (start : ReturnStores.Resources l s H) (stack : Resources l s base) (warm : H.ctx.initDone ≠ 0)
    (inside : InWindow (base+968) 32712 56 (a,8))
    (fs : word (argsOf (Machine.ThreadContext.capture z)) 53 = word (argsOf (Machine.ThreadContext.capture s)) 53)
    (df : (argsOf (Machine.ThreadContext.capture z))[22] = (argsOf (Machine.ThreadContext.capture s))[22]) :
    Resources l z base := by
  have here := stack.heapHere start.heap (heapSystem start.kernel) start.shutdown warm
  have next := here.kept push.frame (fun w hw => List.mem_singleton.mp hw ▸ inside)
  exact ⟨fs.trans stack.fs,next.errno,(congrArg (Value.get 1) df).trans stack.df,
    stack.aligned,next.window,stack.foreignStack,stack.stackBase⟩

/-- A CALL on the reached stack preserves the physical R35 model, kernel
files (including their unmapped pages), stdio queues and exit-time reads. -/
theorem CallPush.resources {l H s z base a pc} (push : CallPush s z a pc)
    (start : ReturnStores.Resources l s H) (stack : Resources l s base) (warm : H.ctx.initDone ≠ 0)
    (inside : InWindow (base+968) 32712 56 (a,8)) : ReturnStores.Resources l z H := by
  let here := stack.heapHere start.heap (heapSystem start.kernel) start.shutdown warm
  have fr := push.frame
  have store : z.external = {s.external with backing:=z.external.backing} := by
    obtain ⟨b,eq⟩ := fr.eq
    rw [eq]
  have within := HeapHere.within here.window inside
  have off := HeapHere.offWindow here.stackOff here.window inside
  have floor : 0x419000 ≤ a.toNat := by
    have lo := within.1
    change (base+968-BitVec.ofNat 64 32712).toNat ≤ a.toNat at lo
    rw [here.window.base] at lo
    exact Nat.le_trans stack.stackBase lo
  have stat (p : BitVec 64) (bits : Nat) (small : p.toNat+bits/8 ≤ 0x419000) :
      memLoad z.external p bits = memLoad s.external p bits := by
    apply fr.load_disj here.window.injective (Nat.le_trans small (by decide))
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨off.low,.inl (Nat.le_trans small floor)⟩
  have live (p : BitVec 64) (n : Nat) (owned : (p,n) ∈ H.allocs) (k bits : Nat) (bound : k+bits/8 ≤ n) :
      Musl.Stdio.field z.external p k bits = Musl.Stdio.field s.external p k bits := by
    obtain ⟨r,member,kind,lo,hi⟩ := Musl.Stdio.FileHeap.allocationRegion start.heap owned
    have high := start.heap.1.regionsLow r member
    have pLow : p.toNat+n ≤ Memory.userLimit := Nat.le_trans hi high
    have pos : (p+BitVec.ofNat 64 k).toNat = p.toNat+k := by
      have b : p.toNat+k < 2^64 := by
        have limit : Memory.userLimit < 2^64 := by decide
        omega
      have kb : k < 2^64 := by omega
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt kb,Nat.mod_eq_of_lt b]
    apply fr.load_disj here.window.injective (by rw [pos]; omega)
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    refine ⟨off.low,Mallocng.NumDisjoint.within (r:=r.range) ?_ ⟨Nat.le_refl _,Nat.le_refl _⟩ (off.regions r member)⟩
    change r.base.toNat ≤ (p+BitVec.ofNat 64 k).toNat ∧ (p+BitVec.ofNat 64 k).toNat + bits/8 ≤ r.base.toNat+r.len
    rw [pos]
    omega
  have safe := BuildTokenizerSampler.safeBacking start.safe store (fun pg h i hi => fr.cells pg i hi (by
    intro w hw j hj position
    obtain rfl := List.mem_singleton.mp hw
    exact Mallocng.writable_noFile start.kernel.filesApart push.writable hj position h))
  have heap := here.kept fr (fun w hw => List.mem_singleton.mp hw ▸ inside)
  refine ⟨safe,BuildTokenizerSampler.kernelOnMain start.kernel store fr.nextPage,stdioAfterStackWrite start.files store stat live,
    heap.inv,?_,(stat _ _ (by decide)).trans start.tid,fun cold => (warm cold).elim⟩
  exact ⟨⟨fr.readable start.shutdown.fini.1,(stat _ _ (by decide)).trans start.shutdown.fini.2⟩,
    ⟨fr.readable start.shutdown.weak.1,(stat _ _ (by decide)).trans start.shutdown.weak.2⟩,
    ⟨fr.readable start.shutdown.lock.1,(stat _ _ (by decide)).trans start.shutdown.lock.2⟩,
    fr.readable start.shutdown.tid,fr.readable start.shutdown.flag⟩

theorem Resources.retime {l s base m} (h : Resources l s base) (hist : ReturnStores s.external m) :
    Resources l {s with external:=m} base := by
  induction hist with
  | start => exact h
  | expire _ _ _ _ _ prev =>
    exact ⟨prev.fs,⟨prev.errno.1,prev.errno.2.1,prev.errno.2.2.1,prev.errno.2.2.2⟩,prev.df,
      prev.aligned,prev.window.of_space rfl,prev.foreignStack,prev.stackBase⟩

/-- Assemble the next cut from the physical store after the CALL and the
same ordinary decision history that reached the instruction. -/
theorem pushBoundary {l a b ds turns H} (source : CutState l a ds H)
    (span : OutsidePrefix l ds turns) (now : ReturnStores.Resources l (atPrefix l (ds++turns)) H)
    (current : (atPrefix l (ds++turns)).external.current = some l.tid)
    (user : ∃ t, (atPrefix l (ds++turns)).external.task? l.tid = some t ∧ t.phase = .user)
    (pc : (atPrefix l (ds++turns)).RIP = b.pc) (layout : b.layout l (atPrefix l (ds++turns)))
    (budget : BudgetAt l b H) (reentry : Reentry (atPrefix l (ds++turns)))
    (saved : Saved l b (ds++turns)) (extra : CutExtra b l (ds++turns) H (atPrefix l (ds++turns))) :
    SiteBoundary l b (ds++turns) := by
  obtain ⟨fixed,k,receipts⟩ := source.heap.history
  have paid := receipts.travel turns (OrdinaryTravel.noReturn span.noEntry source.closed.noCrossing)
  have cut : CutState l b (ds++turns) H :=
    ⟨source.launch,⟨now.heap,source.heap.base,fixed,k,paid⟩,source.closed.travel ⟨turns,rfl⟩ span.noEntry,
      budget,now.files,now.kernel,reentry,saved,now.shutdown,fun _ => now.tid,fun _ => now.aux,extra⟩
  exact ⟨⟨⟨⟨⟨ds++turns,span.exhausted,rfl⟩,current,user,pc⟩,layout,now.safe⟩,
    ⟨ds++turns,H,span.exhausted,rfl,cut⟩,now.files.endpoints,now.files.budget⟩,H,cut⟩

end ProvableZdr.Llama2c.Main.Cleanup
