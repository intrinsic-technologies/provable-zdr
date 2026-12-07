import ProvableZdr.Llama2c.Main.Cleanup.ExitCut
import ProvableZdr.Llama2c.Main.Cleanup.PushState
import ProvableZdr.Llama2c.Main.Cleanup.UserBound

namespace ProvableZdr.Llama2c.Main.Cleanup.CRT

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Composition.CallLegs

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private abbrev launchRegs (l : Launch) (ds : List Decision) :=
  argsOf (ThreadContext.capture (atPrefix l ds))

private theorem byteSlot {l ds H m} (cut : CutState l .mainBack ds H)
    (hist : ReturnStores (atPrefix l ds).external m) :
    Writable Img.code m (reg (atPrefix l ds) .rsp-8) 8 := by
  have w := (cut.extra.1.retime hist).returnSlot
  rwa [show reg (atPrefix l ds) .rsp-976+968 = reg (atPrefix l ds) .rsp-8 by bv_omega] at w

/-- Re-evaluate the two instructions against the kernel store containing the
actual accepted expiries up to the CALL. -/
theorem replay {l ds H m} (cut : CutState l .mainBack ds H) (at_ : At l .mainBack (atPrefix l ds))
    (hist : ReturnStores (atPrefix l ds).external m) :
    let v := argsOf (ThreadContext.capture (atPrefix l ds))
    ∃ c, word c.args 7=0 ∧ c.rsp=reg (atPrefix l ds) .rsp-8 ∧
      c.mem=memStore m (reg (atPrefix l ds) .rsp-8) returnPC ∧ c.ret=returnPC ∧
      CalleeSavedKept v c.args ∧ c.args[22]=v[22] ∧
      StepsN Img.image 2 (before v m []) (after c []) ∧ Thread.pc Img.image (after c [])=some Cut.exit.pc := by
  intro v
  have sp : word v 4=reg (atPrefix l ds) .rsp := argsOf_get64 _ _ (by decide)
  have zero : word v 0=0 := (argsOf_get64 _ 0 (by decide)).trans at_.2.1
  simpa only [sp] using counted v m [] zero (sp ▸ byteSlot cut hist)

private theorem savedFs {v w : Regs} (h : CalleeSavedKept v w) : word w 53=word v 53 := by
  have controls : savedControls w=savedControls v := h.2.2.2.2.2.2
  exact congrArg Prod.fst controls

theorem reachedExit {l ds turns H m c x} (cut : CutState l .mainBack ds H)
    (at_ : At l .mainBack (atPrefix l ds)) (hist : ReturnStores (atPrefix l ds).external m)
    (span : OutsidePrefix l ds turns) (state : atPrefix l (ds++turns)=x.machine)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (after c []))
    (status : word c.args 7=0) (rsp : c.rsp=reg (atPrefix l ds) .rsp-8)
    (mem : c.mem=memStore m (reg (atPrefix l ds) .rsp-8) returnPC) (ret : c.ret=returnPC)
    (kept : CalleeSavedKept (launchRegs l ds) c.args)
    (df : c.args[22]=(launchRegs l ds)[22]) :
    SiteBoundary l .exit (ds++turns) := by
  let s := atPrefix l ds
  let seed := {s with external:=m}
  let base := reg s .rsp-976
  have stack : Resources l seed base := cut.extra.1.retime hist
  have start : ReturnStores.Resources l seed H := hist.resources (ReturnStores.Resources.atCut cut at_ (by decide))
  obtain ⟨store,bound⟩ := runningAt ag run
  have push : CallPush seed x.machine (reg s .rsp-8) returnPC := ⟨store.symm.trans mem,byteSlot cut hist⟩
  have addr : reg s .rsp-8=base+968 := by dsimp only [base]; bv_omega
  have inside : Llama2c.Calls.InWindow (base+968) 32712 56 (reg s .rsp-8,8) :=
    ⟨0,by decide,by change 8≤0+56; decide,by change reg s .rsp-8=base+968-0; exact addr.trans (BitVec.sub_zero _).symm⟩
  have now := push.resources start stack cut.extra.2 inside
  have regs := physical ag run
  have sp : reg x.machine .rsp=reg s .rsp-8 := (regs .rsp (by decide)).trans rsp
  have status' := (regs .rdi (by decide)).trans status
  have rd₀ : Readable seed.external (reg s .rsp-8) 8 := by
    rw [addr,←BitVec.sub_zero (base+968)]
    exact stack.window.readAt (k:=0) (by decide) (by decide)
  have load : memLoad x.machine.external (reg s .rsp-8) 64=returnPC := by
    rw [←store,←rsp]; exact ret
  have lim : (reg s .rsp-8).toNat+8 ≤ AddressSpace.userAddressLimit := by
    rw [addr]
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 8≤56) _) stack.userTop
  have word_ : Word x.machine (reg s .rsp-8) 8 returnPC.toNat := BuildTokenizerSampler.wordOfLoad (s:=x.machine) (v:=returnPC) (n:=8) (push.frame.readable rd₀) (by decide) lim load
  have same : ∀ save ∈ savedRegisters, reg x.machine save.1=reg s save.1 := by
    obtain ⟨bx,bp,r12,r13,r14,r15,_⟩ := kept
    intro save listed
    simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact (regs .rbx (by decide)).trans (bx.trans (argsOf_get64 _ 3 (by decide)))
      | exact (regs .rbp (by decide)).trans (bp.trans (argsOf_get64 _ 5 (by decide)))
      | exact (regs .r12 (by decide)).trans (r12.trans (argsOf_get64 _ 12 (by decide)))
      | exact (regs .r13 (by decide)).trans (r13.trans (argsOf_get64 _ 13 (by decide)))
      | exact (regs .r14 (by decide)).trans (r14.trans (argsOf_get64 _ 14 (by decide)))
      | exact (regs .r15 (by decide)).trans (r15.trans (argsOf_get64 _ 15 (by decide)))
  obtain ⟨e,entry,pc⟩ := bound.rip
  obtain ⟨_,_,_,_,address⟩ := Cut.exit.linkedBlock
  have rip : x.machine.RIP=Cut.exit.pc := pc.trans (Option.some.inj ((Image.blockAddr_of_entry entry 0).symm.trans address))
  have layout : Cut.exit.layout l x.machine := ⟨status',sp.symm ▸ word_⟩
  obtain ⟨fsPhysical,dfPhysical⟩ := physicalControls ag run
  have keepFS : word c.args 53=word (launchRegs l ds) 53 :=
    savedFs kept
  have fsSeed : word (argsOf (ThreadContext.capture x.machine)) 53 = word (argsOf (ThreadContext.capture seed)) 53 := by
    change word (argsOf (ThreadContext.capture x.machine)) 53 = word (launchRegs l ds) 53
    exact fsPhysical.trans keepFS
  have dfSeed : (argsOf (ThreadContext.capture x.machine))[22] = (argsOf (ThreadContext.capture seed))[22] := by
    change (argsOf (ThreadContext.capture x.machine))[22] = (launchRegs l ds)[22]
    exact dfPhysical.trans df
  have active : Resources l x.machine base := push.stackResources start stack cut.extra.2 inside fsSeed dfSeed
  have baseAtExit : reg x.machine .rsp-968=base := by rw [sp]; dsimp only [base]; bv_omega
  have exitFrame : Resources l x.machine (reg x.machine .rsp-968) := baseAtExit.symm ▸ active
  exact pushBoundary cut span (state ▸ now) (state ▸ run.current) (state ▸ run.user) (state ▸ rip)
    (state ▸ layout) cut.budget (state ▸ Reentry.ofRunning Img.instrs rfl ag run .exit rip)
    (savedAtExit cut.saved state sp same) (state ▸ exitFrame)

end ProvableZdr.Llama2c.Main.Cleanup.CRT
